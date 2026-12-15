// Command goose writes, or checks, the Goose snapshot of packages pqwire,
// pqscript, pqtx and ledger: Goose's translation of their Go source into Perennial's
// GooseLang, and proofgen's struct instances for it, under
// docs/formal/chain/PqGoose. The proofs in docs/formal/chain/PqGoose state
// Go triples about the snapshot, so a snapshot older than the Go source would
// prove things about code that no longer exists. Run it with make goose,
// which fails if the snapshot is stale, and with make goose-snapshot to
// rewrite it on purpose.
//
// The translator is built from the Perennial checkout that
// docs/formal/chain's lake manifest pins, with the Go toolchain that btclean's
// Goose generators pin, so that the translator, the Go semantics the proofs
// use and the standard library models are those of one Perennial commit.
// Goose loads the packages with the pinned toolchain, whose go directive is
// older than this module's, so the packages are copied, without their
// tests, into a temporary module of the same path that needs nothing outside
// the standard library. Their source is not changed.
//
// Every file is Goose's or proofgen's output, verbatim.
package main

import (
	"bytes"
	"flag"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"sort"
	"strings"
)

const (
	// perennialCommit is the Perennial commit of docs/formal/chain's lake
	// manifest, through btclean.
	perennialCommit = "4b18a8f4bb14e57a2eec31007f881afa45711f2e"

	// goToolchain is the Go toolchain btclean's generators build Goose
	// with and load Go packages with.
	goToolchain = "go1.26.11"

	// module is this repository's module path.
	module = "github.com/roasbeef/pq-lightning-channels"

	// leanRoot is the Lean module root of the snapshot: Goose writes the
	// translation of a package of this module as PqGoose.Code.<path> and
	// proofgen its instances as PqGoose.GeneratedProof.<path>.
	leanRoot = "PqGoose"

	// snapshotDir is where the snapshot lives, from the repository root.
	snapshotDir = "docs/formal/chain/PqGoose"

	// leanPath is the directory of the packages' modules under
	// Code and GeneratedProof.
	leanPath = "github_com/roasbeef/pq_lightning_channels"
)

// packages are the translated packages, in the order pqtx's imports need.
// ledger imports none of the others.
var packages = []string{"pqwire", "pqscript", "pqtx", "ledger"}

func main() {
	perennial := flag.String("perennial",
		"docs/formal/chain/.lake/packages/perennial",
		"the Perennial checkout at the pinned commit")
	write := flag.Bool("write", false,
		"rewrite the snapshot instead of comparing with it")
	flag.Parse()

	if err := run(*perennial, *write); err != nil {
		fmt.Fprintln(os.Stderr, "goose:", err)
		os.Exit(1)
	}
}

// run translates the packages into a temporary directory and compares the
// result with the snapshot, or writes it.
func run(perennial string, write bool) error {
	if _, err := os.Stat("go.mod"); err != nil {
		return fmt.Errorf("run from the repository root: %w", err)
	}
	repo, err := filepath.Abs(perennial)
	if err != nil {
		return err
	}
	head, err := output(repo, nil, "git", "rev-parse", "HEAD")
	if err != nil {
		return err
	}
	status, err := output(repo, nil, "git", "status", "--porcelain",
		"--untracked-files=normal")
	if err != nil {
		return err
	}
	if head != perennialCommit || status != "" {
		return fmt.Errorf("%s is not a clean checkout of Perennial at %s "+
			"(run lake exe cache get in docs/formal/chain)", repo,
			perennialCommit)
	}

	work, err := os.MkdirTemp("", "pqgoose")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)

	env := append(os.Environ(), "GOTOOLCHAIN="+goToolchain,
		"CGO_ENABLED=0", "GOFLAGS=", "GOEXPERIMENT=")
	env = slices.Clip(env)
	buildEnv := append(env, "GOWORK="+filepath.Join(repo, "go.work"))
	goose := filepath.Join(work, "goose")
	proofgen := filepath.Join(work, "proofgen")
	for tool, path := range map[string]string{
		goose:    "./goose/cmd/goose",
		proofgen: "./goose/cmd/proofgen",
	} {
		_, err := output(repo, buildEnv, "go", "build", "-o", tool, path)
		if err != nil {
			return err
		}
	}

	src := filepath.Join(work, "mod")
	if err := copyPackages(src); err != nil {
		return err
	}
	loadEnv := append(env, "GOWORK=off")
	config := filepath.Join(work, "config")
	if err := os.Mkdir(config, 0o755); err != nil {
		return err
	}
	paths := make([]string, len(packages))
	for i, p := range packages {
		paths[i] = module + "/" + p
	}
	root := "-lean-root=" + module + "=" + leanRoot
	code := filepath.Join(work, "Code")
	proof := filepath.Join(work, "GeneratedProof")
	args := append([]string{"-dir", src, "-configdir", config, "-out",
		code, root}, paths...)
	if _, err := output(src, loadEnv, goose, args...); err != nil {
		return err
	}
	args = append([]string{"-dir", src, "-configdir", config, "-out",
		proof, root}, paths...)
	if _, err := output(src, loadEnv, proofgen, args...); err != nil {
		return err
	}

	fresh := make(map[string][]byte)
	for _, dir := range []string{"Code", "GeneratedProof"} {
		for _, p := range packages {
			rel := filepath.Join(dir, leanPath, p+".lean")
			b, err := os.ReadFile(filepath.Join(work, rel))
			if err != nil {
				return err
			}
			fresh[rel] = b
		}
	}

	if write {
		for rel, b := range fresh {
			dst := filepath.Join(snapshotDir, rel)
			if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
				return err
			}
			if err := os.WriteFile(dst, b, 0o644); err != nil {
				return err
			}
		}
		fmt.Printf("wrote %d files under %s\n", len(fresh), snapshotDir)

		return nil
	}

	return compare(fresh)
}

// compare fails unless the snapshot's Code and GeneratedProof directories
// hold exactly the fresh files, byte for byte.
func compare(fresh map[string][]byte) error {
	var have []string
	for _, dir := range []string{"Code", "GeneratedProof"} {
		base := filepath.Join(snapshotDir, dir)
		err := filepath.WalkDir(base, func(path string, d fs.DirEntry,
			err error) error {

			if err != nil {
				return err
			}
			if !d.IsDir() {
				rel, err := filepath.Rel(snapshotDir, path)
				if err != nil {
					return err
				}
				have = append(have, rel)
			}

			return nil
		})
		if err != nil {
			return err
		}
	}
	sort.Strings(have)

	var stale []string
	for _, rel := range have {
		if _, ok := fresh[rel]; !ok {
			stale = append(stale, rel+" (not generated)")
		}
	}
	for rel, b := range fresh {
		old, err := os.ReadFile(filepath.Join(snapshotDir, rel))
		if err != nil || !bytes.Equal(old, b) {
			stale = append(stale, rel)
		}
	}
	if len(stale) > 0 {
		sort.Strings(stale)
		return fmt.Errorf("the snapshot under %s is stale: %s; run make "+
			"goose-snapshot", snapshotDir, strings.Join(stale, ", "))
	}
	fmt.Printf("the Goose snapshot of %s matches the Go source\n",
		strings.Join(packages, ", "))

	return nil
}

// copyPackages copies the non-test Go files of the packages into a module
// of this module's path at dst, whose go directive the pinned toolchain
// accepts.
func copyPackages(dst string) error {
	for _, p := range packages {
		if err := os.MkdirAll(filepath.Join(dst, p), 0o755); err != nil {
			return err
		}
		files, err := filepath.Glob(filepath.Join(p, "*.go"))
		if err != nil {
			return err
		}
		for _, f := range files {
			if strings.HasSuffix(f, "_test.go") {
				continue
			}
			b, err := os.ReadFile(f)
			if err != nil {
				return err
			}
			err = os.WriteFile(filepath.Join(dst, f), b, 0o644)
			if err != nil {
				return err
			}
		}
	}
	gomod := "module " + module + "\n\ngo " +
		strings.TrimPrefix(goToolchain, "go") + "\n"

	return os.WriteFile(filepath.Join(dst, "go.mod"), []byte(gomod), 0o644)
}

// output runs a command in dir and returns its trimmed standard output, or
// an error that carries its standard error.
func output(dir string, env []string, name string, args ...string) (string,
	error) {

	cmd := exec.Command(name, args...)
	cmd.Dir = dir
	if env != nil {
		cmd.Env = env
	}
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return "", fmt.Errorf("%s %s: %w\n%s", name,
			strings.Join(args, " "), err, stderr.String())
	}

	return strings.TrimSpace(string(out)), nil
}
