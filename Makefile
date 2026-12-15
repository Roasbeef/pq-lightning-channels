# Gates for this repository. AGENTS.md says when to run which, and
# docs/formal/README.md says what each one checks.

.PHONY: check fmt-check vet test doc-check tla pmodel lean lean-vectors chain chain-vectors \
	vectors vectors-check vcvio goose goose-snapshot

# The full gate. Run before calling any change done.
check: fmt-check vet test doc-check

# Lake's .lake directories hold fetched dependencies, some with Go sources
# of their own, and are skipped.
GOFMT_LIST = find . -name '*.go' -not -path '*/.lake/*' -exec gofmt -l {} +

fmt-check:
	@test -z "$$($(GOFMT_LIST))" || ($(GOFMT_LIST) && echo "gofmt needed" && exit 1)

vet:
	go vet ./...

test:
	go test -race -count=1 -cover ./...

# Check that relative links in the docs resolve, that every wiki page has
# frontmatter, and that docs/index.md lists every document under docs/.
doc-check:
	@bash scripts/doc_check.sh

# Translate the PlusCal model and run TLC on every configuration: the good
# ones must hold and every mutant must be refuted. Needs Java 11 or newer
# and tla2tools.jar; see tla/README.md. Not part of check.
tla:
	@bash tla/check.sh

# Compile the P model, run every honest case and every mutant case, and
# record the traces twice and compare them. Needs P 3.0.4 and a .NET SDK; see
# pmodel/README.md. Takes about ten minutes. Not part of check.
pmodel:
	@bash pmodel/check.sh

# Build the Lean models of the leaf-reuse rule and of the ledger, check their
# proofs and the axiom audit, and run the ledger model against the calls
# recorded from package ledger. Fails if the recorded data is stale. Needs
# elan; see docs/formal/lean/README.md. Not part of check.
lean:
	@go run ./docs/formal/lean/gen 2>/dev/null \
		| diff -q - docs/formal/lean/PqChannels/Vectors/Data.lean >/dev/null \
		|| (echo "docs/formal/lean/PqChannels/Vectors/Data.lean is stale: run make lean-vectors" && exit 1)
	cd docs/formal/lean && lake build

# Rewrite the Lean model's recorded calls from package ledger. Run on purpose,
# when the ledger or the generator changed, never to make make lean pass.
lean-vectors:
	go run ./docs/formal/lean/gen > docs/formal/lean/PqChannels/Vectors/Data.lean

# Build the Lean package on btclean: the message codecs and their laws, the
# commitment_signed size theorems, the output trees with their spend theorems,
# the transactions, the witness-content properties, the channel's state
# machine, the examples and the axiom audits, then replays the SHRINCS vectors
# and runs the channel with real SHRINCS signatures (lake exe pqchain-shrincs).
# Fails if a proof uses sorry, if an audited theorem's axioms change, if the
# SHRINCS vectors are stale or a replayed check fails, and, through
# vectors-check, if the committed vectors of the Go packages are stale. Needs
# elan and Go; the first run fetches btclean, libp521, mathlib and mathlib's
# build cache. See
# docs/formal/chain/README.md. Not part of check.
chain:
	cd docs/formal/chain && lake exe cache get
	cd docs/formal/chain && { lake build > .lake/chain-build.log 2>&1; status=$$?; \
		cat .lake/chain-build.log; test $$status -eq 0; }
	@if grep -q "declaration uses .sorry." docs/formal/chain/.lake/chain-build.log; then \
		echo "a proof in docs/formal/chain uses sorry"; exit 1; fi
	go run ./docs/formal/chain/gen/shrincs > docs/formal/chain/.lake/shrincs.csv.new
	@diff -q docs/formal/chain/.lake/shrincs.csv.new docs/formal/chain/data/shrincs.csv \
		>/dev/null || (echo "docs/formal/chain/data/shrincs.csv is stale: run make chain-vectors" \
		&& exit 1)
	cd docs/formal/chain && lake exe pqchain-shrincs data/shrincs.csv
	@$(MAKE) --no-print-directory vectors-check

# The Goose proofs: Go triples, checked by the kernel that checks the PqChain
# definitions, that the translated decoders of pqwire and the hash and tree
# builders of pqscript return what those definitions return. Fails if the
# Goose snapshot under docs/formal/chain/PqGoose is older than the Go source,
# if a proof uses sorry, or if PqGoose/Audit.lean finds an axiom outside the
# allowlist. The first run compiles Perennial from source. See
# docs/formal/chain/README.md, "The Go code". Not part of check or chain.
goose:
	go run ./docs/formal/chain/gen/goose
	cd docs/formal/chain && lake exe cache get
	cd docs/formal/chain && { lake build PqGoose > .lake/goose-build.log 2>&1; status=$$?; \
		cat .lake/goose-build.log; test $$status -eq 0; }
	@if grep -q "PqGoose/.*declaration uses .sorry." docs/formal/chain/.lake/goose-build.log; then \
		echo "a proof in docs/formal/chain/PqGoose uses sorry"; exit 1; fi

# Rewrite the Goose snapshot from the Go source. Run on purpose, when the Go
# changed, and then repair the proofs that make goose reports broken.
goose-snapshot:
	go run ./docs/formal/chain/gen/goose -write

# Rewrite the SHRINCS vectors from btcd's Go, at the btcd revision go.mod
# pins. Run on purpose, when that pin or the generator changed, never to make
# make chain pass. The file is replaced only if the generator succeeds.
chain-vectors:
	go run ./docs/formal/chain/gen/shrincs > docs/formal/chain/.lake/shrincs.csv.new
	mv docs/formal/chain/.lake/shrincs.csv.new docs/formal/chain/data/shrincs.csv

# The vectors that packages pqwire, pqscript and pqtx are tested against,
# computed by the Lean package on btclean (docs/formal/chain/Vectors). The
# check writes a fresh copy under .lake, which each run overwrites.
VECTORS_DIR = testdata/vectors
VECTORS_FRESH = docs/formal/chain/.lake/vectors-fresh
VECTORS_RUN = cd docs/formal/chain && lake build Vectors >/dev/null && \
	lake env lean --run Vectors/Main.lean

# Rewrite the committed vectors. Run on purpose, when a Lean definition or the
# emitter changes, and never to make a test pass.
vectors:
	$(VECTORS_RUN) $(CURDIR)/$(VECTORS_DIR)

# Fail if the committed vectors differ from what the Lean package computes.
vectors-check:
	@rm -f $(VECTORS_FRESH)/*.json
	$(VECTORS_RUN) $(CURDIR)/$(VECTORS_FRESH)
	@diff -rq $(VECTORS_FRESH) $(VECTORS_DIR) >/dev/null || \
		{ echo "$(VECTORS_DIR) is stale: run make vectors"; exit 1; }

# Build the Lean package on VCVio: the reductions for the channel's
# signatures, their reference vectors and the axiom audit. Fails if a proof
# uses sorry or if an audited theorem's axioms change. Needs elan; the first
# run fetches VCVio, libp521, mathlib and mathlib's build cache, and builds
# VCVio's HashSig library. See docs/formal/vcvio/README.md. Not part of check.
vcvio:
	cd docs/formal/vcvio && lake exe cache get
	cd docs/formal/vcvio && { lake build > .lake/vcvio-build.log 2>&1; status=$$?; \
		cat .lake/vcvio-build.log; test $$status -eq 0; }
	@if grep -q "declaration uses .sorry." docs/formal/vcvio/.lake/vcvio-build.log; then \
		echo "a proof in docs/formal/vcvio uses sorry"; exit 1; fi
