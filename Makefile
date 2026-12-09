# Gates for this repository. AGENTS.md says when to run which.

.PHONY: check fmt-check vet test doc-check tla pmodel lean lean-vectors

# The full gate. Run before calling any change done.
check: fmt-check vet test doc-check

fmt-check:
	@test -z "$$(gofmt -l .)" || (gofmt -l . && echo "gofmt needed" && exit 1)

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
