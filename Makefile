# Gates for this repository. AGENTS.md says when to run which.

.PHONY: check fmt-check vet test tla

# The full gate. Run before calling any change done.
check: fmt-check vet test

fmt-check:
	@test -z "$$(gofmt -l .)" || (gofmt -l . && echo "gofmt needed" && exit 1)

vet:
	go vet ./...

test:
	go test -race -count=1 -cover ./...

# Translate the PlusCal model and run TLC on every configuration: the good
# ones must hold and every mutant must be refuted. Needs Java 11 or newer
# and tla2tools.jar; see tla/README.md. Not part of check.
tla:
	@bash tla/check.sh
