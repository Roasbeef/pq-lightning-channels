#!/usr/bin/env bash
# Translates the PlusCal algorithm in TurnProtocol.tla, checks that the
# translation in the file is current, and runs TLC on every configuration.
# A good configuration must finish with no error. A mutant must be refuted
# with the specific violation its header line names. Exits non-zero
# otherwise.
#
# Environment: JAVA (a Java 11 or newer binary) and TLA2TOOLS (the jar).
set -euo pipefail

cd "$(dirname "$0")"

JAVA=${JAVA:-}
if [[ -z "$JAVA" ]]; then
	for j in /opt/homebrew/opt/openjdk/bin/java java; do
		if command -v "$j" >/dev/null 2>&1 &&
			! "$j" -version 2>&1 | grep -q 'version "1\.'; then
			JAVA=$j
			break
		fi
	done
fi
TLA2TOOLS=${TLA2TOOLS:-$HOME/.local/share/tlaplus/tla2tools.jar}
if [[ -z "$JAVA" || ! -f "$TLA2TOOLS" ]]; then
	echo "need JAVA (11 or newer) and TLA2TOOLS; got '$JAVA' '$TLA2TOOLS'"
	exit 2
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# The translation in the file must be what pcal.trans produces from the
# algorithm.
cp TurnProtocol.tla "$work/"
(cd "$work" && "$JAVA" -cp "$TLA2TOOLS" pcal.trans -nocfg TurnProtocol.tla \
	>/dev/null)
if ! diff -q TurnProtocol.tla "$work/TurnProtocol.tla" >/dev/null; then
	echo "FAIL: the PlusCal translation is stale; run pcal.trans"
	exit 1
fi

good=(Safety Faults Liveness)
mutants=(Witness MutOutOfTurnSig MutSignBeforePersist MutReplayNewUpdates
	MutNoTurnBit MutRevokeBeforeVerify MutNoYield)

status=0

# run checks one configuration and prints TLC's summary lines.
run() {
	local cfg=$1 start=$SECONDS
	set +e
	"$JAVA" -XX:+UseParallelGC -cp "$TLA2TOOLS" tlc2.TLC -workers auto \
		-config "$cfg.cfg" -metadir "$work/$cfg.states" \
		TurnProtocol.tla >"$work/$cfg.out" 2>&1
	set -e
	echo "== $cfg ($((SECONDS - start))s)"
	grep -E 'states generated, |depth of the complete|is violated|were violated|No error has been found|Deadlock reached' \
		"$work/$cfg.out" | grep -v '^Progress' || true
}

for cfg in "${good[@]}"; do
	run "$cfg"
	if grep -q 'Model checking completed. No error has been found.' \
		"$work/$cfg.out"; then
		echo "PASS: $cfg"
	else
		echo "FAIL: $cfg should hold"
		tail -40 "$work/$cfg.out"
		status=1
	fi
done

for cfg in "${mutants[@]}"; do
	run "$cfg"
	want=$(head -1 "$cfg.cfg" | sed -E 's/.*Must violate ([A-Za-z]+)[.,].*/\1/')
	if [[ $want == TurnLiveness ]]; then
		pattern='Temporal properties were violated'
	else
		pattern="Invariant $want is violated"
	fi
	if grep -q "$pattern" "$work/$cfg.out"; then
		echo "PASS: $cfg refuted ($want)"
	else
		echo "FAIL: $cfg should violate $want"
		tail -20 "$work/$cfg.out"
		status=1
	fi
done

exit $status
