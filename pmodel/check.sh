#!/usr/bin/env bash
# Checks the P model of the turn protocol.
#
#   1. Compiles the P project.
#   2. Runs every honest case for SCHEDULES schedules; each must find no
#      bug.
#   3. Runs every mutant case for up to SCHEDULES schedules; each must find
#      a bug, reported by the monitor its entry below names.
#   4. Records seeded runs of the honest cases as traces, and checks that
#      the same seed gives the same trace. KEEP_TRACES=1 writes them into
#      traces/ for check-in.
#
# Prints one summary line per case and exits non-zero if any case is not
# as expected.
#
# Environment:
#   SCHEDULES    schedules per case (default 2000)
#   MAX_STEPS    scheduling step bound per schedule (default 20000)
#   TRACE_SEED   seed of the recorded runs (default 1)
#   TRACE_RUNS   schedules recorded per honest case (default 20)
#   KEEP_TRACES  set to 1 to write the recorded traces into traces/
#   P            the P binary (default: p on PATH, then ~/.dotnet/tools/p)
set -euo pipefail

cd "$(dirname "$0")"

SCHEDULES=${SCHEDULES:-2000}
MAX_STEPS=${MAX_STEPS:-20000}
TRACE_SEED=${TRACE_SEED:-1}
TRACE_RUNS=${TRACE_RUNS:-20}

P=${P:-}
if [[ -z "$P" ]]; then
	if command -v p >/dev/null 2>&1; then
		P=p
	elif [[ -x "$HOME/.dotnet/tools/p" ]]; then
		P=$HOME/.dotnet/tools/p
	else
		echo "P not found: dotnet tool install --global P --version 3.0.4"
		exit 2
	fi
fi

HONEST=(tcHonest tcFaults tcCorrupt)

# Each mutant and the monitor that must catch it, as in tla/README.md.
MUTANTS=(
	"tcMutOutOfTurnSig:OneInFlight"
	"tcMutSignBeforePersist:NoLeafReuse"
	"tcMutReplayNewUpdates:ExactReplay"
	"tcMutNoTurnBit:TurnExclusive"
	"tcMutRevokeBeforeVerify:BothHalves"
	"tcMutNoYield:TurnLiveness"
)

DLL=PGenerated/PChecker/net8.0/TurnProtocolModels.dll
work=$(mktemp -d)
trap 'rm -rf "$work" PCheckerOutput' EXIT

echo "P $("$P" --version 2>/dev/null | grep -oE '[0-9]+(\.[0-9]+)+' | head -1)," \
	"schedules $SCHEDULES, max steps $MAX_STEPS"

rm -rf PGenerated PCheckerOutput
if ! "$P" compile -pp turnprotocol.pproj >"$work/compile.out" 2>&1; then
	cat "$work/compile.out"
	echo "FAIL: compile"
	exit 1
fi

status=0

# stat prints the checker's scheduling statistics line.
stat() {
	grep -oE 'scheduling points in terminating schedules: .*' "$1" |
		sed 's/scheduling points in terminating schedules: //' || true
}

for tc in "${HONEST[@]}"; do
	out="$work/$tc.out"
	set +e
	"$P" check "$DLL" -tc "$tc" -s "$SCHEDULES" --max-steps "$MAX_STEPS" \
		>"$out" 2>&1
	set -e
	if grep -q "Found 0 bugs" "$out"; then
		echo "PASS $tc: 0 bugs in $SCHEDULES schedules;" \
			"scheduling points $(stat "$out")"
	else
		echo "FAIL $tc: $(grep -m1 '<ErrorLog>' "$out" || tail -5 "$out")"
		status=1
	fi
done

for entry in "${MUTANTS[@]}"; do
	tc=${entry%%:*}
	want=${entry#*:}
	out="$work/$tc.out"
	set +e
	"$P" check "$DLL" -tc "$tc" -s "$SCHEDULES" --max-steps "$MAX_STEPS" \
		-v >"$out" 2>&1
	set -e
	err=$(grep -m1 '<ErrorLog>' "$out" | sed 's/^<ErrorLog> //' || true)
	if [[ -z "$err" ]]; then
		echo "FAIL $tc: no bug in $SCHEDULES schedules, $want expected"
		status=1
		continue
	fi
	if [[ "$err" != *" $want: "* && "$err" != *".$want detected liveness bug"* ]]; then
		echo "FAIL $tc: caught, but not by $want: $err"
		status=1
		continue
	fi

	# The depth is the number of events the nodes were given in the
	# failing schedule, which is the last one the checker ran.
	sched=$(grep -oE 'Explored [0-9]+ schedules?' "$out" | grep -oE '[0-9]+')
	depth=$(awk '/<TestLog> Running test/ { n = 0 }
		/^<PrintLog> CTRACE [AB] in / { n++ }
		END { print n }' "$out")
	echo "PASS $tc: $want fired in schedule $sched after $depth node" \
		"inputs: $err"
done

# Record seeded honest runs twice, and require the same trace each time.
record() {
	local tc=$1 dest=$2
	{ "$P" check "$DLL" -tc "$tc" -s "$TRACE_RUNS" --max-steps "$MAX_STEPS" \
		--seed "$TRACE_SEED" -v 2>&1 || true; } |
		scripts/extract_traces.sh >"$dest"
}
for tc in "${HONEST[@]}"; do
	record "$tc" "$work/$tc.1.trace"
	record "$tc" "$work/$tc.2.trace"
	lines=$(wc -l <"$work/$tc.1.trace" | tr -d ' ')
	if [[ $lines -gt 0 ]] && cmp -s "$work/$tc.1.trace" "$work/$tc.2.trace"; then
		echo "PASS trace $tc: $TRACE_RUNS runs, seed $TRACE_SEED," \
			"$lines lines, same on a second recording"
	else
		echo "FAIL trace $tc: empty, or differs between two recordings"
		status=1
	fi
	if [[ "${KEEP_TRACES:-0}" == 1 ]]; then
		mkdir -p traces
		cp "$work/$tc.1.trace" "traces/$tc.trace"
	fi
done

exit $status
