#!/bin/bash
# Build Fermat segment files a few at a time, with a memory guard.
#   scripts/build_local.sh PAR FIRST LAST     e.g.  scripts/build_local.sh 6 1 20
# Lake builds every target it is given in parallel, so the files go to it PAR at a time.
# The guard kills the build if the Lean processes together pass LIMIT_GB (default 19).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
PAR=$1; FIRST=$2; LAST=$3; LIMIT_KB=$(( ${LIMIT_GB:-19} * 1024 * 1024 ))
mkdir -p logs
( while sleep 10; do
    # physical footprint of the lean processes (ps RSS would count the shared Mathlib .olean maps)
    tot=$(top -l 1 -stats mem,command 2>/dev/null | awk '$2 == "lean" {v = $1; sub(/[+-]$/, "", v);
      if (v ~ /G$/) m = v * 1048576; else if (v ~ /M$/) m = v * 1024; else m = v + 0; s += m} END {print int(s)}')
    if [ "${tot:-0}" -gt "$LIMIT_KB" ]; then
      echo "$(date) memory guard: lean uses $tot kB, killing" >> logs/guard.log
      pkill -f 'bin/lean ' ; pkill -x lake
    fi
  done ) &
GUARD=$!
trap 'kill $GUARD 2>/dev/null' EXIT
i=$FIRST
while [ "$i" -le "$LAST" ]; do
  targets=""
  for j in $(seq "$i" $(( i + PAR - 1 ))); do
    [ "$j" -le "$LAST" ] && [ -f "OeisA234963/Generated/$(printf 'Seg%03d' "$j").lean" ] && \
      targets="$targets OeisA234963.Generated.$(printf 'Seg%03d' "$j")"
  done
  if [ -n "$targets" ]; then
    echo "$(date) start:$targets" >> logs/build.log
    if lake build $targets > "logs/batch_$i.log" 2>&1; then echo "$(date) ok:$targets" >> logs/build.log
    else echo "$(date) FAILED:$targets (see logs/batch_$i.log)" >> logs/build.log; fi
  fi
  i=$(( i + PAR ))
done
