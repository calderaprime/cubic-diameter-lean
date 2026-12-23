#!/usr/bin/env bash
# build.sh: check the proof from nothing. Safe to interrupt and run again: finished modules are kept.
#   JOBS=n         Lean processes at a time, about 1.1 GB each (default: what fits in the free memory, at most 4)
#   SKIP_CACHE=1   do not run `lake exe cache get` (Mathlib is already built in .lake/packages)
#   MIN_FREE_MB=n  stop if less memory than this is available when a stage starts (default 0)
# Needs elan/lake; elan fetches the toolchain named in lean-toolchain. Log: logs/build-*.log
set -euo pipefail
cd "$(dirname "$0")"
# No core dumps: a Lean process that is killed by a memory limit would otherwise leave a file of many gigabytes.
command -v prlimit >/dev/null && prlimit --pid $$ --core=1:1 || ulimit -c 0
mkdir -p logs
LOG=logs/build-$(date -u +%Y%m%dT%H%M%SZ).log
exec > >(tee -a "$LOG") 2>&1

avail_kb() { awk '/^MemAvailable:/{print $2}' /proc/meminfo 2>/dev/null || echo 8000000; }
if [ -z "${JOBS:-}" ]; then
  JOBS=$(( ($(avail_kb) / 1024 - 1000) / 1100 ))
  [ "$JOBS" -gt 4 ] && JOBS=4
  [ "$JOBS" -lt 1 ] && JOBS=1
fi
say() { echo "[$(date -u +%H:%M:%SZ)] $*"; }
say "host: $(uname -sr), $(nproc) threads, $(awk '/^MemTotal:/{printf "%.1f", $2/1048576}' /proc/meminfo 2>/dev/null) GB; JOBS=$JOBS"
say "$(lake env lean --version 2>/dev/null || lake --version)"

# Peak memory, sampled every 2 s: the sum of the proportional set sizes of the Lean processes of this script, and the largest one.
PGID=$(ps -o pgid= $$ | tr -d ' ')
MEM=logs/mem.$$
sample() {
  local peak=0 big=0 low=999999999 sum p pss rss a
  while true; do
    sum=0
    for p in $(pgrep -g "$PGID" -x lean 2>/dev/null || true); do
      read -r pss rss < <(awk '/^Pss:/{p=$2} /^Rss:/{r=$2} END{print p+0, r+0}' "/proc/$p/smaps_rollup" 2>/dev/null || echo 0 0) || true
      sum=$((sum + ${pss:-0}))
      [ "${rss:-0}" -gt "$big" ] && big=$rss
    done
    [ "$sum" -gt "$peak" ] && peak=$sum
    a=$(avail_kb); [ "$a" -lt "$low" ] && low=$a
    echo "$peak $big $low" > "$MEM"
    sleep 2
  done
}
sample & SAMPLER=$!
trap 'kill $SAMPLER 2>/dev/null || true; rm -f "$MEM"' EXIT

T0=$(date +%s)
stage() {
  local name=$1; shift; local s; s=$(date +%s)
  if [ "$(( $(avail_kb) / 1024 ))" -lt "${MIN_FREE_MB:-0}" ]; then say "stopping: only $(( $(avail_kb) / 1024 )) MB of memory available"; exit 3; fi
  say "== $name"; "$@"; say "== $name done in $(( $(date +%s) - s )) s"
}

[ -n "${SKIP_CACHE:-}" ] || stage "Mathlib cache" lake exe cache get
CASES=$(cd LeapsInBounds/Proofs/Refutations && ls -d */ | tr -d /)
quiet() { grep -v -E '^(✔|ℹ)|Replayed|derived clauses, ' || true; }
build() { LEAN_NUM_THREADS=$JOBS lake build "$@" 2>&1 | quiet; }
stage "general theorem (graphs to clauses)" build LeapsInBounds.Proofs.CubicRegionOrders LeapsInBounds.Proofs.CubicRegionProb LeapsInBounds.Proofs.CubicRegionEighty8
targets=()
for c in $CASES; do targets+=("LeapsInBounds.Proofs.Refutations.$c.Refutation"); done
stage "refutations (kernel check of every clause)" build "${targets[@]}"
stage "the theorem" build Solution Challenge
stage "statement and axioms" lake env lean Check.lean

read -r PEAK BIG LOW < "$MEM"
say "total $(( $(date +%s) - T0 )) s; peak memory of the Lean processes together $((PEAK / 1024)) MB (PSS), largest single process $((BIG / 1024)) MB (RSS); lowest free memory of the machine $((LOW / 1024)) MB"
say "modules built: $(find .lake/build/lib -name '*.olean' | wc -l), oleans $(du -shL .lake/build | cut -f1)"
say "OK"
