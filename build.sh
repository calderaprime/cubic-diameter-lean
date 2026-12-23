#!/usr/bin/env bash
# build.sh [--replay] [--jobs N] [--keep]: check the proof from nothing. Safe to interrupt and run again.
# Fetches the Mathlib build cache, checks the shape of the generated files (tools/audit.py), builds with little disk
# (tools/build.py; --replay also replays every module with leanchecker) and prints the statements and axioms (Check.lean).
#   SKIP_CACHE=1   do not run `lake exe cache get`      DEPS_PATH=...  see tools/build.py
#   MEM_MB, DISK_PATH, DISK_GB: see tools/build.py. Log: logs/build-*.log
set -euo pipefail
cd "$(dirname "$0")"
# No core dumps: a Lean process that is killed by a memory limit would otherwise leave a file of many gigabytes.
command -v prlimit >/dev/null && prlimit --pid $$ --core=1:1 || ulimit -c 0
mkdir -p logs
exec > >(tee -a "logs/build-$(date -u +%Y%m%dT%H%M%SZ).log") 2>&1
echo "host: $(uname -sr), $(nproc) threads, $(awk '/^MemTotal:/{printf "%.1f", $2/1048576}' /proc/meminfo) GB of memory; $(lake --version)"
[ -n "${SKIP_CACHE:-}" ] || lake exe cache get
python3 tools/audit.py
python3 tools/build.py "$@"
