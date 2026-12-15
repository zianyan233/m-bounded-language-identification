#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LOCKDIR=/tmp/math-sprint-lean-build.lock
while ! mkdir "$LOCKDIR" 2>/dev/null; do sleep 5; done
trap 'rmdir "$LOCKDIR"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
{
  lean --version
  lake build
} 2>&1 | sed -e "s|$PWD/||g" -e "s|$HOME/|~/|g" | tee build.log
