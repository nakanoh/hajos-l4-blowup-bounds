#!/usr/bin/env bash
# Run from the repository root under lake env. Each module gets a fresh process.
set -euo pipefail
ulimit -s 262144
export LEAN_NUM_THREADS=1
for file in *.lean; do
  module=${file%.lean}
  module=${module//\//.}
  echo "Checking $module"
  leanchecker --verbose "$module"
  echo "PASS $module"
done
