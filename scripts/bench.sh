#!/usr/bin/env bash
# Runs the benchmark suite: Rust baselines and Plato's compiled targets on the same inputs.
# Writes bench/results/<run>.json and rewrites the README table. See scripts/bench.py.
set -euo pipefail
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$PATH
cd "$(dirname "$0")/.."
lake build
python3 -I scripts/bench.py
