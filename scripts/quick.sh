#!/bin/bash
# Compile un fichier de spec/ (usage : quick.sh Treiber).  Sous WSL.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
cd "$root"
python3 scripts/rocq-guard.py "${GUARD_KB:-6000000}" rocq compile -Q spec AizelinLockfree "spec/$1.v"
