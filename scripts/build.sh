#!/bin/bash
# Compile spec/ (Rocq 9.2, switch opam riscv-verified).  Sous WSL.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
cd "$root"
python3 scripts/rocq-guard.py "${GUARD_KB:-6000000}" bash -c "rocq compile -Q spec AizelinLockfree spec/Treiber.v && rocq compile -Q spec AizelinLockfree spec/TestTreiber.v && rocq compile -Q spec AizelinLockfree spec/Spsc.v && rocq compile -Q spec AizelinLockfree spec/ProgressSpsc.v && rocq compile -Q spec AizelinLockfree spec/TestSpsc.v && rocq compile -Q spec AizelinLockfree spec/Progress.v && rocq compile -Q spec AizelinLockfree spec/Msq.v && rocq compile -Q spec AizelinLockfree spec/ProgressMsq.v && rocq compile -Q spec AizelinLockfree spec/TestMsq.v"
