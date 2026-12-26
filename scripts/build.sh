#!/bin/bash
# Compile spec/ (Rocq 9.2, switch opam riscv-verified).  Sous WSL.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
cd "$root"
python3 scripts/test-check.py
python3 scripts/check-rocq.py sources spec/*.v
rm -f spec/*.vo spec/*.vos spec/*.vok   # pas de .vo d'une compilation précédente
log=$(mktemp); trap 'rm -f "$log"' EXIT
python3 scripts/rocq-guard.py "${GUARD_KB:-6000000}" bash -c "rocq compile -Q spec AizelinLockfree spec/Treiber.v && rocq compile -Q spec AizelinLockfree spec/TestTreiber.v && rocq compile -Q spec AizelinLockfree spec/Spsc.v && rocq compile -Q spec AizelinLockfree spec/ProgressSpsc.v && rocq compile -Q spec AizelinLockfree spec/TestSpsc.v && rocq compile -Q spec AizelinLockfree spec/SpscRA.v && rocq compile -Q spec AizelinLockfree spec/TestSpscRA.v && rocq compile -Q spec AizelinLockfree spec/Progress.v && rocq compile -Q spec AizelinLockfree spec/Msq.v && rocq compile -Q spec AizelinLockfree spec/ProgressMsq.v && rocq compile -Q spec AizelinLockfree spec/TestMsq.v && rocq compile -Q spec AizelinLockfree spec/HerlihyWing.v && rocq compile -Q spec AizelinLockfree spec/TestHerlihyWing.v && rocq compile -Q spec AizelinLockfree spec/Aba.v && rocq compile -Q spec AizelinLockfree spec/TestAba.v" 2>&1 | tee "$log"
python3 scripts/check-axioms.py --log "$log" spec
