#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake env bash -ec '
set -o pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
mkdir -p logs
for m in RansfordVerified RansfordFourier RansfordTrace RansfordPrimitive RansfordComplexTrace RansfordWeakTrace RansfordLowerTrace RansfordManuscriptGraph RansfordManuscriptTrace RansfordJump RansfordShift RansfordAnalytic RansfordSupport RansfordRightLimit RansfordCircleJump RansfordRegular RansfordGraphConnection RansfordActualJump RansfordLocalElimination RansfordRieszLocal RansfordSupportElimination RansfordWiener RansfordRational RansfordCauchyCutoff RansfordGluing RansfordRemarks RansfordManuscriptFourier RansfordManuscriptCutoff RansfordManuscriptMultiplier RansfordManuscriptCorollary RansfordManuscriptCauchy RansfordManuscriptCauchyTransform RansfordManuscriptMain RansfordManuscriptAbel; do
  lean -R . -o "$m.olean" "$m.lean" 2>&1 | tee "logs/$m.log"
  if grep -Eq "sorryAx|error:|warning:|declaration uses .sorry." "logs/$m.log"; then exit 1; fi
done
lean -R . CoreLemmas.lean 2>&1 | tee core-axioms.log
if grep -Eq "sorryAx|error:|warning:|declaration uses .sorry." core-axioms.log; then exit 1; fi
'
python3 verify_audit.py
