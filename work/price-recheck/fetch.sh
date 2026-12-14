#!/bin/sh
# Fetch the landed Lean files this audit reads into the gitignored work/data/price-recheck-lean (run from the repo root).
# Check them against work/price-recheck/lean_sha256.txt (the versions read on 13 Dec 2026).
set -e
D=work/data/price-recheck-lean; mkdir -p $D
for s in Ray40ChartClassSource Ray40HelperPrice FactoryWitnessSound FactoryWitnessPointwise Axis40FactoryWitness \
  RayFortyClass1841 Row314DirectSupport Row314FloorTable Row314FootInterior Row314InteriorBooks00 Row314InteriorBooks01 \
  Row314JointInteriorCore Row314LocalizedFootprints Row314OwnThreeCore Row314OwnThreeFourFive Row314PositiveFloor \
  Row314StratifiedPrice Row314TwoFamilyIndependentFootprints ThreeHeightSixGateCertificates; do
  cp "$(./p lean get $s | tail -1)" $D/$s.lean
done
(cd $D && shasum -a 256 -c ../../price-recheck/lean_sha256.txt)
