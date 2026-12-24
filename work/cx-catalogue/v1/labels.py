"""Hand mapping (Pandoro425, read from theorem statements printed by census.py) of the 60 most-used uncited
counterexample-shaped non-open-step cached files, plus the 7 counterexample-shaped files of the uniform random
sample of uncached files, to catalogue rows.  Categories: row:<id> (an existing row's shape covers it),
K17-type (open-step reformulation the regex missed), machinery (false positive: transport lemma, probabilistic
almost-all machinery, rank bookkeeping).  Usage: python3 -I labels.py  (prints counts, writes labels.json)"""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

TOP60 = {
    "BasinDensityBridge": "row:K04",
    "Reduction": "row:K01 (the cycle/divergence split itself)",
    "BoundedOrbitDensity": "row:K05",
    "GapTwoDyadicAdaptive": "row:D10",
    "PowerSixBand": "K17-type",
    "PhaseCorrection": "row:K18",
    "Section7Geometry": "machinery",
    "HLScopeFilter": "row:D06-D08",
    "ShortcutDrift": "row:D01-D02",
    "HoldIID": "machinery",
    "ShortcutRepresentatives": "row:K05",
    "PowerPairedPanel": "K17-type",
    "LastExit": "row:K11",
    "PowerRayTernary": "K17-type",
    "ShortcutEndpointHarmonic": "row:K11",
    "MinimumShortcutScore": "row:K18",
    "ThreeCompanionSevenRank": "machinery",
    "PowerLeftFocus": "K17-type",
    "PowerPairedCrossing": "K17-type",
    "CycleRealization": "row:C15",
    "PowerFirstCover": "row:K17",
    "Row314CriticalHead": "K17-type",
    "Row314SeedContraction": "K17-type",
    "PowerTwinBoundary": "K17-type",
    "Row314OrbitSource": "K17-type",
    "PowerAdjacentBoundary": "K17-type",
    "AffineCriterionBasin": "row:K04",
    "CycleOddFraction": "row:C02",
    "OriginalSparseFirstFailure": "row:K08",
    "AffineBinaryColumns": "row:K05",
    "Geom2ShiftedWideSymmetricFirstCrossingOvershootRate": "machinery",
    "PowerBoundarySummable": "row:K04 (non-summable failures; weaker than positive density)",
    "PowerHeadRank": "row:K17",
    "PowerHeightNine": "K17-type",
    "PowerSquareBoundary": "K17-type",
    "AdjacentMergeRow18717": "row:D10",
    "ExitLandingCount": "row:K10",
    "HercherVerifiedFloor": "row:C06",
    "PowerTriplingReturn": "K17-type",
    "Row314FilteredPairs": "K17-type",
    "ShortcutStationaryDirichlet": "row:K18",
    "CycleHeightGap": "row:K01",
    "ExitLowLanding": "row:K11",
    "PowerHeadJoint": "row:K17",
    "PowerInteriorBoundary": "K17-type",
    "PowerNaturalJoint": "row:K17",
    "PowerNaturalRank": "row:K17",
    "PowerNinePrimitive": "K17-type",
    "PowerNineTwo": "K17-type",
    "PowerPairedResidual": "K17-type",
    "PowerPositivePair": "K17-type",
    "PrimitiveCycleReduction": "row:C07",
    "ShortcutDriftRecords": "row:D02",
    "ThreeDeepShiftRank": "machinery",
    "AffineCriterion": "row:K05",
    "CycleBridge": "row:C07",
    "Geom2ShiftedWideSymmetricTerminalDepthShiftTail": "machinery",
    "NoShortCollatzCycle": "row:C01",
    "OddUnitDensityBridge": "row:K05",
    "PMFExpectationThreeRegion": "machinery",
}
RANDOM7 = {
    "NonConvergentWindowRatio": "row:D02 (window form; constant from the verified range)",
    "OddStartsReachOne27155": "row:C01",
    "PowerThreadTernary": "K17-type",
    "Row314D22AtCaller": "K17-type",
    "Row314RelaySingle": "K17-type",
    "Row314SuccessorTieBreak": "K17-type",
    "Row314WeightedRepresentatives": "row:K17",
}


def cat(v: str) -> str:
    return "existing row" if v.startswith("row:") else v


def main() -> None:
    out = {}
    for name, m in (("top60", TOP60), ("random7", RANDOM7)):
        c = Counter(cat(v) for v in m.values())
        rows = Counter(v.split()[0] for v in m.values() if v.startswith("row:"))
        out[name] = {
            "n": len(m),
            "categories": dict(c),
            "rows": dict(rows.most_common()),
            "map": m,
        }
        print(name, len(m), dict(c), dict(rows.most_common()))
    Path(__file__).with_name("labels.json").write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
