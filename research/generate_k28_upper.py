"""Generate the aggregate theorem over the separately checked K28 rows."""

from pathlib import Path

root = Path(__file__).resolve().parents[1]
rows = [
    1048, 913, 819, 715, 640, 541, 469, 410, 323, 310, 234, 197, 162, 121,
    99, 76, 55, 39, 27, 16, 11, 6, 2, 1, 0, 0, 0, 0,
]

imports = [
    "import LeanGeometricGraphTheory.Best028Data",
    "import LeanGeometricGraphTheory.Best028CountBase",
]
imports += [f"import LeanGeometricGraphTheory.Best028PairRow{i:02d}" for i in range(28)]
parts = ["\n".join(imports), """set_option maxRecDepth 10000
set_option maxHeartbeats 0

open ComputationalGeometry
open LeapsInBounds.RectilinearCrossing
open LeanGeometricGraphTheory

namespace LeanGeometricGraphTheory

def best028FirstCounts : Fin 28 → ℕ := ![
  1048, 913, 819, 715, 640, 541, 469, 410, 323, 310, 234, 197, 162, 121,
  99, 76, 55, 39, 27, 16, 11, 6, 2, 1, 0, 0, 0, 0]

theorem best028_first_counts (a : Fin 28) :
    (∑ b : Fin 28, countIByFirstTwo best028 a b) = best028FirstCounts a := by
  fin_cases a"""]

for i, value in enumerate(rows):
    parts.append(f"""  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 {i}) b) = {value} by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 {i}) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_{i:02d} b
        _ = {value} := by decide)""")

parts.append("""theorem best028_crossings : countI best028 = 7234 := by
  rw [countI_eq_sum_by_first_two]
  calc
    _ = ∑ a : Fin 28, best028FirstCounts a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact best028_first_counts a
    _ = 7234 := by decide

/-- The pinned Aichholzer witness establishes the copied Leaps statement. -/
theorem upperBound_28_7234 : UpperBound 28 7234 := by
  refine ⟨best028Pair, best028Pair_generalPosition, ?_⟩
  rw [leaps_crossings_eq]
  change crossings (fun i => (best028 i).toPoint2D) ≤ 7234
  rw [crossings_eq_countI best028_generalPosition, best028_crossings]

end LeanGeometricGraphTheory
""")

(root / "LeanGeometricGraphTheory" / "K28UpperBound.lean").write_text(
    "\n\n".join(parts)
)
