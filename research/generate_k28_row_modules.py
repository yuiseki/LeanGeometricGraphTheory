"""Generate small Lean kernel-checking modules for each first-index slice."""

from pathlib import Path

root = Path(__file__).resolve().parents[1]
for a in range(28):
    module = f"""import LeanGeometricGraphTheory.Best028CountBase

set_option maxRecDepth 10000
set_option maxHeartbeats 0

open ComputationalGeometry

theorem best028_pair_row_{a:02d} (b : Fin 28) :
    countIByFirstTwo best028 (Fin.ofNat 28 {a}) b =
      best028PairCounts (Fin.ofNat 28 {a}) b := by
  fin_cases b <;> decide
"""
    (root / "LeanGeometricGraphTheory" / f"Best028PairRow{a:02d}.lean").write_text(module)
