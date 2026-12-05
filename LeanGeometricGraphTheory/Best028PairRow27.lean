import LeanGeometricGraphTheory.Best028CountBase

set_option maxRecDepth 10000
set_option maxHeartbeats 0

open ComputationalGeometry

theorem best028_pair_row_27 (b : Fin 28) :
    countIByFirstTwo best028 (Fin.ofNat 28 27) b =
      best028PairCounts (Fin.ofNat 28 27) b := by
  fin_cases b <;> decide
