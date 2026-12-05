import LeanGeometricGraphTheory.Best028Data
import LeanGeometricGraphTheory.Best028CountBase
import LeanGeometricGraphTheory.Best028PairRow00
import LeanGeometricGraphTheory.Best028PairRow01
import LeanGeometricGraphTheory.Best028PairRow02
import LeanGeometricGraphTheory.Best028PairRow03
import LeanGeometricGraphTheory.Best028PairRow04
import LeanGeometricGraphTheory.Best028PairRow05
import LeanGeometricGraphTheory.Best028PairRow06
import LeanGeometricGraphTheory.Best028PairRow07
import LeanGeometricGraphTheory.Best028PairRow08
import LeanGeometricGraphTheory.Best028PairRow09
import LeanGeometricGraphTheory.Best028PairRow10
import LeanGeometricGraphTheory.Best028PairRow11
import LeanGeometricGraphTheory.Best028PairRow12
import LeanGeometricGraphTheory.Best028PairRow13
import LeanGeometricGraphTheory.Best028PairRow14
import LeanGeometricGraphTheory.Best028PairRow15
import LeanGeometricGraphTheory.Best028PairRow16
import LeanGeometricGraphTheory.Best028PairRow17
import LeanGeometricGraphTheory.Best028PairRow18
import LeanGeometricGraphTheory.Best028PairRow19
import LeanGeometricGraphTheory.Best028PairRow20
import LeanGeometricGraphTheory.Best028PairRow21
import LeanGeometricGraphTheory.Best028PairRow22
import LeanGeometricGraphTheory.Best028PairRow23
import LeanGeometricGraphTheory.Best028PairRow24
import LeanGeometricGraphTheory.Best028PairRow25
import LeanGeometricGraphTheory.Best028PairRow26
import LeanGeometricGraphTheory.Best028PairRow27

set_option maxRecDepth 10000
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
  fin_cases a

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 0) b) = 1048 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 0) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_00 b
        _ = 1048 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 1) b) = 913 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 1) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_01 b
        _ = 913 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 2) b) = 819 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 2) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_02 b
        _ = 819 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 3) b) = 715 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 3) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_03 b
        _ = 715 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 4) b) = 640 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 4) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_04 b
        _ = 640 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 5) b) = 541 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 5) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_05 b
        _ = 541 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 6) b) = 469 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 6) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_06 b
        _ = 469 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 7) b) = 410 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 7) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_07 b
        _ = 410 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 8) b) = 323 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 8) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_08 b
        _ = 323 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 9) b) = 310 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 9) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_09 b
        _ = 310 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 10) b) = 234 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 10) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_10 b
        _ = 234 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 11) b) = 197 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 11) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_11 b
        _ = 197 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 12) b) = 162 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 12) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_12 b
        _ = 162 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 13) b) = 121 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 13) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_13 b
        _ = 121 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 14) b) = 99 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 14) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_14 b
        _ = 99 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 15) b) = 76 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 15) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_15 b
        _ = 76 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 16) b) = 55 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 16) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_16 b
        _ = 55 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 17) b) = 39 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 17) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_17 b
        _ = 39 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 18) b) = 27 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 18) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_18 b
        _ = 27 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 19) b) = 16 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 19) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_19 b
        _ = 16 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 20) b) = 11 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 20) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_20 b
        _ = 11 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 21) b) = 6 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 21) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_21 b
        _ = 6 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 22) b) = 2 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 22) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_22 b
        _ = 2 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 23) b) = 1 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 23) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_23 b
        _ = 1 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 24) b) = 0 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 24) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_24 b
        _ = 0 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 25) b) = 0 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 25) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_25 b
        _ = 0 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 26) b) = 0 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 26) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_26 b
        _ = 0 := by decide)

  · simpa [best028FirstCounts, Fin.ofNat] using (show
        (∑ b : Fin 28, countIByFirstTwo best028 (Fin.ofNat 28 27) b) = 0 by
      calc
        _ = ∑ b : Fin 28, best028PairCounts (Fin.ofNat 28 27) b := by
          apply Finset.sum_congr rfl
          intro b hb
          exact best028_pair_row_27 b
        _ = 0 := by decide)

theorem best028_crossings : countI best028 = 7234 := by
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
