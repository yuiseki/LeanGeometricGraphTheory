import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega
import LeanGeometricGraphTheory.AbstractOrderType

open scoped BigOperators

namespace LeanGeometricGraphTheory

open ComputationalGeometry

/-- The published lower-bound vector for `E_{≤k}` at `n = 28`. -/
def k28LowerBounds : Fin 13 → ℕ := ![3, 9, 18, 30, 45, 63, 84, 108, 135, 167, 205, 249, 314]

/-- The coefficient form of the crossing identity for `n = 28`. -/
def k28Weighted (E : Fin 13 → ℕ) : ℕ :=
  ∑ i : Fin 13, (25 - 2 * i.val) * E i

theorem k28LowerBounds_weighted : k28Weighted k28LowerBounds = 9690 := by
  decide

/-- The lower bounds and the equality case force every cumulative edge count. -/
theorem k28_unique_edge_vector (E : Fin 13 → ℕ)
    (hE : ∀ i, k28LowerBounds i ≤ E i)
    (hweighted : k28Weighted E = 9690) : E = k28LowerBounds := by
  funext i
  have hdiff : ∑ j : Fin 13, (25 - 2 * j.val) * (E j - k28LowerBounds j) = 0 := by
    have hdecomp : k28Weighted E =
        k28Weighted k28LowerBounds +
          ∑ j : Fin 13, (25 - 2 * j.val) * (E j - k28LowerBounds j) := by
      unfold k28Weighted
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      calc
        (25 - 2 * j.val) * E j =
          (25 - 2 * j.val) * (k28LowerBounds j + (E j - k28LowerBounds j)) := by
          rw [Nat.add_sub_of_le (hE j)]
        _ = (25 - 2 * j.val) * k28LowerBounds j +
            (25 - 2 * j.val) * (E j - k28LowerBounds j) := by
          rw [Nat.mul_add]
    rw [hweighted, k28LowerBounds_weighted] at hdecomp
    omega
  have hterm : (25 - 2 * i.val) * (E i - k28LowerBounds i) = 0 := by
    have := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin 13 => (25 - 2 * j.val) * (E j - k28LowerBounds j))
      (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
    rw [hdiff] at this
    omega
  have hpos : 0 < 25 - 2 * i.val := by omega
  have hsub : E i - k28LowerBounds i = 0 := by
    rcases Nat.eq_zero_or_pos (E i - k28LowerBounds i) with h | h
    · exact h
    · have := Nat.mul_pos hpos h
      omega
  exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hsub) (hE i)

theorem k28_crossing_expression_at_lower_bounds :
    9690 - 2457 = 7233 := by decide

/-- No 14-edge can exist among 28 points in general position. -/
theorem ek_eq_zero_of_gt13 {x : Fin 28 → Point2D} (hx : NoThreeCollinear x)
    {k : ℕ} (hk : 13 < k) : ComputationalGeometry.ek x k = 0 := by
  classical
  unfold ComputationalGeometry.ek
  apply Finset.card_eq_zero.mpr
  ext e
  simp only [ComputationalGeometry.kEdges, Finset.mem_filter, Finset.mem_univ,
    true_and]
  simp
  intro hlt hk'
  have hlev := ComputationalGeometry.two_mul_edgeLevel_le hx hlt.ne
  omega

/-- The cumulative edge vector and the crossing weights satisfy the summation
by parts identity specialized to 28 points. -/
theorem k28_cumulative_summation_identity (x : Fin 28 → Point2D)
    (hx : NoThreeCollinear x) :
    k28Weighted (fun i => ComputationalGeometry.ekLe x i.val) +
      (∑ k ∈ Finset.range 28,
        k * (26 - k) * ComputationalGeometry.ek x k) =
      169 * (∑ k ∈ Finset.range 28, ComputationalGeometry.ek x k) := by
  classical
  unfold k28Weighted
  unfold ComputationalGeometry.ekLe
  simp only [Fin.sum_univ_succ, Finset.sum_range_succ]
  simp_all only [
    ek_eq_zero_of_gt13 hx (by omega : 13 < 14),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 15),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 16),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 17),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 18),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 19),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 20),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 21),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 22),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 23),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 24),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 25),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 26),
    ek_eq_zero_of_gt13 hx (by omega : 13 < 27)]
  simp [Finset.sum_range_succ] at *
  ring_nf

/-- The published edge lower bounds and an exact count of 7233 force the
entire cumulative edge vector for every 28-point set in general position. -/
theorem k28_pointSet_unique_edge_vector {x : Fin 28 → Point2D}
    (hx : NoThreeCollinear x)
    (hcross : ComputationalGeometry.crossings x = 7233)
    (hL : ∀ i : Fin 13,
      k28LowerBounds i ≤ ComputationalGeometry.ekLe x i.val) :
    (fun i : Fin 13 => ComputationalGeometry.ekLe x i.val) = k28LowerBounds := by
  have htotal := ComputationalGeometry.sum_ek hx
  have hcrossId := ComputationalGeometry.crossings_add_sum_ek hx
  norm_num [Nat.choose] at htotal hcrossId
  have hweightedCross :
      (∑ k ∈ Finset.range 28,
        k * (26 - k) * ComputationalGeometry.ek x k) = 54192 := by
    omega
  have hsum := k28_cumulative_summation_identity x hx
  rw [htotal] at hsum
  have hweighted :
      k28Weighted (fun i => ComputationalGeometry.ekLe x i.val) = 9690 := by
    omega
  exact k28_unique_edge_vector _ hL hweighted

/-- The recorded `L₀,...,L₁₂` hypotheses imply the corresponding 7233
crossing lower bound for point sets. -/
theorem k28_pointSet_crossings_lower_bound {x : Fin 28 → Point2D}
    (hx : NoThreeCollinear x)
    (hL : ∀ i : Fin 13,
      k28LowerBounds i ≤ ComputationalGeometry.ekLe x i.val) :
    7233 ≤ ComputationalGeometry.crossings x := by
  have htotal := ComputationalGeometry.sum_ek hx
  have hcrossId := ComputationalGeometry.crossings_add_sum_ek hx
  norm_num [Nat.choose] at htotal hcrossId
  have hsum := k28_cumulative_summation_identity x hx
  rw [htotal] at hsum
  have hweighted : 9690 ≤ k28Weighted (fun i => ComputationalGeometry.ekLe x i.val) := by
    unfold k28Weighted
    calc
      9690 = ∑ i : Fin 13, (25 - 2 * i.val) * k28LowerBounds i := by
        exact k28LowerBounds_weighted.symm
      _ ≤
          ∑ i : Fin 13, (25 - 2 * i.val) * ComputationalGeometry.ekLe x i.val := by
            apply Finset.sum_le_sum
            intro i hi
            exact Nat.mul_le_mul_left _ (hL i)
      _ = k28Weighted (fun i => ComputationalGeometry.ekLe x i.val) := rfl
  omega

end LeanGeometricGraphTheory
