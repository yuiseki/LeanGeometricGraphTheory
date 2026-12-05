import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace LeanGeometricGraphTheory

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

end LeanGeometricGraphTheory
