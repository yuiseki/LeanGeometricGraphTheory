import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

namespace LeanGeometricGraphTheory

/-- A swap of adjacent entries at zero-based position `p`. -/
def AdjacentSwap {α : Type*} (p : ℕ) (before after : List α) : Prop :=
  ∃ pre a b suffix,
    pre.length = p ∧
    before = pre ++ [a, b] ++ suffix ∧
    after = pre ++ [b, a] ++ suffix

/-- A finite simple allowable sequence (halfperiod), represented by its
permutation states and adjacent swaps. `crossed` records the unordered pair
swapped at each event in increasing label order. The endpoint and pair-once
conditions encode the halfperiod property; no geometric realization is
asserted. -/
structure SimpleHalfperiod (n : ℕ) where
  states : Fin (Nat.choose n 2 + 1) → List (Fin n)
  positions : Fin (Nat.choose n 2) → Fin (n - 1)
  crossed : Fin (Nat.choose n 2) → Fin n × Fin n
  states_are_permutations : ∀ i, (states i).Perm (List.finRange n)
  starts_at_identity : states 0 = List.finRange n
  ends_at_reverse : states (Fin.last _) = (List.finRange n).reverse
  adjacent_event : ∀ t,
    AdjacentSwap (positions t).val (states (Fin.castSucc t)) (states t.succ)
  records_crossed_pair : ∀ t,
    ∃ pre a b suffix,
      pre.length = (positions t).val ∧
      states (Fin.castSucc t) = pre ++ [a, b] ++ suffix ∧
      states t.succ = pre ++ [b, a] ++ suffix ∧
      crossed t = (min a b, max a b)
  every_pair_swaps_once : ∀ a b, a < b → ∃! t, crossed t = (a, b)

namespace SimpleHalfperiod

variable {n : ℕ}

/-- A swap in positions `1,...,k` or `n-k,...,n-1` is `(≤ k)`-critical.
Positions in the structure are zero-based, so the left position is `p+1`. -/
def isCriticalLE (H : SimpleHalfperiod n) (k : ℕ)
    (t : Fin (Nat.choose n 2)) : Prop :=
  (H.positions t).val + 1 ≤ k ∨ n - ((H.positions t).val + 1) ≤ k

/-- The number of `(≤ k)`-critical transpositions in a halfperiod. -/
noncomputable def criticalCountLE (H : SimpleHalfperiod n) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (H.isCriticalLE k)).card

end SimpleHalfperiod

end LeanGeometricGraphTheory
