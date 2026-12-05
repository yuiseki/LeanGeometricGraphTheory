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

namespace AdjacentSwap

theorem map {α β : Type*} {p : ℕ} {before after : List α}
    (h : AdjacentSwap p before after) (f : α → β) :
    AdjacentSwap p (before.map f) (after.map f) := by
  rcases h with ⟨pre, a, b, suffix, hp, hb, ha⟩
  refine ⟨pre.map f, f a, f b, suffix.map f, ?_, ?_, ?_⟩
  · simpa using hp
  · simp [hb, List.map_append]
  · simp [ha, List.map_append]

theorem prefix_at_boundary {α : Type*} {p : ℕ} {before after : List α}
    (h : AdjacentSwap p before after) :
    ∃ (pre : List α) (a b : α), pre.length = p ∧
      before.take (p + 1) = pre ++ [a] ∧
      after.take (p + 1) = pre ++ [b] := by
  rcases h with ⟨pre, a, b, suffix, hp, hb, ha⟩
  refine ⟨pre, a, b, hp, ?_, ?_⟩
  · rw [hb]
    simp [List.take_append, hp]
  · rw [ha]
    simp [List.take_append, hp]

theorem suffix_at_boundary {α : Type*} {p : ℕ} {before after : List α}
    (h : AdjacentSwap p before after) :
    ∃ (pre : List α) (a b : α) (suffix : List α), pre.length = p ∧
      before.drop (p + 1) = b :: suffix ∧
      after.drop (p + 1) = a :: suffix := by
  rcases h with ⟨pre, a, b, suffix, hp, hb, ha⟩
  have hdrop : pre.drop (p + 1) = [] :=
    List.drop_eq_nil_of_le (by omega)
  refine ⟨pre, a, b, suffix, hp, ?_, ?_⟩
  · rw [hb]
    simp [List.drop_append, hp, hdrop]
  · rw [ha]
    simp [List.drop_append, hp, hdrop]

end AdjacentSwap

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

theorem isCriticalLE_mono (H : SimpleHalfperiod n) {k l : ℕ}
    (hkl : k ≤ l) {t : Fin (Nat.choose n 2)} :
    H.isCriticalLE k t → H.isCriticalLE l t := by
  intro h
  simp only [isCriticalLE] at h ⊢
  rcases h with h | h
  · exact Or.inl (Nat.le_trans h (by omega))
  · exact Or.inr (Nat.le_trans h (by omega))

theorem criticalCountLE_mono (H : SimpleHalfperiod n) {k l : ℕ}
    (hkl : k ≤ l) : H.criticalCountLE k ≤ H.criticalCountLE l := by
  classical
  unfold criticalCountLE
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact H.isCriticalLE_mono hkl ht

end SimpleHalfperiod

end LeanGeometricGraphTheory
