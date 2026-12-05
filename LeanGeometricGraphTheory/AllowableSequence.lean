import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

/-- Reversing both states of an adjacent swap reflects its zero-based
position across the list: `p` becomes `n - 2 - p`. -/
theorem reverse {α : Type*} {p n : ℕ} {before after : List α}
    (h : AdjacentSwap p before after)
    (hlen : before.length = n) :
    AdjacentSwap (n - 2 - p) before.reverse after.reverse := by
  rcases h with ⟨pre, a, b, suffix, hp, hb, ha⟩
  have hlen' : pre.length + 2 + suffix.length = n := by
    rw [hb] at hlen
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  have hpos : suffix.length = n - 2 - p := by omega
  refine ⟨suffix.reverse, b, a, pre.reverse, ?_, ?_, ?_⟩
  · simpa using hpos
  · rw [hb]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil]
    simp [List.append_assoc]
  · rw [ha]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil]
    simp [List.append_assoc]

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

theorem countP_take_eq_of_not_boundary {α : Type*} {p r : ℕ}
    {before after : List α} (h : AdjacentSwap p before after)
    (q : α → Bool) (hr : p + 1 ≠ r) :
    (before.take r).countP q = (after.take r).countP q := by
  rcases h with ⟨pre, a, b, suffix, hp, hb, ha⟩
  rcases lt_or_gt_of_ne hr with hpr | hrp
  · have hlen : p + 2 ≤ r := by omega
    have hbefore : (pre ++ [a, b] ++ suffix).take r =
        pre ++ [a, b] ++ suffix.take (r - (p + 2)) := by
      have hwhole : (pre ++ [a, b]).length ≤ r := by simp [hp]; omega
      rw [List.take_append, List.take_of_length_le hwhole]
      simp [List.length_append, hp]
    have hafter : (pre ++ [b, a] ++ suffix).take r =
        pre ++ [b, a] ++ suffix.take (r - (p + 2)) := by
      have hwhole : (pre ++ [b, a]).length ≤ r := by simp [hp]; omega
      rw [List.take_append, List.take_of_length_le hwhole]
      simp [List.length_append, hp]
    rw [hb, ha, hbefore, hafter]
    by_cases hqa : q a = true <;> by_cases hqb : q b = true <;>
      simp [List.countP_append, hqa, hqb, Nat.add_comm]
  · have hlen : r ≤ p := by omega
    have hpre : r ≤ pre.length := by omega
    have hbefore : (pre ++ [a, b] ++ suffix).take r = pre.take r := by
      rw [List.append_assoc, List.take_append_of_le_length hpre]
    have hafter : (pre ++ [b, a] ++ suffix).take r = pre.take r := by
      rw [List.append_assoc, List.take_append_of_le_length hpre]
    rw [hb, ha, hbefore, hafter]

theorem countP_take_le_of_boundary {α : Type*} {p : ℕ}
    {before after : List α} (h : AdjacentSwap p before after)
    (q : α → Bool) :
    (after.take (p + 1)).countP q ≤ (before.take (p + 1)).countP q + 1 := by
  obtain ⟨pre, a, b, hpre, hbefore, hafter⟩ := h.prefix_at_boundary
  rw [hbefore, hafter]
  by_cases hqa : q a = true <;> by_cases hqb : q b = true
  · simp [List.countP_append, hqa, hqb]
  · simp [List.countP_append, hqa, hqb]
    omega
  · simp [List.countP_append, hqa, hqb]
  · simp [List.countP_append, hqa, hqb]

end AdjacentSwap

/-- The predicate defining a `(≤ k)`-critical boundary is invariant under
reflection of the boundary number in a length-`n` sequence. -/
theorem criticalBoundary_reflect (n r k : ℕ) (hr : r ≤ n) :
    (n - r ≤ k ∨ n - (n - r) ≤ k) ↔ (r ≤ k ∨ n - r ≤ k) := by
  rw [Nat.sub_sub_self hr]
  exact Or.comm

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

/-- The two-halfperiod extension: after the original halfperiod, continue
from its reversed endpoint by reversing every state. -/
def extendedStates (H : SimpleHalfperiod n) (i : ℕ)
    (hi : i ≤ 2 * Nat.choose n 2) : List (Fin n) :=
  let m := Nat.choose n 2
  if h : i ≤ m then H.states ⟨i, by omega⟩
  else (H.states ⟨i - m, by omega⟩).reverse

theorem extendedStates_connection (H : SimpleHalfperiod n) :
    H.extendedStates (Nat.choose n 2) (by omega) =
      (H.extendedStates 0 (by omega)).reverse := by
  let m := Nat.choose n 2
  have hmidx : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := by
    apply Fin.ext
    rfl
  dsimp [extendedStates, m]
  rw [dif_pos (by omega), hmidx, H.ends_at_reverse, H.starts_at_identity]

theorem extendedStates_adjacent (H : SimpleHalfperiod n)
    (i : ℕ) (hi : i < 2 * Nat.choose n 2) :
    ∃ p, AdjacentSwap p (H.extendedStates i (by omega))
      (H.extendedStates (i + 1) (by omega)) := by
  let m := Nat.choose n 2
  by_cases hfirst : i < m
  · let e : Fin m := ⟨i, hfirst⟩
    refine ⟨(H.positions e).val, ?_⟩
    have hi1 : i + 1 ≤ m := by omega
    have hleft : H.extendedStates i (by omega) =
        H.states (Fin.castSucc e) := by
      simp only [extendedStates]
      split_ifs with h
      · rfl
      · omega
    have hright : H.extendedStates (i + 1) (by omega) =
        H.states e.succ := by
      simp only [extendedStates]
      split_ifs with h
      · rfl
      · omega
    rw [hleft, hright]
    exact H.adjacent_event e
  · have him : m ≤ i := by omega
    let j : Fin m := ⟨i - m, by omega⟩
    have hlen : (H.states (Fin.castSucc j)).length = n := by
      have hp := H.states_are_permutations (Fin.castSucc j)
      rw [hp.length_eq]
      simp
    have hrev := (H.adjacent_event j).reverse hlen
    have hleft : H.extendedStates i (by omega) =
        (H.states (Fin.castSucc j)).reverse := by
      by_cases hieq : i = m
      · subst i
        have hj : j = ⟨0, by omega⟩ := by apply Fin.ext; simp [j]
        subst j
        have hmidx : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := by
          apply Fin.ext
          rfl
        simp [extendedStates, m, hmidx, H.ends_at_reverse,
          H.starts_at_identity]
      · have hgt : m < i := by omega
        simp [extendedStates, m, Nat.not_le_of_gt hgt, j]
    have hright : H.extendedStates (i + 1) (by omega) =
        (H.states j.succ).reverse := by
      have hgt : m < i + 1 := by omega
      have hjval : (i + 1) - m = j.val + 1 := by simp [j]; omega
      simp [extendedStates, m, Nat.not_le_of_gt hgt, j, hjval]
    refine ⟨n - 2 - (H.positions j).val, ?_⟩
    simpa [hleft, hright] using hrev

/-- The second half of the doubled path is the reverse of its first half,
including the shared midpoint. -/
theorem extendedStates_rotate_endpoint (H : SimpleHalfperiod n)
    (u : ℕ) (hu : u ≤ Nat.choose n 2) :
    H.extendedStates (u + Nat.choose n 2) (by omega) =
      (H.extendedStates u (by omega)).reverse := by
  by_cases hu0 : u = 0
  · subst u
    simpa [Nat.add_comm] using H.extendedStates_connection
  · have hmid : Nat.choose n 2 < u + Nat.choose n 2 := by omega
    have huBound : u + Nat.choose n 2 ≤
        2 * Nat.choose n 2 := by omega
    have huFirst : u < Nat.choose n 2 + 1 := by omega
    have hleft : H.extendedStates (u + Nat.choose n 2) huBound =
        (H.states ⟨u, huFirst⟩).reverse := by
      simp only [extendedStates]
      split_ifs with h
      · omega
      · apply congrArg List.reverse
        apply congrArg H.states
        apply Fin.ext
        change u + Nat.choose n 2 - Nat.choose n 2 = u
        omega
    have hright : H.extendedStates u (by omega) =
        H.states ⟨u, huFirst⟩ := by
      simp only [extendedStates]
      split_ifs; congr 1
    rw [hleft, hright]

/-- States in the halfperiod window beginning at `u`. -/
def rotatedStates (H : SimpleHalfperiod n) (u : ℕ)
    (hu : u ≤ Nat.choose n 2) :
    Fin (Nat.choose n 2 + 1) → List (Fin n) := fun i =>
  H.extendedStates (u + i.val) (by omega)

theorem rotatedStates_endpoint (H : SimpleHalfperiod n)
    (u : ℕ) (hu : u ≤ Nat.choose n 2) :
    H.rotatedStates u hu (Fin.last _) =
      (H.rotatedStates u hu 0).reverse := by
  have h := H.extendedStates_rotate_endpoint u hu
  simpa [rotatedStates] using h

/-- The potential counting labels from `B` in the first `r` positions of a
halfperiod state. -/
def prefixPotential (H : SimpleHalfperiod n) (B : Finset (Fin n)) (r : ℕ)
    (i : Fin (Nat.choose n 2 + 1)) : ℕ :=
  ((H.states i).take r).countP (fun x => x ∈ B)

theorem prefixPotential_event_eq_of_not_boundary
    (H : SimpleHalfperiod n) (B : Finset (Fin n)) (r : ℕ)
    (e : Fin (Nat.choose n 2))
    (hr : (H.positions e).val + 1 ≠ r) :
    H.prefixPotential B r e.succ = H.prefixPotential B r e.castSucc := by
  classical
  simpa [prefixPotential] using
    (AdjacentSwap.countP_take_eq_of_not_boundary (H.adjacent_event e)
      (fun x => decide (x ∈ B)) hr).symm

theorem prefixPotential_event_le_of_boundary
    (H : SimpleHalfperiod n) (B : Finset (Fin n))
    (e : Fin (Nat.choose n 2)) :
    H.prefixPotential B ((H.positions e).val + 1) e.succ ≤
      H.prefixPotential B ((H.positions e).val + 1) e.castSucc + 1 := by
  classical
  exact AdjacentSwap.countP_take_le_of_boundary (H.adjacent_event e)
    (fun x => decide (x ∈ B))

theorem prefixPotential_event_le
    (H : SimpleHalfperiod n) (B : Finset (Fin n)) (r : ℕ)
    (e : Fin (Nat.choose n 2)) :
    H.prefixPotential B r e.succ ≤ H.prefixPotential B r e.castSucc +
      if (H.positions e).val + 1 = r then 1 else 0 := by
  by_cases h : (H.positions e).val + 1 = r
  · simpa [h] using H.prefixPotential_event_le_of_boundary B e
  · have heq := H.prefixPotential_event_eq_of_not_boundary B r e h
    simpa [h] using le_of_eq heq

/-- Whether the event at natural index `i` crosses the one-based boundary `r`.
Out-of-range indices are assigned weight zero. -/
def boundarySwapWeight (H : SimpleHalfperiod n) (r i : ℕ) : ℕ :=
  if hi : i < Nat.choose n 2 then
    if (H.positions ⟨i, hi⟩).val + 1 = r then 1 else 0
  else 0

/-- Number of swaps at boundary `r` among events with indices in `[a,b)`. -/
def boundarySwapCount (H : SimpleHalfperiod n) (r a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b - a), H.boundarySwapWeight r (a + i)

def prefixPotentialAt (H : SimpleHalfperiod n) (B : Finset (Fin n))
    (r i : ℕ) (hi : i ≤ Nat.choose n 2) : ℕ :=
  H.prefixPotential B r ⟨i, Nat.lt_succ_of_le hi⟩

theorem countP_finRange_take_lt (n k t : ℕ) (hkt : k ≤ t) (hkn : k ≤ n) :
    ((List.finRange n).take k).countP (fun x => decide (t ≤ x.val)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkt' : k ≤ t := by omega
    have hkn' : k ≤ n := by omega
    have hi : k < (List.finRange n).length := by simp; omega
    rw [← List.take_concat_get' (List.finRange n) k hi, List.countP_append]
    rw [ih hkt' hkn']
    simp [List.getElem_finRange hi]
    omega

theorem countP_reverse_finRange_take_ge (n k t : ℕ)
    (hkt : k ≤ n - t) (hkn : k ≤ n) :
    (((List.finRange n).reverse).take k).countP
      (fun x => decide (t ≤ x.val)) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkt' : k ≤ n - t := by omega
    have hkn' : k ≤ n := by omega
    have hi : k < ((List.finRange n).reverse).length := by simp; omega
    rw [← List.take_concat_get' ((List.finRange n).reverse) k hi,
      List.countP_append, ih hkt' hkn']
    simp
    omega

/-- The tail labels are the last `k` labels in the initial identity order. -/
def tailLabels (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => n - k ≤ x.val)

theorem prefixPotential_initial_tail_zero (H : SimpleHalfperiod n) (k : ℕ)
    (hk : 2 * k < n) :
    H.prefixPotential (tailLabels n k) k 0 = 0 := by
  classical
  rw [prefixPotential, H.starts_at_identity]
  simpa [tailLabels] using countP_finRange_take_lt n k (n - k) (by omega) (by omega)

theorem prefixPotential_final_tail_eq (H : SimpleHalfperiod n) (k : ℕ)
    (hk : 2 * k < n) :
    H.prefixPotential (tailLabels n k) k (Fin.last (Nat.choose n 2)) = k := by
  classical
  rw [prefixPotential, H.ends_at_reverse]
  have hcalc : k ≤ n - (n - k) := by omega
  simpa [tailLabels] using
    (countP_reverse_finRange_take_ge n k (n - k) hcalc (by omega))

theorem boundarySwapCount_succ (H : SimpleHalfperiod n) (r a b : ℕ)
    (hab : a ≤ b) :
    H.boundarySwapCount r a (b + 1) =
      H.boundarySwapCount r a b + H.boundarySwapWeight r b := by
  unfold boundarySwapCount
  have hlen : b + 1 - a = (b - a) + 1 := by omega
  rw [hlen, Finset.sum_range_succ]
  have hidx : a + (b - a) = b := Nat.add_sub_of_le hab
  simp only [hidx]

theorem prefixPotentialAt_succ_le (H : SimpleHalfperiod n)
    (B : Finset (Fin n)) (r i : ℕ) (hi : i < Nat.choose n 2) :
    H.prefixPotentialAt B r (i + 1) (by omega) ≤
      H.prefixPotentialAt B r i (by omega) + H.boundarySwapWeight r i := by
  have hstep := H.prefixPotential_event_le B r ⟨i, hi⟩
  simpa [prefixPotentialAt, boundarySwapWeight, hi] using hstep

theorem prefixPotentialAt_add_le (H : SimpleHalfperiod n)
    (B : Finset (Fin n)) (r a d : ℕ)
    (hbound : a + d ≤ Nat.choose n 2) :
    H.prefixPotentialAt B r (a + d) hbound ≤
      H.prefixPotentialAt B r a (by omega) + H.boundarySwapCount r a (a + d) := by
  induction d with
  | zero => simp [boundarySwapCount]
  | succ d ih =>
    have hprev : a + d ≤ Nat.choose n 2 := by omega
    have hstep := H.prefixPotentialAt_succ_le B r (a + d) (by omega)
    have hrec := ih hprev
    have hcount := H.boundarySwapCount_succ r a (a + d) (by omega)
    have hbound' : a + d + 1 ≤ Nat.choose n 2 := by omega
    calc
      H.prefixPotentialAt B r (a + d + 1) hbound' ≤
          H.prefixPotentialAt B r (a + d) hprev + H.boundarySwapWeight r (a + d) := hstep
      _ ≤ H.prefixPotentialAt B r a (by omega) +
          H.boundarySwapCount r a (a + d) + H.boundarySwapWeight r (a + d) := by omega
      _ = H.prefixPotentialAt B r a (by omega) +
          H.boundarySwapCount r a (a + d + 1) := by rw [hcount]; omega

theorem prefixPotential_mono (H : SimpleHalfperiod n) (B : Finset (Fin n))
    {r R : ℕ} (hr : r ≤ R) (i : Fin (Nat.choose n 2 + 1)) :
    H.prefixPotential B r i ≤ H.prefixPotential B R i := by
  classical
  unfold prefixPotential
  have hlen : r + (R - r) = R := Nat.add_sub_of_le hr
  rw [← hlen, List.take_add, List.countP_append]
  omega

theorem prefixPotential_le_add_length_diff
    (H : SimpleHalfperiod n) (B : Finset (Fin n))
    {r R : ℕ} (hr : r ≤ R) (i : Fin (Nat.choose n 2 + 1)) :
    H.prefixPotential B R i ≤ H.prefixPotential B r i + (R - r) := by
  classical
  unfold prefixPotential
  have hlen : r + (R - r) = R := Nat.add_sub_of_le hr
  rw [← hlen, List.take_add, List.countP_append]
  have hcount := List.countP_le_length
    (p := fun x : Fin n => decide (x ∈ B))
    (l := ((H.states i).drop r).take (R - r))
  have htakeLen := List.length_take_le (R - r) ((H.states i).drop r)
  omega

theorem proposition5 (H : SimpleHalfperiod n) (k s t : ℕ)
    (hk : 2 * k < n)
    (hst : s ≤ t)
    (ht : t ≤ Nat.choose n 2) :
    3 * k ≤ n + H.boundarySwapCount k 0 s +
      H.boundarySwapCount (n - k) s t + H.boundarySwapCount k t (Nat.choose n 2) := by
  let B := tailLabels n k
  let m := Nat.choose n 2
  have hs : s ≤ Nat.choose n 2 := le_trans hst ht
  have h0 : H.prefixPotentialAt B k 0 (by omega) = 0 := by
    simpa [prefixPotentialAt, B] using H.prefixPotential_initial_tail_zero k hk
  have hm : H.prefixPotentialAt B k m (by omega) = k := by
    have hm' := H.prefixPotential_final_tail_eq k hk
    have hfin : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_of_le (Nat.le_refl m)⟩ :=
      Fin.ext rfl
    rw [hfin] at hm'
    simpa [prefixPotentialAt, m, B] using hm'
  have hfirst := H.prefixPotentialAt_add_le B k 0 s (by omega)
  have hfirst' : H.prefixPotentialAt B k s hs ≤ H.boundarySwapCount k 0 s := by
    simpa [h0] using hfirst
  have hsecond := H.prefixPotential_le_add_length_diff
    (B := B) (r := k) (R := n - k) (by omega) (⟨s, by omega⟩)
  have hsecond' : H.prefixPotentialAt B (n - k) s hs ≤
      H.prefixPotentialAt B k s hs + (n - 2 * k) := by
    have hdiff : n - k - k = n - 2 * k := by omega
    simpa [prefixPotentialAt, hdiff] using hsecond
  have hthird := H.prefixPotentialAt_add_le B (n - k) s (t - s) (by omega)
  have hthird' : H.prefixPotentialAt B (n - k) t ht ≤
      H.prefixPotentialAt B (n - k) s hs + H.boundarySwapCount (n - k) s t := by
    simpa [Nat.add_sub_of_le hst] using hthird
  have hfourth : H.prefixPotentialAt B k t ht ≤
      H.prefixPotentialAt B (n - k) t ht := by
    simpa [prefixPotentialAt] using
      H.prefixPotential_mono (B := B) (by omega) (⟨t, by omega⟩)
  have hfifth := H.prefixPotentialAt_add_le B k t (m - t) (by omega)
  have hfifth' : k ≤ H.prefixPotentialAt B k t ht +
      H.boundarySwapCount k t m := by
    have hsum : t + (m - t) = m := Nat.add_sub_of_le ht
    have hfifthAtM : H.prefixPotentialAt B k m (by omega) ≤
        H.prefixPotentialAt B k t ht + H.boundarySwapCount k t m := by
      simpa [hsum] using hfifth
    rw [hm] at hfifthAtM
    exact hfifthAtM
  have hcombined : k ≤ H.boundarySwapCount k 0 s + (n - 2 * k) +
      H.boundarySwapCount (n - k) s t + H.boundarySwapCount k t m := by
    calc
      k ≤ H.prefixPotentialAt B k t ht + H.boundarySwapCount k t m := hfifth'
      _ ≤ H.prefixPotentialAt B (n - k) t ht + H.boundarySwapCount k t m :=
        Nat.add_le_add_right hfourth _
      _ ≤ H.prefixPotentialAt B (n - k) s hs +
          H.boundarySwapCount (n - k) s t + H.boundarySwapCount k t m := by omega
      _ ≤ H.prefixPotentialAt B k s hs + (n - 2 * k) +
          H.boundarySwapCount (n - k) s t + H.boundarySwapCount k t m := by omega
      _ ≤ H.boundarySwapCount k 0 s + (n - 2 * k) +
          H.boundarySwapCount (n - k) s t + H.boundarySwapCount k t m := by omega
  have htwok : 2 * k + (n - 2 * k) = n := by omega
  calc
    3 * k = k + 2 * k := by omega
    _ ≤ (H.boundarySwapCount k 0 s + (n - 2 * k) +
        H.boundarySwapCount (n - k) s t + H.boundarySwapCount k t m) + 2 * k :=
      Nat.add_le_add_right hcombined (2 * k)
    _ = n + H.boundarySwapCount k 0 s +
        H.boundarySwapCount (n - k) s t + H.boundarySwapCount k t m := by omega

theorem proposition5_iff_subtraction_form (H : SimpleHalfperiod n)
    (k s t : ℕ) :
    3 * k - n ≤ H.boundarySwapCount k 0 s +
        H.boundarySwapCount (n - k) s t + H.boundarySwapCount k t (Nat.choose n 2) ↔
      3 * k ≤ n + H.boundarySwapCount k 0 s +
        H.boundarySwapCount (n - k) s t + H.boundarySwapCount k t (Nat.choose n 2) := by
  rw [Nat.sub_le_iff_le_add]
  omega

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
