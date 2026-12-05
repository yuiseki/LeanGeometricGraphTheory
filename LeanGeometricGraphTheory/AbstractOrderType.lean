import LeanGeometricGraphTheory.LeapsBridge

open ComputationalGeometry

namespace LeanGeometricGraphTheory

theorem not_all_equal_sign_three {u v w : ℝ} (hu : u ≠ 0)
    (hpos : ¬ (0 < u ∧ 0 < v ∧ 0 < w))
    (hneg : ¬ (u < 0 ∧ v < 0 ∧ w < 0)) :
    ¬ (SignType.sign u = SignType.sign v ∧ SignType.sign v = SignType.sign w) := by
  intro h
  cases hs : SignType.sign u with
  | zero => exact hu (sign_eq_zero_iff.mp hs)
  | pos =>
      have hv' : SignType.sign v = SignType.pos := h.1.symm.trans hs
      have hw' : SignType.sign w = SignType.pos := h.2.symm.trans hv'
      have hu1 : SignType.sign u = 1 := by simpa using hs
      have hv1 : SignType.sign v = 1 := by simpa using hv'
      have hw1 : SignType.sign w = 1 := by simpa using hw'
      exact hpos ⟨sign_eq_one_iff.mp hu1, sign_eq_one_iff.mp hv1, sign_eq_one_iff.mp hw1⟩
  | neg =>
      have hv' : SignType.sign v = SignType.neg := h.1.symm.trans hs
      have hw' : SignType.sign w = SignType.neg := h.2.symm.trans hv'
      have hu1 : SignType.sign u = -1 := by simpa using hs
      have hv1 : SignType.sign v = -1 := by simpa using hv'
      have hw1 : SignType.sign w = -1 := by simpa using hw'
      exact hneg ⟨sign_eq_neg_one_iff.mp hu1, sign_eq_neg_one_iff.mp hv1,
        sign_eq_neg_one_iff.mp hw1⟩

theorem not_all_equal_sign_four {u v w z : ℝ} (hu : u ≠ 0)
    (hsum : u + v + w + z = 0) :
    ¬ (SignType.sign u = SignType.sign v ∧ SignType.sign v = SignType.sign w ∧
      SignType.sign w = SignType.sign z) := by
  intro h
  cases hs : SignType.sign u with
  | zero => exact hu (sign_eq_zero_iff.mp hs)
  | pos =>
      have hv' : SignType.sign v = SignType.pos := h.1.symm.trans hs
      have hw' : SignType.sign w = SignType.pos := h.2.1.symm.trans hv'
      have hz' : SignType.sign z = SignType.pos := h.2.2.symm.trans hw'
      have hu1 : SignType.sign u = 1 := by simpa using hs
      have hv1 : SignType.sign v = 1 := by simpa using hv'
      have hw1 : SignType.sign w = 1 := by simpa using hw'
      have hz1 : SignType.sign z = 1 := by simpa using hz'
      linarith [sign_eq_one_iff.mp hu1, sign_eq_one_iff.mp hv1,
        sign_eq_one_iff.mp hw1, sign_eq_one_iff.mp hz1]
  | neg =>
      have hv' : SignType.sign v = SignType.neg := h.1.symm.trans hs
      have hw' : SignType.sign w = SignType.neg := h.2.1.symm.trans hv'
      have hz' : SignType.sign z = SignType.neg := h.2.2.symm.trans hw'
      have hu1 : SignType.sign u = -1 := by simpa using hs
      have hv1 : SignType.sign v = -1 := by simpa using hv'
      have hw1 : SignType.sign w = -1 := by simpa using hw'
      have hz1 : SignType.sign z = -1 := by simpa using hz'
      linarith [sign_eq_neg_one_iff.mp hu1, sign_eq_neg_one_iff.mp hv1,
        sign_eq_neg_one_iff.mp hw1, sign_eq_neg_one_iff.mp hz1]

theorem sign_pos_iff {r : ℝ} : 0 < SignType.sign r ↔ 0 < r := by
  have hpos : (0 : SignType) < SignType.pos := by decide
  constructor
  · intro h
    have hs : SignType.sign r = SignType.pos := by
      cases hsign : SignType.sign r <;> simp_all
    have hs' : SignType.sign r = 1 := by simpa using hs
    exact sign_eq_one_iff.mp hs'
  · intro hr
    rw [sign_pos hr]
    decide

/-- An acyclic uniform rank-three sign system. Its realization space is not
asserted to be nonempty. -/
structure AbstractOrderType (n : ℕ) where
  /-- The orientation sign attached to each ordered triple. -/
  χ : Fin n → Fin n → Fin n → SignType
  /-- Swapping the first two entries negates the sign. -/
  alternating₁₂ : ∀ i j k, χ j i k = -χ i j k
  /-- Swapping the last two entries negates the sign. -/
  alternating₂₃ : ∀ i j k, χ i k j = -χ i j k
  /-- Exactly the triples of distinct indices have nonzero sign. -/
  uniform : ∀ i j k, χ i j k ≠ 0 ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k
  /-- The three-term Grassmann--Plücker sign condition. -/
  grassmannPlucker : ∀ a b c d e,
    a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
    c ≠ d → c ≠ e → d ≠ e →
    ¬ (χ a b c * χ a d e = -(χ a b d * χ a c e) ∧
       -(χ a b d * χ a c e) = χ a b e * χ a c d)
  /-- The four-element circuit signs cannot all agree; this is acyclicity. -/
  acyclic : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (χ b c d = -χ a c d ∧ -χ a c d = χ a b d ∧ χ a b d = -χ a b c)

namespace AbstractOrderType

variable {n : ℕ}

/-- Relabel an abstract order type by a permutation of its elements. -/
def relabel (A : AbstractOrderType n) (σ : Equiv.Perm (Fin n)) :
    AbstractOrderType n where
  χ i j k := A.χ (σ i) (σ j) (σ k)
  alternating₁₂ := by
    intro i j k
    exact A.alternating₁₂ (σ i) (σ j) (σ k)
  alternating₂₃ := by
    intro i j k
    exact A.alternating₂₃ (σ i) (σ j) (σ k)
  uniform := by
    intro i j k
    simpa using A.uniform (σ i) (σ j) (σ k)
  grassmannPlucker := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde
    have hσ {x y : Fin n} (hxy : x ≠ y) : σ x ≠ σ y := fun heq =>
      hxy (σ.injective heq)
    apply A.grassmannPlucker (σ a) (σ b) (σ c) (σ d) (σ e)
    all_goals (apply hσ; assumption)
  acyclic := by
    intro a b c d hab hac had hbc hbd hcd
    have hσ {x y : Fin n} (hxy : x ≠ y) : σ x ≠ σ y := fun heq =>
      hxy (σ.injective heq)
    apply A.acyclic (σ a) (σ b) (σ c) (σ d)
    all_goals (apply hσ; assumption)

/-- Global sign negation represents reflection of the plane. -/
def reflect (A : AbstractOrderType n) : AbstractOrderType n where
  χ i j k := -A.χ i j k
  alternating₁₂ := by
    intro i j k
    rw [A.alternating₁₂]
  alternating₂₃ := by
    intro i j k
    rw [A.alternating₂₃]
  uniform := by
    intro i j k
    simpa using A.uniform i j k
  grassmannPlucker := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde h
    apply A.grassmannPlucker a b c d e hab hac had hae hbc hbd hbe hcd hce hde
    simpa [mul_neg, neg_mul, neg_neg] using h
  acyclic := by
    intro a b c d hab hac had hbc hbd hcd h
    apply A.acyclic a b c d hab hac had hbc hbd hcd
    constructor
    · have h' := congrArg (fun z : SignType => -z) h.1
      simpa using h'
    constructor
    · have h' := congrArg (fun z : SignType => -z) h.2.1
      simpa using h'
    · have h' := congrArg (fun z : SignType => -z) h.2.2
      simpa using h'

end AbstractOrderType

/-- The orientation signs of a real planar configuration form an abstract
order type, without any converse realizability assertion. -/
noncomputable def AbstractOrderType.ofPointSet {n : ℕ} (x : Fin n → Point2D)
    (hx : NoThreeCollinear x) : AbstractOrderType n where
  χ := ComputationalGeometry.orderType x
  alternating₁₂ := ComputationalGeometry.orderType_swap₁₂ x
  alternating₂₃ := ComputationalGeometry.orderType_swap₂₃ x
  uniform := by
    intro i j k
    constructor
    · intro h
      have hijk : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
        by_contra hn
        simp only [not_and_or, not_not] at hn
        rcases hn with hij | hik | hjk
        · subst j
          simp [ComputationalGeometry.orderType] at h
        · subst k
          simp [ComputationalGeometry.orderType] at h
        · subst k
          simp [ComputationalGeometry.orderType] at h
      exact hijk
    · rintro ⟨hij, hik, hjk⟩
      intro hzero
      exact hx i j k hij hik hjk (sign_eq_zero_iff.mp hzero)
  grassmannPlucker := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde hsign
    have hterms : SignType.sign
        (orient (x a) (x b) (x c) * orient (x a) (x d) (x e)) =
        SignType.sign (-(orient (x a) (x b) (x d) * orient (x a) (x c) (x e))) ∧
      SignType.sign (-(orient (x a) (x b) (x d) * orient (x a) (x c) (x e))) =
        SignType.sign (orient (x a) (x b) (x e) * orient (x a) (x c) (x d)) := by
      constructor
      · simpa [ComputationalGeometry.orderType, sign_mul, Left.sign_neg] using hsign.1
      · simpa [ComputationalGeometry.orderType, sign_mul, Left.sign_neg] using hsign.2
    have hnonzero (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
        orient (x i) (x j) (x k) ≠ 0 := hx i j k hij hik hjk
    exact not_all_equal_sign_three
      (mul_ne_zero (hnonzero a b c hab hac hbc) (hnonzero a d e had hae hde))
      (ComputationalGeometry.plucker_signs (x a) (x b) (x c) (x d) (x e)).1
      (ComputationalGeometry.plucker_signs (x a) (x b) (x c) (x d) (x e)).2 hterms
  acyclic := by
    intro a b c d hab hac had hbc hbd hcd hsign
    have hfour := ComputationalGeometry.orient_four (x a) (x b) (x c) (x d)
    have hsum : orient (x b) (x c) (x d) + -orient (x a) (x c) (x d) +
        orient (x a) (x b) (x d) + -orient (x a) (x b) (x c) = 0 := by
      linarith [hfour]
    have hsigns :
        SignType.sign (orient (x b) (x c) (x d)) =
          SignType.sign (-orient (x a) (x c) (x d)) ∧
        SignType.sign (-orient (x a) (x c) (x d)) =
          SignType.sign (orient (x a) (x b) (x d)) ∧
        SignType.sign (orient (x a) (x b) (x d)) =
          SignType.sign (-orient (x a) (x b) (x c)) := by
      constructor
      · simpa [ComputationalGeometry.orderType, Left.sign_neg] using hsign.1
      constructor
      · simpa [ComputationalGeometry.orderType, Left.sign_neg] using hsign.2.1
      · simpa [ComputationalGeometry.orderType, Left.sign_neg] using hsign.2.2
    exact not_all_equal_sign_four (hx b c d hbc hbd hcd) hsum hsigns

namespace AbstractOrderType

open Finset

variable {n : ℕ}

/-- Number of abstract points with positive sign to the left of an oriented pair. -/
noncomputable def leftCount (A : AbstractOrderType n) (i j : Fin n) : ℕ :=
  (univ.filter fun k => 0 < A.χ i j k).card

/-- Global sign negation exchanges the two sides of each oriented edge. -/
theorem leftCount_reflect (A : AbstractOrderType n) (i j : Fin n) :
    leftCount (reflect A) i j = leftCount A j i := by
  classical
  unfold leftCount
  congr 1
  ext k
  simp [reflect, ← A.alternating₁₂]

theorem leftCount_relabel (A : AbstractOrderType n) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    leftCount (relabel A σ) i j = leftCount A (σ i) (σ j) := by
  classical
  unfold leftCount
  apply Finset.card_bijective σ σ.bijective
  intro k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- The smaller side count of an abstract edge. -/
noncomputable def edgeLevel (A : AbstractOrderType n) (i j : Fin n) : ℕ :=
  min (leftCount A i j) (leftCount A j i)

theorem edgeLevel_reflect (A : AbstractOrderType n) (i j : Fin n) :
    edgeLevel (reflect A) i j = edgeLevel A i j := by
  simp [edgeLevel, leftCount_reflect, Nat.min_comm]

theorem edgeLevel_relabel (A : AbstractOrderType n) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    edgeLevel (relabel A σ) i j = edgeLevel A (σ i) (σ j) := by
  simp [edgeLevel, leftCount_relabel]

/-- Each unordered abstract edge is listed once with its smaller-side count. -/
noncomputable def kEdges (A : AbstractOrderType n) (k : ℕ) :
    Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1 < e.2 ∧ edgeLevel A e.1 e.2 = k

/-- Number of abstract edges at level `k`. -/
noncomputable def ek (A : AbstractOrderType n) (k : ℕ) : ℕ := (kEdges A k).card

/-- Number of abstract edges of level at most `k`. -/
noncomputable def ekLe (A : AbstractOrderType n) (k : ℕ) : ℕ :=
  ∑ j ∈ range (k + 1), ek A j

theorem kEdges_reflect (A : AbstractOrderType n) (k : ℕ) :
    kEdges (reflect A) k = kEdges A k := by
  classical
  ext e
  simp [kEdges, edgeLevel_reflect]

theorem ek_reflect (A : AbstractOrderType n) (k : ℕ) :
    ek (reflect A) k = ek A k := by
  simp [ek, kEdges_reflect]

theorem ekLe_reflect (A : AbstractOrderType n) (k : ℕ) :
    ekLe (reflect A) k = ekLe A k := by
  simp [ekLe, ek_reflect]

/-- Counting each abstract edge in both directions gives twice `ek`. -/
theorem two_mul_ek (A : AbstractOrderType n) (k : ℕ) :
    2 * ek A k =
      (univ.filter fun e : Fin n × Fin n =>
        e.1 ≠ e.2 ∧ edgeLevel A e.1 e.2 = k).card := by
  classical
  have hset : (univ.filter fun e : Fin n × Fin n =>
      e.1 ≠ e.2 ∧ edgeLevel A e.1 e.2 = k) =
      kEdges A k ∪ (kEdges A k).image Prod.swap := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image,
      kEdges, mem_univ, true_and]
    constructor
    · rintro ⟨hne, hk⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, hk⟩
      · exact Or.inr ⟨e.swap, ⟨h, by simpa [edgeLevel, Nat.min_comm] using hk⟩,
          Prod.swap_swap e⟩
    · rintro (⟨h, hk⟩ | ⟨e', ⟨h, hk⟩, rfl⟩)
      · exact ⟨h.ne, hk⟩
      · exact ⟨h.ne', by simpa [edgeLevel, Nat.min_comm] using hk⟩
  rw [hset, card_union_of_disjoint,
    card_image_of_injective _ Prod.swap_injective, ek]
  · ring
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨e', he'', rfl⟩ := mem_image.mp he'
    simp only [kEdges, mem_filter, mem_univ, true_and] at he he''
    exact (not_lt_of_ge he.1.le) he''.1

/-- Abstract `e_k` is unchanged by any relabelling of the ground set. -/
theorem ek_relabel (A : AbstractOrderType n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ek (relabel A σ) k = ek A k := by
  classical
  have hlevel : ∀ i j, edgeLevel (relabel A σ) i j = edgeLevel A (σ i) (σ j) :=
    fun i j => edgeLevel_relabel A σ i j
  have hc :
      (univ.filter fun e : Fin n × Fin n =>
        e.1 ≠ e.2 ∧ edgeLevel (relabel A σ) e.1 e.2 = k).card =
      (univ.filter fun e : Fin n × Fin n =>
        e.1 ≠ e.2 ∧ edgeLevel A e.1 e.2 = k).card := by
    refine card_bij (fun e _ => (σ e.1, σ e.2)) ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he ⊢
      rw [hlevel] at he
      exact ⟨mem_univ _, σ.injective.ne he.2.1, he.2.2⟩
    · intro e _ e' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (σ.injective h.1) (σ.injective h.2)
    · intro e he
      refine ⟨(σ.symm e.1, σ.symm e.2), ?_, by simp⟩
      rw [mem_filter] at he ⊢
      refine ⟨mem_univ _, σ.symm.injective.ne he.2.1, ?_⟩
      rw [hlevel]
      simpa using he.2.2
  have h1 := two_mul_ek (relabel A σ) k
  have h2 := two_mul_ek A k
  omega

/-- Abstract cumulative edge counts are unchanged by relabelling. -/
theorem ekLe_relabel (A : AbstractOrderType n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ekLe (relabel A σ) k = ekLe A k := by
  simp [ekLe, ek_relabel]

theorem leftCount_ofPointSet {x : Fin n → Point2D} (hx : NoThreeCollinear x)
    (i j : Fin n) :
    leftCount (AbstractOrderType.ofPointSet x hx) i j =
      ComputationalGeometry.leftCount x i j := by
  classical
  unfold leftCount ComputationalGeometry.leftCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change 0 < SignType.sign (orient (x i) (x j) (x k)) ↔
    0 < orient (x i) (x j) (x k)
  exact sign_pos_iff

theorem edgeLevel_ofPointSet {x : Fin n → Point2D} (hx : NoThreeCollinear x)
    (i j : Fin n) :
    edgeLevel (AbstractOrderType.ofPointSet x hx) i j =
      ComputationalGeometry.edgeLevel x i j := by
  simp [edgeLevel, ComputationalGeometry.edgeLevel, leftCount_ofPointSet]

theorem kEdges_ofPointSet {x : Fin n → Point2D} (hx : NoThreeCollinear x)
    (k : ℕ) :
    kEdges (AbstractOrderType.ofPointSet x hx) k = ComputationalGeometry.kEdges x k := by
  classical
  ext e
  simp [kEdges, ComputationalGeometry.kEdges, edgeLevel_ofPointSet]

theorem ek_ofPointSet {x : Fin n → Point2D} (hx : NoThreeCollinear x)
    (k : ℕ) :
    ek (AbstractOrderType.ofPointSet x hx) k = ComputationalGeometry.ek x k := by
  simp [ek, ComputationalGeometry.ek, kEdges_ofPointSet]

theorem ekLe_ofPointSet {x : Fin n → Point2D} (hx : NoThreeCollinear x)
    (k : ℕ) :
    ekLe (AbstractOrderType.ofPointSet x hx) k = ComputationalGeometry.ekLe x k := by
  simp [ekLe, ComputationalGeometry.ekLe, ek_ofPointSet]

end AbstractOrderType

end LeanGeometricGraphTheory
