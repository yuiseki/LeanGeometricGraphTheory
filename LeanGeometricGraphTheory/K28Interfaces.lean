import LeanGeometricGraphTheory.K28Arithmetic

open ComputationalGeometry

namespace LeanGeometricGraphTheory

/-- The unique cumulative edge vector forced by the recorded `L₀,...,L₁₂`
bounds and 7233 crossings. -/
def IsVectorB (A : AbstractOrderType 28) : Prop :=
  ∀ i : Fin 13, AbstractOrderType.ekLe A i.val = k28LowerBounds i

noncomputable instance (A : AbstractOrderType 28) : Decidable (IsVectorB A) :=
  Classical.propDecidable _

/-- Expose the decision procedure so its classical dependency is auditable. -/
noncomputable def decideIsVectorB (A : AbstractOrderType 28) :
    Decidable (IsVectorB A) := inferInstance

/-- M2's point-set target, stated in the external project's native form. -/
def M2Has7233PointSet : Prop :=
  ∃ p : Fin 28 → ℝ × ℝ,
    LeapsInBounds.RectilinearCrossing.GeneralPosition p ∧
      LeapsInBounds.RectilinearCrossing.crossings p = 7233

/-- The common M0 reduction: if no realized order type has vector `b`, then
the assumed published edge bounds imply the 7234 lower-bound interface. -/
theorem lowerBound_7234_of_no_realized_vectorB
    (hL : ∀ p : Fin 28 → ℝ × ℝ,
      LeapsInBounds.RectilinearCrossing.GeneralPosition p →
      ∀ i : Fin 13,
        k28LowerBounds i ≤
          ComputationalGeometry.ekLe (pairToPoint ∘ p) i.val)
    (hNoVector : ∀ (x : Fin 28 → Point2D) (hx : NoThreeCollinear x),
      ¬ IsVectorB (AbstractOrderType.ofPointSet x hx)) :
    LeapsInBounds.RectilinearCrossing.LowerBound 28 7234 := by
  intro p hp
  let x : Fin 28 → Point2D := pairToPoint ∘ p
  have hgp := (leaps_generalPosition_iff p).mp hp
  have hx : NoThreeCollinear x := by
    simpa only [x, Function.comp_apply] using hgp.2
  have hLx : ∀ i : Fin 13, k28LowerBounds i ≤ ComputationalGeometry.ekLe x i.val := by
    intro i
    simpa only [x] using hL p hp i
  have hlow := k28_pointSet_crossings_lower_bound hx hLx
  have hce : LeapsInBounds.RectilinearCrossing.crossings p =
      ComputationalGeometry.crossings x := by
    simpa [x] using leaps_crossings_eq p
  by_contra hnot
  have hupper : LeapsInBounds.RectilinearCrossing.crossings p ≤ 7233 := by omega
  have hcross : ComputationalGeometry.crossings x = 7233 := by
    omega
  have hvec := k28_pointSet_unique_edge_vector hx hcross hLx
  have hB : IsVectorB (AbstractOrderType.ofPointSet x hx) := by
    intro i
    rw [AbstractOrderType.ekLe_ofPointSet hx]
    exact congrFun hvec i
  exact hNoVector x hx hB

/-- M1 interface: excluding `IsVectorB` for every abstract order type is a
stronger exclusion than the one needed for realized point sets. -/
theorem m1_lowerBound_7234
    (hNoAbstract : ¬ ∃ A : AbstractOrderType 28, IsVectorB A)
    (hL : ∀ p : Fin 28 → ℝ × ℝ,
      LeapsInBounds.RectilinearCrossing.GeneralPosition p →
      ∀ i : Fin 13,
        k28LowerBounds i ≤
          ComputationalGeometry.ekLe (pairToPoint ∘ p) i.val) :
    LeapsInBounds.RectilinearCrossing.LowerBound 28 7234 := by
  apply lowerBound_7234_of_no_realized_vectorB hL
  intro x hx hB
  exact hNoAbstract ⟨AbstractOrderType.ofPointSet x hx, hB⟩

/-- The M2 target is equivalent to the corresponding Euclidean point-set
statement checked by the existing crossing-count bridge. -/
theorem m2_target_iff_euclidean : M2Has7233PointSet ↔
    ∃ x : Fin 28 → Point2D,
      Function.Injective x ∧ NoThreeCollinear x ∧
        ComputationalGeometry.crossings x = 7233 := by
  constructor
  · rintro ⟨p, hp, hcross⟩
    have hgp := (leaps_generalPosition_iff p).mp hp
    refine ⟨pairToPoint ∘ p, ?_, hgp.2, ?_⟩
    · intro i j heq
      apply hgp.1
      apply congrArg pointToPair at heq
      simpa using heq
    · rw [← leaps_crossings_eq p]
      exact hcross
  · rintro ⟨x, hinj, hx, hcross⟩
    let p := fun i => pointToPair (x i)
    refine ⟨p, (leaps_generalPosition_iff p).2 ⟨?_, ?_⟩, ?_⟩
    · intro i j hp
      apply hinj
      have := congrArg pairToPoint hp
      simpa [p] using this
    · intro i j k hij hik hjk horient
      exact hx i j k hij hik hjk horient
    · rw [leaps_crossings_eq p]
      have hcomp : pairToPoint ∘ p = x := by
        funext i
        simp [p]
      rw [hcomp]
      exact hcross

/-- M3's abstract interface: any new inequality on the cumulative edge
vector, valid for all point sets and violated by `b`, excludes a 7233 drawing. -/
theorem m3_lowerBound_7234 {Q : (Fin 13 → ℕ) → Prop}
    (hL : ∀ p : Fin 28 → ℝ × ℝ,
      LeapsInBounds.RectilinearCrossing.GeneralPosition p →
      ∀ i : Fin 13,
        k28LowerBounds i ≤
          ComputationalGeometry.ekLe (pairToPoint ∘ p) i.val)
    (hQ : ∀ x : Fin 28 → Point2D, NoThreeCollinear x →
      Q (fun i : Fin 13 => ComputationalGeometry.ekLe x i.val))
    (hnotB : ¬ Q k28LowerBounds) :
    LeapsInBounds.RectilinearCrossing.LowerBound 28 7234 := by
  apply lowerBound_7234_of_no_realized_vectorB hL
  intro x hx hB
  apply hnotB
  have hvec : (fun i : Fin 13 => ComputationalGeometry.ekLe x i.val) =
      k28LowerBounds := by
    funext i
    rw [← AbstractOrderType.ekLe_ofPointSet hx]
    exact hB i
  simpa [hvec] using hQ x hx

end LeanGeometricGraphTheory
