import LeanGeometricGraphTheory.Foundations
import LeapsInBounds.Statements.RectilinearCrossing
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open ComputationalGeometry

namespace LeanGeometricGraphTheory

/-- Interpret a coordinate pair as Mathlib's Euclidean plane. -/
noncomputable def pairToPoint (p : ℝ × ℝ) : Point2D := Point2D.mk p.1 p.2

def pointToPair (p : Point2D) : ℝ × ℝ := (p.x, p.y)

@[simp] theorem pairToPoint_pointToPair (p : Point2D) : pairToPoint (pointToPair p) = p := by
  exact Point2D.mk_x_y p

@[simp] theorem pointToPair_pairToPoint (p : ℝ × ℝ) : pointToPair (pairToPoint p) = p := by
  cases p
  rfl

theorem pairToPoint_smul_vadd (r : ℝ) (v p : ℝ × ℝ) :
    pairToPoint (r • v +ᵥ p) = r • pairToPoint v +ᵥ pairToPoint p := by
  apply Point2D.ext
  · change (r • v +ᵥ p).1 = r * v.1 + p.1
    simp [vadd_eq_add]
  · change (r • v +ᵥ p).2 = r * v.2 + p.2
    simp [vadd_eq_add]

@[simp] theorem pairToPoint_add (p q : ℝ × ℝ) :
    pairToPoint (p + q) = pairToPoint p + pairToPoint q := by
  apply Point2D.ext <;> simp [pairToPoint]

@[simp] theorem pairToPoint_smul (r : ℝ) (p : ℝ × ℝ) :
    pairToPoint (r • p) = r • pairToPoint p := by
  apply Point2D.ext <;> simp [pairToPoint]

noncomputable def pairToPointLinear : (ℝ × ℝ) →ₗ[ℝ] Point2D where
  toFun := pairToPoint
  map_add' := pairToPoint_add
  map_smul' := pairToPoint_smul

noncomputable def pairToPointAffine : (ℝ × ℝ) →ᵃ[ℝ] Point2D :=
  AffineMap.mk pairToPoint pairToPointLinear (by
    intro p v
    change pairToPoint (v + p) = pairToPoint v + pairToPoint p
    exact pairToPoint_add v p)

@[simp] theorem pairToPointAffine_apply (p : ℝ × ℝ) :
    pairToPointAffine p = pairToPoint p := by
  rfl

theorem image_segment_pairToPoint (a b : ℝ × ℝ) :
    pairToPoint '' segment ℝ a b = segment ℝ (pairToPoint a) (pairToPoint b) := by
  simpa only [pairToPointAffine_apply] using image_segment ℝ pairToPointAffine a b

theorem segment_intersects_pairToPoint_iff (a b c d : ℝ × ℝ) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty ↔
      (segment ℝ (pairToPoint a) (pairToPoint b) ∩
        segment ℝ (pairToPoint c) (pairToPoint d)).Nonempty := by
  constructor
  · rintro ⟨q, hq1, hq2⟩
    refine ⟨pairToPoint q, ?_, ?_⟩
    · rw [← image_segment_pairToPoint]
      exact ⟨q, hq1, rfl⟩
    · rw [← image_segment_pairToPoint]
      exact ⟨q, hq2, rfl⟩
  · rintro ⟨q, hq1, hq2⟩
    have hq1' : q ∈ pairToPoint '' segment ℝ a b := by
      rw [image_segment_pairToPoint]
      exact hq1
    have hq2' : q ∈ pairToPoint '' segment ℝ c d := by
      rw [image_segment_pairToPoint]
      exact hq2
    change ∃ q₁, q₁ ∈ segment ℝ a b ∧ pairToPoint q₁ = q at hq1'
    change ∃ q₂, q₂ ∈ segment ℝ c d ∧ pairToPoint q₂ = q at hq2'
    obtain ⟨q₁, h₁, hq₁⟩ := hq1'
    obtain ⟨q₂, h₂, hq₂⟩ := hq2' 
    have hq₁₂ : q₁ = q₂ := by
      calc
        q₁ = pointToPair (pairToPoint q₁) := by simp
        _ = pointToPair q := congrArg pointToPair hq₁
        _ = pointToPair (pairToPoint q₂) := (congrArg pointToPair hq₂).symm
        _ = q₂ := by simp
    exact ⟨q₁, h₁, hq₁₂ ▸ h₂⟩

theorem collinear_image_pairToPoint (s : Set (ℝ × ℝ)) :
    Collinear ℝ s ↔ Collinear ℝ (pairToPoint '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd,
    collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p, v, hp⟩
    refine ⟨pairToPoint p, pairToPoint v, ?_⟩
    intro q hq
    rcases hq with ⟨q, hqs, rfl⟩
    obtain ⟨r, hr⟩ := hp q hqs
    refine ⟨r, ?_⟩
    calc
      pairToPoint q = pairToPoint (r • v +ᵥ p) := congrArg pairToPoint hr
      _ = r • pairToPoint v +ᵥ pairToPoint p := pairToPoint_smul_vadd r v p
  · rintro ⟨p, v, hp⟩
    refine ⟨pointToPair p, pointToPair v, ?_⟩
    intro q hq
    obtain ⟨r, hr⟩ := hp (pairToPoint q) ⟨q, hq, rfl⟩
    refine ⟨r, ?_⟩
    calc
      q = pointToPair (pairToPoint q) := by simp
      _ = pointToPair (r • v +ᵥ p) := congrArg pointToPair hr
      _ = r • pointToPair v +ᵥ pointToPair p := by
        apply Prod.ext <;> simp [pointToPair, Point2D.x, Point2D.y, vadd_eq_add]


theorem orient_pairToPoint (a b c : ℝ × ℝ) :
    orient (pairToPoint a) (pairToPoint b) (pairToPoint c) =
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := by
  rw [orient_def]
  simp only [pairToPoint, Point2D.x_mk, Point2D.y_mk]

/-- Leaps' no-three-collinear condition agrees with the existing planar predicate. -/
theorem leaps_generalPosition_iff {n : ℕ} (p : Fin n → ℝ × ℝ) :
    LeapsInBounds.RectilinearCrossing.GeneralPosition p ↔
      Function.Injective p ∧ NoThreeCollinear (pairToPoint ∘ p) := by
  constructor
  · rintro ⟨hinj, hcol⟩
    refine ⟨hinj, ?_⟩
    intro i j k hij hik hjk horient
    apply hcol i j k hij hik hjk
    have hpc : Collinear ℝ
        ({pairToPoint (p i), pairToPoint (p j), pairToPoint (p k)} : Set Point2D) := by
      rw [← orient_eq_zero_iff_collinear]
      simpa only [Function.comp_apply] using horient
    have hset : pairToPoint '' ({p i, p j, p k} : Set (ℝ × ℝ)) =
        ({pairToPoint (p i), pairToPoint (p j), pairToPoint (p k)} : Set Point2D) := by
      ext q
      simp
    have himage : Collinear ℝ (pairToPoint '' ({p i, p j, p k} : Set (ℝ × ℝ))) := by
      simpa only [hset] using hpc
    exact (collinear_image_pairToPoint ({p i, p j, p k} : Set (ℝ × ℝ))).2 himage
  · rintro ⟨hinj, hno3⟩
    refine ⟨hinj, ?_⟩
    intro i j k hij hik hjk hcol
    have hset : pairToPoint '' ({p i, p j, p k} : Set (ℝ × ℝ)) =
        ({pairToPoint (p i), pairToPoint (p j), pairToPoint (p k)} : Set Point2D) := by
      ext q
      simp
    have himage : Collinear ℝ (pairToPoint '' ({p i, p j, p k} : Set (ℝ × ℝ))) :=
      (collinear_image_pairToPoint ({p i, p j, p k} : Set (ℝ × ℝ))).1 hcol
    have hpc : Collinear ℝ
        ({pairToPoint (p i), pairToPoint (p j), pairToPoint (p k)} : Set Point2D) := by
      simpa only [hset] using himage
    have horient := (orient_eq_zero_iff_collinear _ _ _).2 hpc
    exact (hno3 i j k hij hik hjk) (by simpa only [Function.comp_apply] using horient)

/-- The external segment-intersection relation agrees with the planar segment predicate. -/
theorem leaps_mem_crossingPairs_iff {n : ℕ} (p : Fin n → ℝ × ℝ)
    (q : Fin n × Fin n × Fin n × Fin n) :
    q ∈ LeapsInBounds.RectilinearCrossing.crossingPairs p ↔
      q ∈ ComputationalGeometry.crossingPairs (pairToPoint ∘ p) := by
  rw [LeapsInBounds.RectilinearCrossing.crossingPairs,
    ComputationalGeometry.mem_crossingPairs]
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, hseg⟩
    refine ⟨h₁, h₂, h₃, h₄, h₅, ?_⟩
    exact (segment_intersects_pairToPoint_iff _ _ _ _).1 hseg
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, hseg⟩
    refine ⟨h₁, h₂, h₃, h₄, h₅, ?_⟩
    exact (segment_intersects_pairToPoint_iff _ _ _ _).2 hseg

/-- The copied Leaps crossing count agrees with the existing point-set count. -/
theorem leaps_crossings_eq {n : ℕ} (p : Fin n → ℝ × ℝ) :
    LeapsInBounds.RectilinearCrossing.crossings p =
      ComputationalGeometry.crossings (pairToPoint ∘ p) := by
  classical
  unfold LeapsInBounds.RectilinearCrossing.crossings ComputationalGeometry.crossings
  have hsets : LeapsInBounds.RectilinearCrossing.crossingPairs p =
      (ComputationalGeometry.crossingPairs (pairToPoint ∘ p) : Set _) := by
    ext q
    exact leaps_mem_crossingPairs_iff p q
  rw [hsets, Set.ncard_coe_finset]

end LeanGeometricGraphTheory
