import LeanGeometricGraphTheory.LeapsBridge
import LeanComputationalGeometry.Extremal.Crossing

set_option maxRecDepth 10000
set_option maxHeartbeats 0

open ComputationalGeometry
open LeapsInBounds.RectilinearCrossing
open LeanGeometricGraphTheory

/-- Aichholzer's `best028.asc` integer witness, registered in the pinned
Leaps in Bounds snapshot `962d70e853bd153cf2ac43e1d198bb0f1b79c2c0`. -/
def best028 : Fin 28 → IPoint := ![
  ⟨724, 2830⟩, ⟨729, 2793⟩, ⟨738, 2827⟩, ⟨728, 2847⟩,
  ⟨707, 2713⟩, ⟨750, 2804⟩, ⟨727, 2848⟩, ⟨712, 2728⟩,
  ⟨747, 2801⟩, ⟨720, 2857⟩, ⟨718, 2788⟩, ⟨765, 2815⟩,
  ⟨720, 2864⟩, ⟨63, 243⟩, ⟨832, 2819⟩, ⟨717, 2893⟩,
  ⟨607, 2356⟩, ⟨778, 2809⟩, ⟨707, 2937⟩, ⟨334, 1282⟩,
  ⟨922, 2826⟩, ⟨702, 2967⟩, ⟨31, 119⟩, ⟨855, 2819⟩,
  ⟨693, 3015⟩, ⟨0, 0⟩, ⟨2707, 2969⟩, ⟨697, 2993⟩]

theorem best028_generalPosition : gpI best028 = true := by
  decide

theorem best028_injective : Function.Injective best028 := by
  decide

def best028Pair : Fin 28 → ℝ × ℝ := fun i =>
  ((best028 i).x, (best028 i).y)

theorem IPoint.ext_of_coordinates {p q : IPoint} (hx : p.x = q.x)
    (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  simp_all

theorem best028Pair_injective : Function.Injective best028Pair := by
  intro i j hij
  apply best028_injective
  apply IPoint.ext_of_coordinates
  · have h := congrArg Prod.fst hij
    change ((best028 i).x : ℝ) = ((best028 j).x : ℝ) at h
    exact_mod_cast h
  · have h := congrArg Prod.snd hij
    change ((best028 i).y : ℝ) = ((best028 j).y : ℝ) at h
    exact_mod_cast h

theorem best028Pair_generalPosition : GeneralPosition best028Pair := by
  apply (leaps_generalPosition_iff best028Pair).2
  constructor
  · exact best028Pair_injective
  · change NoThreeCollinear (fun i => (best028 i).toPoint2D)
    exact noThreeCollinear_of_gpI best028_generalPosition
