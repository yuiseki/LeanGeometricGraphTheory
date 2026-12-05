import LeanGeometricGraphTheory.K28Arithmetic
import LeanComputationalGeometry.Extremal.KEdgeHull

namespace LeanGeometricGraphTheory

open ComputationalGeometry

/-- The `k = 0` instance of C1 for 28-point configurations.  It reuses the
existing identification of 0-edges with convex-hull edges. -/
theorem k28_c1_zero (x : Fin 28 → Point2D) (hx : NoThreeCollinear x) :
    3 * Nat.choose (0 + 2) 2 ≤ ComputationalGeometry.ekLe x 0 := by
  have h := ComputationalGeometry.three_le_ek_zero (x := x) (by omega) hx
  simpa [ComputationalGeometry.ekLe, Nat.choose] using h

end LeanGeometricGraphTheory
