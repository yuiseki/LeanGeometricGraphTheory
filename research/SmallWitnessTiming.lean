import LeanComputationalGeometry.Extremal.Crossing

set_option maxRecDepth 10000

open ComputationalGeometry

/-- Twelve integer points on a parabola, used only to measure exact checking. -/
def parabola12 : Fin 12 → IPoint := fun i =>
  ⟨(i.val : Int), (i.val : Int) ^ 2⟩

theorem parabola12_generalPosition : gpI parabola12 = true := by
  decide

theorem parabola12_crossings : countI parabola12 = 495 := by
  decide
