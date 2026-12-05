import LeapsInBounds.Statements.RectilinearCrossing
import LeapsInBounds.Statements.RectilinearCrossingCopy

namespace LeanGeometricGraphTheory.LeapsCompatibility

open LeapsInBounds

theorem generalPosition_iff {n : ℕ} (p : Fin n → ℝ × ℝ) :
    RectilinearCrossing.GeneralPosition p ↔
      RectilinearCrossingCopy.GeneralPosition p := Iff.rfl

theorem crossingPairs_eq {n : ℕ} (p : Fin n → ℝ × ℝ) :
    RectilinearCrossing.crossingPairs p = RectilinearCrossingCopy.crossingPairs p := rfl

theorem crossings_eq {n : ℕ} (p : Fin n → ℝ × ℝ) :
    RectilinearCrossing.crossings p = RectilinearCrossingCopy.crossings p := rfl

theorem lowerBound_iff (n c : ℕ) :
    RectilinearCrossing.LowerBound n c ↔ RectilinearCrossingCopy.LowerBound n c := Iff.rfl

theorem upperBound_iff (n c : ℕ) :
    RectilinearCrossing.UpperBound n c ↔ RectilinearCrossingCopy.UpperBound n c := Iff.rfl

#print axioms generalPosition_iff
#print axioms crossingPairs_eq
#print axioms crossings_eq
#print axioms lowerBound_iff
#print axioms upperBound_iff

end LeanGeometricGraphTheory.LeapsCompatibility
