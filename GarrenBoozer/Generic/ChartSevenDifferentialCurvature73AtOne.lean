import GarrenBoozer.Generic.ChartSevenModeEvaluation

/-! One exact evaluation of the actual differential curvature row in characteristic 73. -/

namespace GarrenBoozer.Generic

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The differential curvature entry at unit frequency for the seven-dimensional witness. -/
theorem chartSeven_actualDifferentialCurvature_at_one73 : LaurentPolynomial.eval₂ (RingHom.id (ZMod 73)) 1
    (circularLinearFrequencyRows (chartSevenParameters _) (chartSevenCompletionCandidate _) 1 1 0 1) = 6 := by
  rw [circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

end GarrenBoozer.Generic
