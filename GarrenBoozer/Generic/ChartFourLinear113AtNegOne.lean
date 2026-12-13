import GarrenBoozer.Generic.ChartFourLinear113Columns

namespace GarrenBoozer.Generic.ChartFourLinear113

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem columns_at_neg_one : anchorColumnsAt (Units.mk0 (-1) (by decide)) ![0,89,46] 40 := by
  refine ⟨?_,?_⟩
  · intro j
    fin_cases j <;>
      rw [circularModeCurvatureColumn, circularLinearFrequencyRows_eval₂_coefficients] <;>
      decide +kernel
  · rw [circularModeTorsionColumn, circularLinearFrequencyRows_eval₂_coefficients]
    decide +kernel

end GarrenBoozer.Generic.ChartFourLinear113
