import GarrenBoozer.Generic.ChartFourLinear113Columns

namespace GarrenBoozer.Generic.ChartFourLinear113

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem columns_at_neg_thirty : columnsAt (Units.mk0 (-30) (by decide)) ![83,19,16] ![40,50,54] := by
  intro j
  fin_cases j <;> constructor <;>
    first
    | rw [circularModeCurvatureColumn, circularLinearFrequencyRows_eval₂_coefficients]
    | rw [circularModeTorsionColumn, circularLinearFrequencyRows_eval₂_coefficients]
  all_goals decide +kernel

end GarrenBoozer.Generic.ChartFourLinear113
