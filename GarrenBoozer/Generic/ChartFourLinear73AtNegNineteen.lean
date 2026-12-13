import GarrenBoozer.Generic.ChartFourLinear73Columns

namespace GarrenBoozer.Generic.ChartFourLinear73

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem columns_at_neg_nineteen :
    columnsAt (Units.mk0 (-19) (by decide)) ![72,14,18] ![25,15,61] := by
  intro j
  fin_cases j <;> constructor <;>
    first
    | rw [circularModeCurvatureColumn, circularLinearFrequencyRows_eval₂_coefficients]
    | rw [circularModeTorsionColumn, circularLinearFrequencyRows_eval₂_coefficients]
  all_goals decide +kernel

end GarrenBoozer.Generic.ChartFourLinear73
