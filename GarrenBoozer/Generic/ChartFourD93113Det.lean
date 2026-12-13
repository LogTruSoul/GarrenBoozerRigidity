import GarrenBoozer.Generic.ChartFourD93113Forcing

namespace GarrenBoozer.Generic.ChartFourD93113

open Matrix

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem firstCurvature : circularLinearCoefficientRows x y S d 1 1 0 0 = 21 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem firstTorsion : circularLinearCoefficientRows x y S d 1 0 1 0 = 40 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem doubledCurvature (j : Fin 3) :
    circularLinearCoefficientRows x y S d 2 1 0 j = ![102, 82, 70] j := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem doubledTorsion (j : Fin 3) :
    circularLinearCoefficientRows x y S d 2 0 1 j = ![40, 44, 28] j := by
  fin_cases j <;> decide +kernel

theorem chartFour_actualObstruction113 :
    LaurentPolynomial.eval₂ S d (circularCanonicalObstructionRaw x y) = 39 := by
  have hk : d.val^2*40 = k := by decide +kernel
  have ht : -(d.val^2*21) = t := by decide +kernel
  simp only [circularCanonicalObstructionRaw_eval₂_coefficients,firstCurvature,firstTorsion,
    hk,ht,doubledCurvature,doubledTorsion,chartFour_actualForcing113]
  decide +kernel

end GarrenBoozer.Generic.ChartFourD93113

#print axioms GarrenBoozer.Generic.ChartFourD93113.chartFour_actualObstruction113
