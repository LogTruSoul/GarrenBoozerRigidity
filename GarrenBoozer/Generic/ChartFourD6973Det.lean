import GarrenBoozer.Generic.ChartFourD6973Forcing

namespace GarrenBoozer.Generic.ChartFourD6973

open Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem firstCurvature : circularLinearCoefficientRows x y S d 1 1 0 0 = 46 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem firstTorsion : circularLinearCoefficientRows x y S d 1 0 1 0 = 25 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem doubledCurvature (j : Fin 3) :
    circularLinearCoefficientRows x y S d 2 1 0 j = ![42, 45, 64] j := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem doubledTorsion (j : Fin 3) :
    circularLinearCoefficientRows x y S d 2 0 1 j = ![25, 2, 33] j := by
  fin_cases j <;> decide +kernel

theorem chartFour_actualObstruction73 :
    LaurentPolynomial.eval₂ S d (circularCanonicalObstructionRaw x y) = 70 := by
  have hk : d.val^2*25 = k := by decide +kernel
  have ht : -(d.val^2*46) = t := by decide +kernel
  simp only [circularCanonicalObstructionRaw_eval₂_coefficients,firstCurvature,firstTorsion,
    hk,ht,doubledCurvature,doubledTorsion,chartFour_actualForcing73]
  decide +kernel

end GarrenBoozer.Generic.ChartFourD6973
