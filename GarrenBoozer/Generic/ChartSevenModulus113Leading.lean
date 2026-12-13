import GarrenBoozer.Generic.ChartSevenModulus113Input

namespace GarrenBoozer.Generic.ChartSevenModulus113

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem leading_nu_checked : ν = ⟨⟨![1, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 85, 105, 0, 71, 0, 0]⟩, ⟨![23, 43, 106, 46, 27, 25, 62]⟩⟩ := by
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem leading_a_checked : a = ⟨⟨![46, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 68, 84, 0, 102, 0, 0]⟩, ⟨![41, 57, 17, 82, 112, 20, 27]⟩⟩ := by
  rw [a, leading_nu_checked] <;> ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem leading_c_checked : c = ⟨⟨![86, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 35, 10, 0, 109, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0, 0]⟩⟩ := by
  rw [c] <;> ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem leading_b_checked : b = ⟨⟨![0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 12, 19, 33, 0, 0, 0]⟩, ⟨![24, 112, 8, 37, 75, 40, 50]⟩⟩ := by
  rw [b, leading_c_checked] <;> ext i <;> fin_cases i <;> decide +kernel

theorem tangentPitch00 : P.pitch.coeff 0 0 = E 81 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).pitch.coeff 0 0 = 81)

theorem tangentCovU10 : P.covU.coeff 1 0 = E 0 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covU.coeff 1 0 = 0)

theorem tangentCovU01 : P.covU.coeff 0 1 = E 94 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covU.coeff 0 1 = 94)

theorem tangentCovV10 : P.covV.coeff 1 0 = E 19 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covV.coeff 1 0 = 19)

theorem tangentCovV01 : P.covV.coeff 0 1 = E 0 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covV.coeff 0 1 = 0)

end

end GarrenBoozer.Generic.ChartSevenModulus113

#print axioms GarrenBoozer.Generic.ChartSevenModulus113.leading_nu_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.leading_a_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.leading_c_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.leading_b_checked
