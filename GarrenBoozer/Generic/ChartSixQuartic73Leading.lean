import GarrenBoozer.Generic.ChartSixQuartic73Input

namespace GarrenBoozer.Generic.ChartSixQuartic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem leading_nu_checked : ν = ⟨⟨![1, 0, 0, 0]⟩, ⟨![27, 0, 31, 0]⟩, ⟨![55, 0, 19, 0]⟩⟩ := by
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem leading_a_checked : a = ⟨⟨![30, 0, 0, 0]⟩, ⟨![7, 0, 54, 0]⟩, ⟨![44, 0, 59, 0]⟩⟩ := by
  rw [a, leading_nu_checked] <;> ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem leading_c_checked : c = ⟨⟨![56, 0, 0, 0]⟩, ⟨![21, 0, 16, 0]⟩, ⟨![0, 0, 0, 0]⟩⟩ := by
  rw [c] <;> ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem leading_b_checked : b = ⟨⟨![0, 0, 0, 0]⟩, ⟨![0, 7, 0, 53]⟩, ⟨![0, 53, 0, 13]⟩⟩ := by
  rw [b, leading_c_checked] <;> ext i <;> fin_cases i <;> decide +kernel

theorem tangentPitch00 : P.pitch.coeff 0 0 = E 42 := by
  rw [← mapBaseTargets73]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).pitch.coeff 0 0 = 42)

theorem tangentCovU10 : P.covU.coeff 1 0 = E 0 := by
  rw [← mapBaseTargets73]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covU.coeff 1 0 = 0)

theorem tangentCovU01 : P.covU.coeff 0 1 = E 70 := by
  rw [← mapBaseTargets73]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covU.coeff 0 1 = 70)

theorem tangentCovV10 : P.covV.coeff 1 0 = E 3 := by
  rw [← mapBaseTargets73]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covV.coeff 1 0 = 3)

theorem tangentCovV01 : P.covV.coeff 0 1 = E 0 := by
  rw [← mapBaseTargets73]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covV.coeff 0 1 = 0)

end

end GarrenBoozer.Generic.ChartSixQuartic73
