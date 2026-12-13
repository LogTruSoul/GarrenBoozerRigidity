import GarrenBoozer.Generic.ChartSixExactCurvatureCurlTwoFormulas

namespace GarrenBoozer.Generic.ChartSixExactCurvature

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem F₃20_checked : F₃.coeff 2 0 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![3458702252388228704362295632738646401/43468759857014129271224586240000000, -32680911958400087349806030114299/1478529246837215281334169600000, -40092131802257689650413775/2145711378629972290371584, -128507291937158203125/37418236932023791336]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  rw [F₃_formulas.1]
  simp only [C₃₀, C₂₁, C₁₂, A₂₁, A₁₂, A₀₃, α₂₁, α₁₂, α₀₃, γ₃₀, γ₂₁, γ₁₂, γ₀₃,
    α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂, w, shear_73,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked, y₃21_checked, y₃12_checked, y₃03_checked,
    covU21_73, covU12_73, covU03_73, covV30_73, covV21_73, covV12_73]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;>
    simp (config := {failIfUnchanged := false}) only [exactFstE, exactSndE, exactFstD, exactSndD,
      TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      op_smul_eq_smul, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero,
      sub_self, sub_zero, exactScalars_mul] <;>
    apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    simp (config := {failIfUnchanged := false}) only [exactMode_mul_zero, exactMode_mul_one, exactMode_add, exactMode_sub, exactMode_neg,
      exactMode_scalar_zero, exactMode_scalar_one, exactMode_root_zero, exactMode_root_one,
      FrequencyQuotientCoordinates.coeff, Matrix.cons_val_zero, Matrix.cons_val_one, exactBaseScalar_mul,
      exactBaseMul_scalar, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero, sub_self, sub_zero] <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

end

end GarrenBoozer.Generic.ChartSixExactCurvature
