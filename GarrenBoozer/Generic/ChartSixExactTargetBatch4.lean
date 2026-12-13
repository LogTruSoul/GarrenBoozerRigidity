import GarrenBoozer.Generic.ChartSixExactTargetBatch3

namespace GarrenBoozer.Generic.ChartSixExactInput

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness 

noncomputable section

set_option maxRecDepth 8192 in
theorem target_covV_02 : P.covV.coeff 0 2 = E ⟨![56/45, 0, 0, 0]⟩ := by
  have h : P₀.covV.coeff 0 2 = ⟨![56/45, 0, 0, 0]⟩ := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  exact congrArg E h

set_option maxRecDepth 8192 in
theorem target_covV_10 : P.covV.coeff 1 0 = E ⟨![881/2800, 0, 0, 0]⟩ := by
  have h : P₀.covV.coeff 1 0 = ⟨![881/2800, 0, 0, 0]⟩ := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  exact congrArg E h

set_option maxRecDepth 8192 in
theorem target_covV_11 : P.covV.coeff 1 1 = 0 := by
  have h : P₀.covV.coeff 1 1 = 0 := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  rw [← map_zero E]; exact congrArg E h

end

end GarrenBoozer.Generic.ChartSixExactInput
