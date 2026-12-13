import GarrenBoozer.Generic.ChartSixExactTargetBatch6

namespace GarrenBoozer.Generic.ChartSixExactInput

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness 

noncomputable section

set_option maxRecDepth 8192 in
theorem target_jacobian_10 : P.jacobian.coeff 1 0 = E ⟨![-8/5, 0, 0, 0]⟩ := by
  have h : P₀.jacobian.coeff 1 0 = ⟨![-8/5, 0, 0, 0]⟩ := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  exact congrArg E h

set_option maxRecDepth 8192 in
theorem target_jacobian_11 : P.jacobian.coeff 1 1 = 0 := by
  have h : P₀.jacobian.coeff 1 1 = 0 := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  rw [← map_zero E]; exact congrArg E h

set_option maxRecDepth 8192 in
theorem target_jacobian_20 : P.jacobian.coeff 2 0 = E ⟨![-437663/849975, -1024/1619, 0, 0]⟩ := by
  have h : P₀.jacobian.coeff 2 0 = ⟨![-437663/849975, -1024/1619, 0, 0]⟩ := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  exact congrArg E h

end

end GarrenBoozer.Generic.ChartSixExactInput
