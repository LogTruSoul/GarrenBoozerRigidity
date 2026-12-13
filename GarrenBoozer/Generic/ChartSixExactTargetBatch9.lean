import GarrenBoozer.Generic.ChartSixExactTargetBatch8

namespace GarrenBoozer.Generic.ChartSixExactInput

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness 

noncomputable section

set_option maxRecDepth 8192 in
theorem target_metric_12 : P.metric.coeff 1 2 = E ⟨![215796644028285383304930763285511/11881038590656194225006720000000, 12526098982038804145653939657/733397443867666310185600000, 189713977326261807711245/9579068654598090582016, 18952481202539062500/4677279616502973917]⟩ := by
  have h : P₀.metric.coeff 1 2 = ⟨![215796644028285383304930763285511/11881038590656194225006720000000, 12526098982038804145653939657/733397443867666310185600000, 189713977326261807711245/9579068654598090582016, 18952481202539062500/4677279616502973917]⟩ := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  exact congrArg E h

set_option maxRecDepth 8192 in
theorem target_metric_20 : P.metric.coeff 2 0 = E ⟨![-1029664/2549925, -1024/1619, 0, 0]⟩ := by
  have h : P₀.metric.coeff 2 0 = ⟨![-1029664/2549925, -1024/1619, 0, 0]⟩ := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  exact congrArg E h

set_option maxRecDepth 8192 in
theorem target_metric_21 : P.metric.coeff 2 1 = 0 := by
  have h : P₀.metric.coeff 2 1 = 0 := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  rw [← map_zero E]; exact congrArg E h

end

end GarrenBoozer.Generic.ChartSixExactInput
