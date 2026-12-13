import GarrenBoozer.Generic.ChartSixExactTargetBatch9

namespace GarrenBoozer.Generic.ChartSixExactInput

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness 

noncomputable section

set_option maxRecDepth 8192 in
theorem target_metric_30 : P.metric.coeff 3 0 = E ⟨![8997001647263502067002763218671/116434178188430703405065856000000, -504864143478215836375452781/440038466320599786111360000, 12040917554973447211625/9579068654598090582016, -269314479492187500/4677279616502973917]⟩ := by
  have h : P₀.metric.coeff 3 0 = ⟨![8997001647263502067002763218671/116434178188430703405065856000000, -504864143478215836375452781/440038466320599786111360000, 12040917554973447211625/9579068654598090582016, -269314479492187500/4677279616502973917]⟩ := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  exact congrArg E h

set_option maxRecDepth 8192 in
theorem target_pitch_00 : P.pitch.coeff 0 0 = E ⟨![2/7, 0, 0, 0]⟩ := by
  have h : P₀.pitch.coeff 0 0 = ⟨![2/7, 0, 0, 0]⟩ := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  exact congrArg E h

set_option maxRecDepth 8192 in
theorem target_pitch_01 : P.pitch.coeff 0 1 = 0 := by
  have h : P₀.pitch.coeff 0 1 = 0 := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  rw [← map_zero E]; exact congrArg E h

end

end GarrenBoozer.Generic.ChartSixExactInput
