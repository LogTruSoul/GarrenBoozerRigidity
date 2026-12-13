import GarrenBoozer.Generic.ChartSixExactTargetBatch11

namespace GarrenBoozer.Generic.ChartSixExactInput

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness 

noncomputable section

set_option maxRecDepth 8192 in
theorem target_pitch_20 : P.pitch.coeff 2 0 = E ⟨![-781313334603113662000098738274987/815039247319014923835460992000000, -5573540100864418155376165343/3080269264244198502779520000, -129270930653344720090125/67053480582186634074112, -678544514648437500/4677279616502973917]⟩ := by
  have h : P₀.pitch.coeff 2 0 = ⟨![-781313334603113662000098738274987/815039247319014923835460992000000, -5573540100864418155376165343/3080269264244198502779520000, -129270930653344720090125/67053480582186634074112, -678544514648437500/4677279616502973917]⟩ := by
    simp [P₀, targetsWithPitch, cache_eq, base_pow2, base_pow3, base_cadd, base_csub, base_coeff_nat,
      base_cmul00, base_cmul01, base_cmul02, base_cmul10, base_cmul11, base_cmul20,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, u, v, DiskCoefficientEvaluation.scalar, term] <;>
      ext k <;> fin_cases k <;> decide +kernel
  exact congrArg E h

end

end GarrenBoozer.Generic.ChartSixExactInput
