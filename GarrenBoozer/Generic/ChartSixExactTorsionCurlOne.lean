import GarrenBoozer.Generic.ChartSixExactTorsionBinormalTwo

namespace GarrenBoozer.Generic.ChartSixExactTorsion

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

theorem z₂_off (i j : ℕ) (h : i+j ≠ 2) : z₂.coeff i j = 0 := by
  simp only [z₂, cache_eq, coeff_mul_scalar, cneg, cadd, u, v, coeff_term_mul, one_mul, homogeneous]
  split_ifs
  all_goals first | omega | simp only [zero_add, neg_zero, zero_mul]

theorem x₂_off (i j : ℕ) (h : i+j ≠ 2) : x₂.coeff i j = 0 := by
  simp [x₂, coeff_mul_scalar, homogeneous, h]

theorem y₂_off (i j : ℕ) (h : i+j ≠ 2) : y₂.coeff i j = 0 := by
  cases j with
  | zero => simp [y₂, DiskCoefficientEvaluation.primitiveV]
  | succ j => simp [y₂, DiskCoefficientEvaluation.primitiveV, invSucc, map_one, coeff_mul_scalar, cneg, homogeneous,
      show i+j ≠ 1 by omega]

noncomputable def F₂ : Coefficients A := cache 1 (q₂.curlRow 2 1 κ τ P.pitch P.covU P.covV)



set_option maxRecDepth 8192 in
theorem pitch00_73 : P.pitch.coeff 0 0 = E ⟨![2/7, 0, 0, 0]⟩ :=
  target_pitch_00

set_option maxRecDepth 8192 in
theorem pitch10_73 : P.pitch.coeff 1 0 = 0 :=
  target_pitch_10

set_option maxRecDepth 8192 in
theorem pitch01_73 : P.pitch.coeff 0 1 = 0 :=
  target_pitch_01

set_option maxRecDepth 8192 in
theorem covU11_73 : P.covU.coeff 1 1 = E ⟨![27529/15750, 0, 0, 0]⟩ :=
  target_covU_11

set_option maxRecDepth 8192 in
theorem covU02_73 : P.covU.coeff 0 2 = 0 :=
  target_covU_02

set_option maxRecDepth 8192 in
theorem covV20_73 : P.covV.coeff 2 0 = E ⟨![-881/1750, 0, 0, 0]⟩ :=
  target_covV_20

set_option maxRecDepth 8192 in
theorem covV11_73 : P.covV.coeff 1 1 = 0 :=
  target_covV_11

private theorem F₂01_formula :
    let w := P.pitch.coeff 0 0
    let α₁₀ := D a-τ*b
    let α₀₁ := -τ*c-w*a
    let γ₁₀ := D b+τ*a+w*c
    let γ₀₁ := D c-w*b
    let γ₁₁ := D (y₂.coeff 1 1)+τ*x₂.coeff 1 1+2*w*y₂.coeff 0 2
    let C₁₁ := c*γ₁₁+x₂.coeff 1 1*α₀₁+2*x₂.coeff 0 2*α₁₀+
      y₂.coeff 1 1*γ₀₁+2*y₂.coeff 0 2*γ₁₀-2*z₂.coeff 0 2*κ*a-P.covV.coeff 1 1
    let α₀₂ := D (x₂.coeff 0 2)-τ*y₂.coeff 0 2+κ*z₂.coeff 0 2-w*x₂.coeff 1 1
    let γ₀₂ := D (y₂.coeff 0 2)+τ*x₂.coeff 0 2-w*y₂.coeff 1 1
    let A₀₂ := a*α₀₂+b*γ₀₂+x₂.coeff 1 1*α₀₁+y₂.coeff 1 1*γ₀₁-P.covU.coeff 0 2
    F₂.coeff 0 1 = C₁₁-2*A₀₂ := by
  simp [F₂, q₂, q₁, Shape.curlRow, Shape.rawCovariant, vectorDot, Shape.fieldLine,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients,
    cadd, csub, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    z₂_off, x₂_off, y₂_off, y₂20_checked, pitch10_73, pitch01_73] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem F₂01_checked : F₂.coeff 0 1 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![-39696221/28559160, -17470/11333, 0, 0]⟩]⟩⟩ := by
  rw [F₂01_formula]
  simp only [z₂02_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, pitch00_73,
    covV11_73, covU02_73]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;>
    simp (config := {failIfUnchanged := false}) only [κ, τ, k, t, map_zero, map_one, exactFstE, exactSndE, exactFstD, exactSndD,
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

noncomputable def h₂ : A := F₂.coeff 0 1*(a*invTwoW)

set_option maxRecDepth 8192 in
theorem h₂_checked : h₂ = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![-39696221/20399400, -3494/1619, 0, 0]⟩]⟩⟩ := by
  rw [h₂, F₂01_checked]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;>
    simp (config := {failIfUnchanged := false}) only [κ, τ, k, t, map_zero, map_one, exactFstE, exactSndE, exactFstD, exactSndD,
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

noncomputable def b₀ : A := 2*b*E wBase-D c

private theorem F₂10_formula :
    let w := P.pitch.coeff 0 0
    let α₁₀ := D a-τ*b
    let α₀₁ := -τ*c-w*a
    let γ₁₀ := D b+τ*a+w*c
    let γ₂₀ := τ*x₂.coeff 2 0+w*y₂.coeff 1 1
    let α₁₁ := D (x₂.coeff 1 1)-τ*y₂.coeff 1 1+κ*z₂.coeff 1 1+2*w*(x₂.coeff 0 2-x₂.coeff 2 0)
    let γ₁₁ := D (y₂.coeff 1 1)+τ*x₂.coeff 1 1+2*w*y₂.coeff 0 2
    let C₂₀ := c*γ₂₀+x₂.coeff 1 1*α₁₀+y₂.coeff 1 1*γ₁₀-z₂.coeff 1 1*κ*a-P.covV.coeff 2 0
    let A₁₁ := a*α₁₁+b*γ₁₁+2*x₂.coeff 2 0*α₀₁+x₂.coeff 1 1*α₁₀+
      y₂.coeff 1 1*γ₁₀-z₂.coeff 1 1*κ*a-P.covU.coeff 1 1
    F₂.coeff 1 0 = 2*C₂₀-A₁₁ := by
  simp [F₂, q₂, q₁, Shape.curlRow, Shape.rawCovariant, vectorDot, Shape.fieldLine,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients,
    cadd, csub, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    z₂_off, x₂_off, y₂_off, y₂20_checked, pitch10_73, pitch01_73] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem F₂10_checked : F₂.coeff 1 0 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![15935737/4079880, 2560/1619, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  rw [F₂10_formula]
  simp only [z₂11_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked,
    pitch00_73, covU11_73, covV20_73]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;>
    simp (config := {failIfUnchanged := false}) only [κ, τ, k, t, map_zero, map_one, exactFstE, exactSndE, exactFstD, exactSndD,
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

end GarrenBoozer.Generic.ChartSixExactTorsion
