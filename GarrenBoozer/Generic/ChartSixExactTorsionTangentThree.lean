import GarrenBoozer.Generic.ChartSixExactTorsionCurlOne

namespace GarrenBoozer.Generic.ChartSixExactTorsion

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

private theorem scalar_u_square (v : A) :
    DiskCoefficientEvaluation.scalar v * (u^2) = term v 2 0 := by
  have h₁ : (DiskCoefficientEvaluation.scalar (1 : A) * u) = u := by
    apply Coefficients.extensional
    intro i j
    simp [DiskCoefficientEvaluation.scalar, u, coeff_term_mul]
  have h₂ : (u*u : Coefficients A) = term 1 2 0 := by
    apply Coefficients.extensional
    intro i j
    simp only [u, coeff_term_mul]
    by_cases h : 1 ≤ i
    · have hi : i-1=1 ↔ i=2 := by omega
      simp [term, h, hi]
    · have hi : i ≠ 2 := by omega
      simp [term, h, hi]
  change DiskCoefficientEvaluation.scalar v * ((DiskCoefficientEvaluation.scalar 1 * u)*u) = _
  rw [h₁, h₂]
  apply Coefficients.extensional
  intro i j
  simp only [DiskCoefficientEvaluation.scalar, coeff_term_mul, Nat.zero_le, and_self, if_true, Nat.sub_zero]
  simp [term, mul_ite]

private theorem map_term_angle (v : A) : mapCoefficients D (term v 2 0) = term (D v) 2 0 := by
  apply Coefficients.extensional
  intro i j
  simp [mapCoefficients, term, apply_ite D, map_zero]

noncomputable def q₂Plus : Shape A := q₂+shapeTerm D 1 (term h₂ 2 0)

private theorem freeBinormal_zero_eq (h : A) : freeBinormal 0 h (D h) = shapeTerm D 1 (term h 2 0) := by
  simp only [freeBinormal, shapeTerm, show (0 : ℕ)+2 = 2 by decide, scalar_u_square, map_term_angle]
  congr <;> funext i <;> fin_cases i <;> rfl

theorem q₂Plus_eq : q₂+freeBinormal 0 h₂ (D h₂) = q₂Plus :=
  congrArg (q₂ + ·) (freeBinormal_zero_eq h₂)

private theorem scalar_mul_u (v : A) : DiskCoefficientEvaluation.scalar v*u = term v 1 0 := by
  apply Coefficients.extensional
  intro i j
  simp only [DiskCoefficientEvaluation.scalar, u, coeff_term_mul, Nat.zero_le, and_self, if_true, Nat.sub_zero]
  simp [term, mul_ite]

private theorem scalar_mul_v (u : A) : DiskCoefficientEvaluation.scalar u*v = term u 0 1 := by
  apply Coefficients.extensional
  intro i j
  simp only [DiskCoefficientEvaluation.scalar, v, coeff_term_mul, Nat.zero_le, and_self, if_true, Nat.sub_zero]
  simp [term, mul_ite]

theorem leading_term_shape : q₁ =
    ⟨![term a 1 0, term b 1 0+term c 0 1, 0], ![term (D a) 1 0, term (D b) 1 0+term (D c) 0 1, 0]⟩ := by
  simp [q₁, leading, scalar_mul_u, scalar_mul_v]

noncomputable def z₃ : Coefficients A :=
  let U := homogeneous 2 (q₂Plus.rawCovariant 1 κ τ P.pitch P.covU 0)
  let V := homogeneous 2 (q₂Plus.rawCovariant 1 κ τ P.pitch P.covV 1)
  cache 3 (-(u*U+v*V)*DiskCoefficientEvaluation.scalar (E (qScalar (1/3))))



set_option maxRecDepth 8192 in
private theorem covU20_73 : P.covU.coeff 2 0 = 0 :=
  target_covU_20

set_option maxRecDepth 8192 in
private theorem covV02_73 : P.covV.coeff 0 2 = E ⟨![56/45, 0, 0, 0]⟩ :=
  target_covV_02

noncomputable def w : A := P.pitch.coeff 0 0
noncomputable def α₁₀ : A := D a-τ*b
noncomputable def α₀₁ : A := -τ*c-w*a
noncomputable def γ₁₀ : A := D b+τ*a+w*c
noncomputable def γ₀₁ : A := D c-w*b
noncomputable def δ₁₀ : A := -(κ*a)

noncomputable def α₂₀ : A := D (x₂.coeff 2 0)-τ*h₂+κ*z₂.coeff 2 0+w*x₂.coeff 1 1
noncomputable def α₁₁ : A := D (x₂.coeff 1 1)-τ*y₂.coeff 1 1+κ*z₂.coeff 1 1+2*w*(x₂.coeff 0 2-x₂.coeff 2 0)
noncomputable def α₀₂ : A := D (x₂.coeff 0 2)-τ*y₂.coeff 0 2+κ*z₂.coeff 0 2-w*x₂.coeff 1 1
noncomputable def γ₂₀ : A := D h₂+τ*x₂.coeff 2 0+w*y₂.coeff 1 1
noncomputable def γ₁₁ : A := D (y₂.coeff 1 1)+τ*x₂.coeff 1 1+2*w*(y₂.coeff 0 2-h₂)
noncomputable def γ₀₂ : A := D (y₂.coeff 0 2)+τ*x₂.coeff 0 2-w*y₂.coeff 1 1

private noncomputable def A₂₀ : A :=
  a*α₂₀+b*γ₂₀+2*x₂.coeff 2 0*α₁₀+2*h₂*γ₁₀+2*z₂.coeff 2 0*δ₁₀-P.covU.coeff 2 0
private noncomputable def A₁₁ : A :=
  a*α₁₁+b*γ₁₁+2*x₂.coeff 2 0*α₀₁+x₂.coeff 1 1*α₁₀+2*h₂*γ₀₁+y₂.coeff 1 1*γ₁₀+
    z₂.coeff 1 1*δ₁₀-P.covU.coeff 1 1
private noncomputable def A₀₂ : A :=
  a*α₀₂+b*γ₀₂+x₂.coeff 1 1*α₀₁+y₂.coeff 1 1*γ₀₁-P.covU.coeff 0 2
private noncomputable def C₂₀ : A :=
  c*γ₂₀+x₂.coeff 1 1*α₁₀+y₂.coeff 1 1*γ₁₀+z₂.coeff 1 1*δ₁₀-P.covV.coeff 2 0
private noncomputable def C₁₁ : A :=
  c*γ₁₁+x₂.coeff 1 1*α₀₁+2*x₂.coeff 0 2*α₁₀+y₂.coeff 1 1*γ₀₁+2*y₂.coeff 0 2*γ₁₀+
    2*z₂.coeff 0 2*δ₁₀-P.covV.coeff 1 1
private noncomputable def C₀₂ : A :=
  c*γ₀₂+2*x₂.coeff 0 2*α₀₁+2*y₂.coeff 0 2*γ₀₁-P.covV.coeff 0 2

private theorem z₃_formulas :
    z₃.coeff 3 0 = -A₂₀*E (qScalar (1/3)) ∧
    z₃.coeff 2 1 = -(A₁₁+C₂₀)*E (qScalar (1/3)) ∧
    z₃.coeff 1 2 = -(A₀₂+C₁₁)*E (qScalar (1/3)) ∧
    z₃.coeff 0 3 = -C₀₂*E (qScalar (1/3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [z₃, cache_eq, coeff_mul_scalar, cneg, cadd, u, v, coeff_term_mul, one_mul] <;>
    simp [homogeneous, q₂Plus, q₂, leading_term_shape, Shape.rawCovariant, vectorDot, Shape.fieldLine,
      Shape.toroidalChange, Shape.partial, shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients, cadd, csub, czero,
      cmul20, cmul11, cmul02, cmul10, cmul01, cmul00, derivative, u, v,
      DiskCoefficientEvaluation.scalar, coeff_mul_scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, z₂_off, x₂_off, y₂_off, y₂20_checked, pitch10_73, pitch01_73,
      A₂₀, A₁₁, A₀₂, C₂₀, C₁₁, C₀₂, w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀,
      α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₃30_checked : z₃.coeff 3 0 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![33595789/85677480, 6250/11333, 0, 0]⟩]⟩⟩ := by
  rw [z₃_formulas.1]
  simp only [A₂₀, A₁₁, A₀₂, C₂₀, C₁₁, C₀₂, w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀,
    α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, z₂20_checked, z₂11_checked, z₂02_checked,
    x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    pitch00_73, covU20_73, covU11_73, covU02_73, covV20_73, covV11_73, covV02_73]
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₃21_checked : z₃.coeff 2 1 = ⟨S ⟨![3320310751/2498926500, 8000/11333, 0, 0]⟩, ⟨![⟨![-143878421/42838740, -6890/1619, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  rw [z₃_formulas.2.1]
  simp only [A₂₀, A₁₁, A₀₂, C₂₀, C₁₁, C₀₂, w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀,
    α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, z₂20_checked, z₂11_checked, z₂02_checked,
    x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    pitch00_73, covU20_73, covU11_73, covU02_73, covV20_73, covV11_73, covV02_73]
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₃12_checked : z₃.coeff 1 2 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![19430/713979, -2560/11333, 0, 0]⟩]⟩⟩ := by
  rw [z₃_formulas.2.2.1]
  simp only [A₂₀, A₁₁, A₀₂, C₂₀, C₁₁, C₀₂, w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀,
    α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, z₂20_checked, z₂11_checked, z₂02_checked,
    x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    pitch00_73, covU20_73, covU11_73, covU02_73, covV20_73, covV11_73, covV02_73]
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₃03_checked : z₃.coeff 0 3 = ⟨S ⟨![14921762/53548425, -9088/24285, 0, 0]⟩, ⟨![⟨![772123/28559160, -6815/3238, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  rw [z₃_formulas.2.2.2]
  simp only [A₂₀, A₁₁, A₀₂, C₂₀, C₁₁, C₀₂, w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀,
    α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, z₂20_checked, z₂11_checked, z₂02_checked,
    x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    pitch00_73, covU20_73, covU11_73, covU02_73, covV20_73, covV11_73, covV02_73]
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
