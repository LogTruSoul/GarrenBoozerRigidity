import GarrenBoozer.Generic.ChartSixExactTorsionLeading

namespace GarrenBoozer.Generic.ChartSixExactTorsion

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

noncomputable def z₂ : Coefficients A :=
  let U := homogeneous 1 (q₁.rawCovariant 1 κ τ P.pitch P.covU 0)
  let V := homogeneous 1 (q₁.rawCovariant 1 κ τ P.pitch P.covV 1)
  cache 2 (-(u*U + v*V) * DiskCoefficientEvaluation.scalar (E (qScalar (1/2))))

theorem cmul00 (p q : Coefficients A) :
    (p*q).coeff 0 0 = p.coeff 0 0*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 1 ×ˢ Finset.range 1, p.coeff r.1 r.2*q.coeff (0-r.1) (0-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem cmul10 (p q : Coefficients A) :
    (p*q).coeff 1 0 = p.coeff 0 0*q.coeff 1 0+p.coeff 1 0*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 2 ×ˢ Finset.range 1, p.coeff r.1 r.2*q.coeff (1-r.1) (0-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem cmul20 (p q : Coefficients A) :
    (p*q).coeff 2 0 = p.coeff 0 0*q.coeff 2 0+p.coeff 1 0*q.coeff 1 0+p.coeff 2 0*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 3 ×ˢ Finset.range 1, p.coeff r.1 r.2*q.coeff (2-r.1) (0-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem cmul01 (p q : Coefficients A) :
    (p*q).coeff 0 1 = p.coeff 0 0*q.coeff 0 1+p.coeff 0 1*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 1 ×ˢ Finset.range 2, p.coeff r.1 r.2*q.coeff (0-r.1) (1-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem cmul02 (p q : Coefficients A) :
    (p*q).coeff 0 2 = p.coeff 0 0*q.coeff 0 2+p.coeff 0 1*q.coeff 0 1+p.coeff 0 2*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 1 ×ˢ Finset.range 3, p.coeff r.1 r.2*q.coeff (0-r.1) (2-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem cmul11 (p q : Coefficients A) :
    (p*q).coeff 1 1 =
      p.coeff 0 0*q.coeff 1 1+p.coeff 0 1*q.coeff 1 0+p.coeff 1 0*q.coeff 0 1+p.coeff 1 1*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 2 ×ˢ Finset.range 2, p.coeff r.1 r.2*q.coeff (1-r.1) (1-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ, add_assoc]

theorem cadd (p q : Coefficients A) (i j : ℕ) :
    (p+q).coeff i j = p.coeff i j+q.coeff i j := rfl

theorem csub (p q : Coefficients A) (i j : ℕ) :
    (p-q).coeff i j = p.coeff i j-q.coeff i j := rfl

theorem cneg (p : Coefficients A) (i j : ℕ) : (-p).coeff i j = -(p.coeff i j) := rfl

theorem czero (i j : ℕ) : (0 : Coefficients A).coeff i j = 0 := by
  change (if i=0 ∧ j=0 then (0 : A) else 0) = 0
  simp

private theorem z₂20_formula :
    z₂.coeff 2 0 = -((D a-τ*b)*a+(D b+τ*a+P.pitch.coeff 0 0*c)*b-P.covU.coeff 1 0)*E (qScalar (1/2)) := by
  simp [z₂, q₁, Shape.rawCovariant, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    cadd, csub, cneg, czero, cmul20, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

private theorem z₂11_formula :
    z₂.coeff 1 1 = -((-τ*c-P.pitch.coeff 0 0*a)*a+(D c-P.pitch.coeff 0 0*b)*b-P.covU.coeff 0 1+
      ((D b+τ*a+P.pitch.coeff 0 0*c)*c-P.covV.coeff 1 0))*E (qScalar (1/2)) := by
  simp [z₂, q₁, Shape.rawCovariant, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    cadd, csub, cneg, czero, cmul11, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    sub_eq_add_neg] <;> ring

private theorem z₂02_formula :
    z₂.coeff 0 2 = -((D c-P.pitch.coeff 0 0*b)*c-P.covV.coeff 0 1)*E (qScalar (1/2)) := by
  simp [z₂, q₁, Shape.rawCovariant, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    cadd, csub, cneg, czero, cmul02, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    sub_eq_add_neg] <;> ring



set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₂20_checked : z₂.coeff 2 0 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![-1/14, 0, 0, 0]⟩]⟩⟩ := by
  rw [z₂20_formula]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked, target_pitch_00, target_covU_10, target_covU_01, target_covV_10, target_covV_01]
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
theorem z₂11_checked : z₂.coeff 1 1 = ⟨S ⟨![-369/2800, 0, 0, 0]⟩, ⟨![⟨![1, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  rw [z₂11_formula]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked, target_pitch_00, target_covU_10, target_covU_01, target_covV_10, target_covV_01]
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
theorem z₂02_checked : z₂.coeff 0 2 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![1/14, 0, 0, 0]⟩]⟩⟩ := by
  rw [z₂02_formula]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked, target_pitch_00, target_covU_10, target_covU_01, target_covV_10, target_covV_01]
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

theorem add_shape_apply (q r : Shape A) (i : Fin 3) : (q+r).shape i = q.shape i+r.shape i := rfl

theorem add_coeff_apply (p q : Coefficients A) (i j : ℕ) :
    (p+q).coeff i j = p.coeff i j + q.coeff i j := rfl

theorem zero_coeff_apply (i j : ℕ) : (0 : Coefficients A).coeff i j = 0 := by
  change (if i=0 ∧ j=0 then (0 : A) else 0) = 0
  simp

end

end GarrenBoozer.Generic.ChartSixExactTorsion
