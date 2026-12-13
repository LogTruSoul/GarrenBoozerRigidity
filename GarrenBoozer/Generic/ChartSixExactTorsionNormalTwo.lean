import GarrenBoozer.Generic.ChartSixExactTorsionTangentTwo

namespace GarrenBoozer.Generic.ChartSixExactTorsion

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

private theorem normalPitch00 : P.pitch.coeff 0 0 = E ⟨![2/7, 0, 0, 0]⟩ :=
  target_pitch_00

private theorem normalMetric20 : P.metric.coeff 2 0 = E ⟨![-1029664/2549925, -1024/1619, 0, 0]⟩ :=
  target_metric_20

private theorem normalMetric11 : P.metric.coeff 1 1 = 0 :=
  target_metric_11

private theorem normalMetric02 : P.metric.coeff 0 2 = E ⟨![-1185104/509985, 5452/1619, 0, 0]⟩ :=
  target_metric_02

theorem add_toroidal_apply (q r : Shape A) (i : Fin 3) :
    (q+r).toroidal i = q.toroidal i + r.toroidal i := rfl

theorem z₂00 : z₂.coeff 0 0 = 0 := by
  simp [z₂, cmul00, cadd, cneg, homogeneous, u, v, DiskCoefficientEvaluation.scalar, term]

theorem z₂10 : z₂.coeff 1 0 = 0 := by
  simp [z₂, cmul00, cmul10, cadd, cneg, homogeneous, u, v, DiskCoefficientEvaluation.scalar, term]

theorem z₂01 : z₂.coeff 0 1 = 0 := by
  simp [z₂, cmul00, cmul01, cadd, cneg, homogeneous, u, v, DiskCoefficientEvaluation.scalar, term]

noncomputable def x₂ : Coefficients A :=
  let qZ := q₁ + shapeTerm D 2 z₂
  cache 2 (homogeneous 2 (qZ.rawMetric 1 κ τ P.pitch P.metric)*DiskCoefficientEvaluation.scalar (E (qScalar (1/2))*ν))

private theorem x₂20_formula :
    x₂.coeff 2 0 = ((D a-τ*b)^2+(D b+τ*a+P.pitch.coeff 0 0*c)^2+(κ*a)^2+
      2*(D (z₂.coeff 2 0)+P.pitch.coeff 0 0*z₂.coeff 1 1)-P.metric.coeff 2 0)*(E (qScalar (1/2))*ν) := by
  simp [x₂, q₁, Shape.rawMetric, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero,
    cmul20, cmul10, cmul01, cmul00, homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01] <;> ring

private theorem x₂11_formula :
    x₂.coeff 1 1 = (2*(D a-τ*b)*(-τ*c-P.pitch.coeff 0 0*a)+
      2*(D b+τ*a+P.pitch.coeff 0 0*c)*(D c-P.pitch.coeff 0 0*b)+
      2*(D (z₂.coeff 1 1)+2*P.pitch.coeff 0 0*(z₂.coeff 0 2-z₂.coeff 2 0))-
      P.metric.coeff 1 1)*(E (qScalar (1/2))*ν) := by
  simp [x₂, q₁, Shape.rawMetric, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero,
    cmul11, cmul10, cmul01, cmul00, homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01] <;> ring

private theorem x₂02_formula :
    x₂.coeff 0 2 = ((-τ*c-P.pitch.coeff 0 0*a)^2+(D c-P.pitch.coeff 0 0*b)^2+
      2*(D (z₂.coeff 0 2)-P.pitch.coeff 0 0*z₂.coeff 1 1)-P.metric.coeff 0 2)*(E (qScalar (1/2))*ν) := by
  simp [x₂, q₁, Shape.rawMetric, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero,
    cmul02, cmul10, cmul01, cmul00, homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₂20_checked : x₂.coeff 2 0 = ⟨S ⟨![9781928/17849475, 512/1619, 0, 0]⟩, ⟨![⟨![2/7, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  rw [x₂20_formula, z₂20_checked, z₂11_checked, normalPitch00, normalMetric20]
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
theorem x₂11_checked : x₂.coeff 1 1 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![51/49, 0, 0, 0]⟩]⟩⟩ := by
  rw [x₂11_formula, z₂11_checked, z₂02_checked, z₂20_checked, normalPitch00, normalMetric11]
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
theorem x₂02_checked : x₂.coeff 0 2 = ⟨S ⟨![35004287/28559160, -2726/1619, 0, 0]⟩, ⟨![⟨![-2/7, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  rw [x₂02_formula, z₂02_checked, z₂11_checked, normalPitch00, normalMetric02]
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
