import GarrenBoozer.Generic.ChartSixExactTorsionNormalTwo

namespace GarrenBoozer.Generic.ChartSixExactTorsion

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

theorem x₂00 : x₂.coeff 0 0 = 0 := by
  simp [x₂, cmul00, homogeneous, DiskCoefficientEvaluation.scalar, term]

theorem x₂10 : x₂.coeff 1 0 = 0 := by
  simp [x₂, cmul00, cmul10, homogeneous, DiskCoefficientEvaluation.scalar, term]

theorem x₂01 : x₂.coeff 0 1 = 0 := by
  simp [x₂, cmul00, cmul01, homogeneous, DiskCoefficientEvaluation.scalar, term]

noncomputable def y₂ : Coefficients A :=
  let qX := q₁+shapeTerm D 2 z₂+shapeTerm D 0 x₂
  cache 2 (DiskCoefficientEvaluation.primitiveV invSucc (-homogeneous 1 (qX.rawJacobian 1 κ τ P.jacobian)*DiskCoefficientEvaluation.scalar c))

theorem y₂20_checked : y₂.coeff 2 0 = 0 := by simp [y₂, DiskCoefficientEvaluation.primitiveV]

private theorem y₂11_formula :
    y₂.coeff 1 1 = -(2*c*x₂.coeff 2 0-b*x₂.coeff 1 1-κ*a^2*c-P.jacobian.coeff 1 0)*c := by
  simp [y₂, DiskCoefficientEvaluation.primitiveV, invSucc, map_one, q₁, Shape.rawJacobian, vectorDot, vectorCross, Shape.toroidalTangent,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply,
    mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00,
    homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01, x₂00, x₂10, x₂01] <;> ring

private theorem y₂02_formula :
    y₂.coeff 0 2 = -(c*x₂.coeff 1 1-2*b*x₂.coeff 0 2-P.jacobian.coeff 0 1)*c*E (qScalar (1/2)) := by
  simp [y₂, DiskCoefficientEvaluation.primitiveV, invSucc, map_one, q₁, Shape.rawJacobian, vectorDot, vectorCross, Shape.toroidalTangent,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply,
    mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00,
    homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01, x₂00, x₂10, x₂01, invSucc] <;> ring

set_option maxRecDepth 8192 in
private theorem jacobian10_73 : P.jacobian.coeff 1 0 = E ⟨![-8/5, 0, 0, 0]⟩ :=
  target_jacobian_10

set_option maxRecDepth 8192 in
private theorem jacobian01_73 : P.jacobian.coeff 0 1 = 0 :=
  target_jacobian_01

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₂11_checked : y₂.coeff 1 1 = ⟨S ⟨![-1936720/713979, -1600/1619, 0, 0]⟩, ⟨![⟨![-25/28, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  rw [y₂11_formula, x₂20_checked, x₂11_checked, jacobian10_73]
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
theorem y₂02_checked : y₂.coeff 0 2 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![-3268793/16319520, -1363/1619, 0, 0]⟩]⟩⟩ := by
  rw [y₂02_formula, x₂11_checked, x₂02_checked, jacobian01_73]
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

noncomputable def q₂ : Shape A := q₁+shapeTerm D 2 z₂+shapeTerm D 0 x₂+shapeTerm D 1 y₂

theorem q₂_eq : particularStepWithConstants 1 q₁ D κ τ ν c half invSucc P = q₂ := by
  simp only [particularStepWithConstants, half, q₂, z₂, x₂, y₂, invSucc]

end

end GarrenBoozer.Generic.ChartSixExactTorsion
