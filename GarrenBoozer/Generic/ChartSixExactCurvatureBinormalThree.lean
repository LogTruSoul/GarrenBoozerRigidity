import GarrenBoozer.Generic.ChartSixExactCurvatureNormalThree

namespace GarrenBoozer.Generic.FrequencyQuotientCoordinates

open Polynomial

variable {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}

/-- Scalar multiplication acts componentwise on the power-coordinate basis. -/
theorem scalarHom_mul_coordinates (a : Fin (n+1) → K) (c : K) (v : FrequencyQuotientCoordinates a) :
    scalarHom a c * v = ⟨fun i => c * v.coeff i⟩ := by
  apply FrequencyQuotientCoordinates.ext
  apply quotientCoordinates_injective a
  change represent a (scalarHom a c * v) = represent a ⟨fun i => c * v.coeff i⟩
  rw [represent_mul]
  change represent a (scalar a c) * represent a v = _
  rw [represent_scalar]
  have h : lowPolynomial (fun i => c * v.coeff i) = C c * lowPolynomial v.coeff := by
    simp only [lowPolynomial, map_mul, Finset.mul_sum, mul_assoc]
  change _ = AdjoinRoot.mk (monicModulus a) (lowPolynomial (fun i => c * v.coeff i))
  rw [h, map_mul] <;> rfl

end GarrenBoozer.Generic.FrequencyQuotientCoordinates

namespace GarrenBoozer.Generic.ChartSixExactInput

open SixWitness FrequencyQuotientCoordinates

theorem exactFstE (p : F) : (E p).fst = S p := rfl
theorem exactSndE (p : F) : (E p).snd = 0 := rfl
theorem exactFstD (p : A) : (D p).fst = 0 := rfl
theorem exactSndD (p : A) : (D p).snd = d.val * p.snd := rfl

theorem exactScalars_mul (p q : F) : S p * S q = S (p*q) := (map_mul S p q).symm

theorem exactScalar_mul (p : F) (v : R) : S p * v = ⟨fun i => p*v.coeff i⟩ :=
  scalarHom_mul_coordinates modeTwoTail p v

theorem exactMul_scalar (v : R) (p : F) : v * S p = ⟨fun i => p*v.coeff i⟩ := by
  rw [mul_comm, exactScalar_mul]

theorem exactModeRoot_mul (v : R) : d.val * v = ⟨shiftReduce modeTwoTail v.coeff⟩ :=
  frequencyRoot_mul modeTwoTail v

theorem exactBaseScalar_mul (q : ℚ) (v : F) : qScalar q * v = ⟨fun i => q*v.coeff i⟩ :=
  scalarHom_mul_coordinates cosineTail q v

theorem exactBaseMul_scalar (v : F) (q : ℚ) : v * qScalar q = ⟨fun i => q*v.coeff i⟩ := by
  rw [mul_comm, exactBaseScalar_mul]

end GarrenBoozer.Generic.ChartSixExactInput

namespace GarrenBoozer.Generic.ChartSixExactCurvature

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

theorem x₃_off (i j : ℕ) (h : i+j ≠ 3) : x₃.coeff i j = 0 := by
  simp [x₃, coeff_mul_scalar, homogeneous, h]

noncomputable def y₃ : Coefficients A :=
  let qX := q₂Plus+shapeTerm D 2 z₃+shapeTerm D 0 x₃
  cache 3 (DiskCoefficientEvaluation.primitiveV invSucc
    (-homogeneous 2 (qX.rawJacobian 1 κ τ P.jacobian)*DiskCoefficientEvaluation.scalar c))

private noncomputable def toroidalX₁₀ : A := D a-τ*b
private noncomputable def toroidalX₀₁ : A := -(τ*c)
private noncomputable def toroidalY₁₀ : A := D b+τ*a
private noncomputable def toroidalY₀₁ : A := D c
private noncomputable def crossX₁₀ : A := b*z₂.coeff 1 1-2*c*z₂.coeff 2 0
private noncomputable def crossX₀₁ : A := 2*b*z₂.coeff 0 2-c*z₂.coeff 1 1
private noncomputable def crossY₁₀ : A := -(a*z₂.coeff 1 1)
private noncomputable def crossY₀₁ : A := -(2*a*z₂.coeff 0 2)
private noncomputable def crossZ₁₀ : A := a*y₂.coeff 1 1+2*c*x₂.coeff 2 0-b*x₂.coeff 1 1
private noncomputable def crossZ₀₁ : A := 2*a*y₂.coeff 0 2+c*x₂.coeff 1 1-2*b*x₂.coeff 0 2

private noncomputable def J₂₀ : A :=
  3*c*x₃.coeff 3 0-b*x₃.coeff 2 1+2*x₂.coeff 2 0*y₂.coeff 1 1-2*h₂*x₂.coeff 1 1+
    crossX₁₀*toroidalX₁₀+crossY₁₀*toroidalY₁₀+crossZ₁₀*δ₁₀+
    a*c*(D (z₂.coeff 2 0)-κ*x₂.coeff 2 0)-P.jacobian.coeff 2 0
private noncomputable def J₁₁ : A :=
  2*c*x₃.coeff 2 1-2*b*x₃.coeff 1 2+4*x₂.coeff 2 0*y₂.coeff 0 2-4*h₂*x₂.coeff 0 2+
    crossX₁₀*toroidalX₀₁+crossX₀₁*toroidalX₁₀+crossY₁₀*toroidalY₀₁+crossY₀₁*toroidalY₁₀+
    crossZ₀₁*δ₁₀+a*c*(D (z₂.coeff 1 1)-κ*x₂.coeff 1 1)-P.jacobian.coeff 1 1
private noncomputable def J₀₂ : A :=
  c*x₃.coeff 1 2-3*b*x₃.coeff 0 3+2*x₂.coeff 1 1*y₂.coeff 0 2-2*y₂.coeff 1 1*x₂.coeff 0 2+
    crossX₀₁*toroidalX₀₁+crossY₀₁*toroidalY₀₁+
    a*c*(D (z₂.coeff 0 2)-κ*x₂.coeff 0 2)-P.jacobian.coeff 0 2

theorem y₃30_zero : y₃.coeff 3 0 = 0 := by simp [y₃, DiskCoefficientEvaluation.primitiveV]



private theorem y₃_formulas :
    y₃.coeff 2 1 = -J₂₀*c ∧
    y₃.coeff 1 2 = -J₁₁*c*E (qScalar (1/2)) ∧
    y₃.coeff 0 3 = -J₀₂*c*E (qScalar (1/3)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [y₃, DiskCoefficientEvaluation.primitiveV, invSucc, map_one, q₂Plus, q₂, leading_term_shape, Shape.rawJacobian,
      vectorDot, vectorCross, Shape.toroidalTangent, Shape.toroidalChange, Shape.partial, shapeTerm, add_shape_apply,
      add_toroidal_apply, mapCoefficients, cadd, csub, cneg, czero, coeff_mul30, coeff_mul21, coeff_mul12,
      coeff_mul03, cmul20, cmul11, cmul02, cmul10, cmul01,
      cmul00, homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, coeff_mul_scalar, term,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, z₂_off, x₂_off, y₂_off, z₃_off, x₃_off,
      y₂20_checked, invSucc, J₂₀, J₁₁, J₀₂, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
      crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₃21_checked : y₃.coeff 2 1 = ⟨S ⟨![68639085798426647183759036280013/149035748081191300358484295680000, -2102691776457369637693059029/1689747710671103178667622400, 1142571023220672882887875/306530196947138898624512, -5049646490478515625/37418236932023791336]⟩, ⟨![⟨![464230759419342170430113647087031/106454105772279500256060211200000, -3613285461659807996356227029/1689747710671103178667622400, 1142571023220672882887875/306530196947138898624512, -5049646490478515625/37418236932023791336]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  have hTarget := target_jacobian_20
  rw [y₃_formulas.1]
  simp only [J₂₀, J₁₁, J₀₂, hTarget, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
    crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀, z₂20_checked, z₂11_checked,
    z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;>
    simp (config := {failIfUnchanged := false}) only [exactFstE, exactSndE, exactFstD, exactSndD,
      TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      op_smul_eq_smul, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero,
      sub_self, sub_zero, exactScalars_mul, exactScalar_mul, exactMul_scalar, exactModeRoot_mul] <;>
    apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    simp (config := {failIfUnchanged := false}) only [FrequencyQuotientCoordinates.coeff, exactBaseScalar_mul,
      exactBaseMul_scalar, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero, sub_self, sub_zero] <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₃12_checked : y₃.coeff 1 2 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![1552135506871976609206433767041425203/1086718996425353231780614656000000000, -72738209325130136021986795573433/4107025685658931337039360000000, 1938501232545590978770017/1532650984735694493122560, -9990665091052734375/37418236932023791336]⟩]⟩⟩ := by
  have hTarget := target_jacobian_11
  rw [y₃_formulas.2.1]
  simp only [J₂₀, J₁₁, J₀₂, hTarget, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
    crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀, z₂20_checked, z₂11_checked,
    z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;>
    simp (config := {failIfUnchanged := false}) only [exactFstE, exactSndE, exactFstD, exactSndD,
      TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      op_smul_eq_smul, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero,
      sub_self, sub_zero, exactScalars_mul, exactScalar_mul, exactMul_scalar, exactModeRoot_mul] <;>
    apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    simp (config := {failIfUnchanged := false}) only [FrequencyQuotientCoordinates.coeff, exactBaseScalar_mul,
      exactBaseMul_scalar, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero, sub_self, sub_zero] <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₃03_checked : y₃.coeff 0 3 = ⟨S ⟨![277652585108374573724058399576671/248392913468652167264140492800000, 8294959195659738453630353219/938748728150612877037568000, 2006003857396734462916375/306530196947138898624512, 39484335838623046875/37418236932023791336]⟩, ⟨![⟨![517922575764380935739478116572859/106454105772279500256060211200000, -10145181282625962160140007/57474411927588543492096000, 2006003857396734462916375/306530196947138898624512, 39484335838623046875/37418236932023791336]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  have hTarget := target_jacobian_02
  rw [y₃_formulas.2.2]
  simp only [J₂₀, J₁₁, J₀₂, hTarget, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
    crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀, z₂20_checked, z₂11_checked,
    z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;>
    simp (config := {failIfUnchanged := false}) only [exactFstE, exactSndE, exactFstD, exactSndD,
      TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      op_smul_eq_smul, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero,
      sub_self, sub_zero, exactScalars_mul, exactScalar_mul, exactMul_scalar, exactModeRoot_mul] <;>
    apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    simp (config := {failIfUnchanged := false}) only [FrequencyQuotientCoordinates.coeff, exactBaseScalar_mul,
      exactBaseMul_scalar, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero, sub_self, sub_zero] <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

end

end GarrenBoozer.Generic.ChartSixExactCurvature
