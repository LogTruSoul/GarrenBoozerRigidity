import GarrenBoozer.Generic.ChartSevenModulus113Stage

namespace GarrenBoozer.Generic.ChartSevenModulus113

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

private theorem normalPitch00 : P.pitch.coeff 0 0 = E 81 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).pitch.coeff 0 0 = 81)

private theorem normalMetric20 : P.metric.coeff 2 0 = E 54 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).metric.coeff 2 0 = 54)

private theorem normalMetric11 : P.metric.coeff 1 1 = E 109 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).metric.coeff 1 1 = 109)

private theorem normalMetric02 : P.metric.coeff 0 2 = E 46 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).metric.coeff 0 2 = 46)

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
  cache 2 (homogeneous 2 (qZ.rawMetric 1 κ τ P.pitch P.metric)*DiskCoefficientEvaluation.scalar (E (1/2)*ν))

private theorem x₂20_formula :
    x₂.coeff 2 0 = ((D a-τ*b)^2+(D b+τ*a+P.pitch.coeff 0 0*c)^2+(κ*a)^2+
      2*(D (z₂.coeff 2 0)+P.pitch.coeff 0 0*z₂.coeff 1 1)-P.metric.coeff 2 0)*(E (1/2)*ν) := by
  simp [x₂, q₁, Shape.rawMetric, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero,
    cmul20, cmul10, cmul01, cmul00, homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01] <;> ring

private theorem x₂11_formula :
    x₂.coeff 1 1 = (2*(D a-τ*b)*(-τ*c-P.pitch.coeff 0 0*a)+
      2*(D b+τ*a+P.pitch.coeff 0 0*c)*(D c-P.pitch.coeff 0 0*b)+
      2*(D (z₂.coeff 1 1)+2*P.pitch.coeff 0 0*(z₂.coeff 0 2-z₂.coeff 2 0))-
      P.metric.coeff 1 1)*(E (1/2)*ν) := by
  simp [x₂, q₁, Shape.rawMetric, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero,
    cmul11, cmul10, cmul01, cmul00, homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01] <;> ring

private theorem x₂02_formula :
    x₂.coeff 0 2 = ((-τ*c-P.pitch.coeff 0 0*a)^2+(D c-P.pitch.coeff 0 0*b)^2+
      2*(D (z₂.coeff 0 2)-P.pitch.coeff 0 0*z₂.coeff 1 1)-P.metric.coeff 0 2)*(E (1/2)*ν) := by
  simp [x₂, q₁, Shape.rawMetric, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero,
    cmul02, cmul10, cmul01, cmul00, homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₂20_checked : x₂.coeff 2 0 = ⟨⟨![75, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 108, 61, 59, 20, 0, 27]⟩, ⟨![85, 56, 58, 86, 37, 22, 20]⟩⟩ := by
  rw [x₂20_formula, z₂20_checked, z₂11_checked, normalPitch00, normalMetric20]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₂11_checked : x₂.coeff 1 1 = ⟨⟨![2, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 49, 75, 62, 3, 36, 0]⟩, ⟨![102, 15, 44, 70, 43, 0, 109]⟩⟩ := by
  rw [x₂11_formula, z₂11_checked, z₂02_checked, z₂20_checked, normalPitch00, normalMetric11]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₂02_checked : x₂.coeff 0 2 = ⟨⟨![99, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 79, 57, 36, 102, 0, 59]⟩, ⟨![27, 23, 72, 67, 63, 112, 0]⟩⟩ := by
  rw [x₂02_formula, z₂02_checked, z₂11_checked, normalPitch00, normalMetric02]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  ext i <;> fin_cases i <;> decide +kernel


private theorem normal₂_coeff (i j : ℕ) :
    ((particularStep 1 E q₁ D κ τ ν c P).shape 0).coeff i j = (q₁.shape 0).coeff i j+x₂.coeff i j := by
  have h₀ (p : Coefficients A) : (shapeTerm D 0 p).shape 0 = p := by simp [shapeTerm]
  have h₁ (p : Coefficients A) : (shapeTerm D 1 p).shape 0 = 0 := by
    simp [shapeTerm, show (0 : Fin 3) ≠ 1 by decide]
  have h₂ (p : Coefficients A) : (shapeTerm D 2 p).shape 0 = 0 := by
    simp [shapeTerm, show (0 : Fin 3) ≠ 2 by decide]
  have hhalf : (((↑(1 : ℕ) : ZMod 113)+1)⁻¹) = 1/2 := by norm_num [one_div]
  simp only [particularStep, add_shape_apply, h₀, h₁, h₂, add_coeff_apply, zero_coeff_apply,
    add_zero, hhalf, z₂, x₂]

/-- The three degree-two normal coefficients in the actual scalar recurrence. -/
theorem chartSeven_factorNormalDegreeTwo113 :
    let x₂ := (particularStep 1 E q₁ D κ τ ν c P).shape 0
    x₂.coeff 2 0 = ⟨⟨![75, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 108, 61, 59, 20, 0, 27]⟩, ⟨![85, 56, 58, 86, 37, 22, 20]⟩⟩ ∧
    x₂.coeff 1 1 = ⟨⟨![2, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 49, 75, 62, 3, 36, 0]⟩, ⟨![102, 15, 44, 70, 43, 0, 109]⟩⟩ ∧
    x₂.coeff 0 2 = ⟨⟨![99, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 79, 57, 36, 102, 0, 59]⟩, ⟨![27, 23, 72, 67, 63, 112, 0]⟩⟩ := by
  dsimp only
  rw [normal₂_coeff, normal₂_coeff, normal₂_coeff, x₂20_checked, x₂11_checked, x₂02_checked]
  simp [q₁, leading, cmul20, cmul11, cmul02, u, DiskCoefficientEvaluation.scalar, term]

theorem x₂00 : x₂.coeff 0 0 = 0 := by
  simp [x₂, cmul00, homogeneous, DiskCoefficientEvaluation.scalar, term]

theorem x₂10 : x₂.coeff 1 0 = 0 := by
  simp [x₂, cmul00, cmul10, homogeneous, DiskCoefficientEvaluation.scalar, term]

theorem x₂01 : x₂.coeff 0 1 = 0 := by
  simp [x₂, cmul00, cmul01, homogeneous, DiskCoefficientEvaluation.scalar, term]

noncomputable def y₂ : Coefficients A :=
  let qX := q₁+shapeTerm D 2 z₂+shapeTerm D 0 x₂
  let invSucc := fun j : ℕ => E (((j : ZMod 113)+1)⁻¹)
  cache 2 (DiskCoefficientEvaluation.primitiveV invSucc (-homogeneous 1 (qX.rawJacobian 1 κ τ P.jacobian)*DiskCoefficientEvaluation.scalar c))

theorem y₂20_checked : y₂.coeff 2 0 = 0 := by simp [y₂, DiskCoefficientEvaluation.primitiveV]

private theorem y₂11_formula :
    y₂.coeff 1 1 = -(2*c*x₂.coeff 2 0-b*x₂.coeff 1 1-κ*a^2*c-P.jacobian.coeff 1 0)*c := by
  simp [y₂, DiskCoefficientEvaluation.primitiveV, q₁, Shape.rawJacobian, vectorDot, vectorCross, Shape.toroidalTangent,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply,
    mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00,
    homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01, x₂00, x₂10, x₂01] <;> ring

private theorem y₂02_formula :
    y₂.coeff 0 2 = -(c*x₂.coeff 1 1-2*b*x₂.coeff 0 2-P.jacobian.coeff 0 1)*c*E (1/2) := by
  have hhalf : (((↑(1 : ℕ) : ZMod 113)+1)⁻¹) = 1/2 := by norm_num [one_div]
  simp [y₂, DiskCoefficientEvaluation.primitiveV, q₁, Shape.rawJacobian, vectorDot, vectorCross, Shape.toroidalTangent,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply,
    mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00,
    homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01, x₂00, x₂10, x₂01, hhalf] <;> ring

set_option maxRecDepth 8192 in
private theorem jacobian10_113 : P.jacobian.coeff 1 0 = E 21 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).jacobian.coeff 1 0 = 21)

set_option maxRecDepth 8192 in
private theorem jacobian01_113 : P.jacobian.coeff 0 1 = 0 := by
  rw [← mapBaseTargets113, ← E.map_zero]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).jacobian.coeff 0 1 = 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₂11_checked : y₂.coeff 1 1 = ⟨⟨![33, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 43, 68, 110, 96, 0, 71]⟩, ⟨![97, 78, 4, 51, 26, 95, 38]⟩⟩ := by
  rw [y₂11_formula, x₂20_checked, x₂11_checked, jacobian10_113]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₂02_checked : y₂.coeff 0 2 = ⟨⟨![62, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 35, 103, 45, 103, 99, 0]⟩, ⟨![69, 31, 82, 49, 101, 67, 13]⟩⟩ := by
  rw [y₂02_formula, x₂11_checked, x₂02_checked, jacobian01_113]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  ext i <;> fin_cases i <;> decide +kernel

noncomputable def q₂ : Shape A := q₁+shapeTerm D 2 z₂+shapeTerm D 0 x₂+shapeTerm D 1 y₂

theorem q₂_eq : particularStep 1 E q₁ D κ τ ν c P = q₂ := by
  have hhalf : (((↑(1 : ℕ) : ZMod 113)+1)⁻¹) = 1/2 := by norm_num [one_div]
  simp only [particularStep, q₂, z₂, x₂, y₂, hhalf]

private theorem binormal₂_coeff (i j : ℕ) :
    (q₂.shape 1).coeff i j = (q₁.shape 1).coeff i j+y₂.coeff i j := by
  have h₀ (p : Coefficients A) : (shapeTerm D 0 p).shape 1 = 0 := by
    simp [shapeTerm, show (1 : Fin 3) ≠ 0 by decide]
  have h₁ (p : Coefficients A) : (shapeTerm D 1 p).shape 1 = p := by simp [shapeTerm]
  have h₂ (p : Coefficients A) : (shapeTerm D 2 p).shape 1 = 0 := by
    simp [shapeTerm, show (1 : Fin 3) ≠ 2 by decide]
  simp only [q₂, add_shape_apply, h₀, h₁, h₂, add_coeff_apply, zero_coeff_apply, add_zero]

/-- The actual degree-two binormal particular solution in the cubic factor quotient. -/
theorem chartSeven_factorBinormalDegreeTwo113 :
    let z := (particularStep 1 E q₁ D κ τ ν c P).shape 1
    z.coeff 2 0 = 0 ∧
    z.coeff 1 1 = ⟨⟨![33, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 43, 68, 110, 96, 0, 71]⟩, ⟨![97, 78, 4, 51, 26, 95, 38]⟩⟩ ∧
    z.coeff 0 2 = ⟨⟨![62, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 35, 103, 45, 103, 99, 0]⟩, ⟨![69, 31, 82, 49, 101, 67, 13]⟩⟩ := by
  dsimp only
  rw [q₂_eq, binormal₂_coeff, binormal₂_coeff, binormal₂_coeff, y₂20_checked, y₂11_checked, y₂02_checked]
  simp [q₁, leading, cadd, cmul20, cmul11, cmul02, u, v, DiskCoefficientEvaluation.scalar, term]

end

end GarrenBoozer.Generic.ChartSevenModulus113

#print axioms GarrenBoozer.Generic.ChartSevenModulus113.x₂20_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.x₂11_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.x₂02_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.y₂11_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.y₂02_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.q₂_eq
