import GarrenBoozer.Generic.ChartSevenCubicQuadraticNormal73

/-! The degree-two binormal shape of the actual cubic-factor recurrence. -/

namespace GarrenBoozer.Generic
namespace ChartSevenCubic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

theorem x₂00 : x₂.coeff 0 0 = 0 := by
  simp [x₂, cmul00, homogeneous, DiskCoefficientEvaluation.scalar, term]

theorem x₂10 : x₂.coeff 1 0 = 0 := by
  simp [x₂, cmul00, cmul10, homogeneous, DiskCoefficientEvaluation.scalar, term]

theorem x₂01 : x₂.coeff 0 1 = 0 := by
  simp [x₂, cmul00, cmul01, homogeneous, DiskCoefficientEvaluation.scalar, term]

noncomputable def y₂ : Coefficients A :=
  let qX := q₁+shapeTerm D 2 z₂+shapeTerm D 0 x₂
  let invSucc := fun j : ℕ => E (((j : ZMod 73)+1)⁻¹)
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
  have hhalf : (((↑(1 : ℕ) : ZMod 73)+1)⁻¹) = 1/2 := by norm_num [one_div]
  simp [y₂, DiskCoefficientEvaluation.primitiveV, q₁, Shape.rawJacobian, vectorDot, vectorCross, Shape.toroidalTangent,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply,
    mapCoefficients, Pi.single_apply, cadd, csub, cneg, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00,
    homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, z₂00, z₂10, z₂01, x₂00, x₂10, x₂01, hhalf] <;> ring

set_option maxRecDepth 8192 in
private theorem jacobian10_73 : P.jacobian.coeff 1 0 = E 13 := by
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem jacobian01_73 : P.jacobian.coeff 0 1 = 0 := by
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₂11_checked : y₂.coeff 1 1 = ⟨⟨![68,0,0]⟩, ⟨![49,45,45]⟩, ⟨![32,57,45]⟩⟩ := by
  rw [y₂11_formula, x₂20_checked, x₂11_checked, jacobian10_73]
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₂02_checked : y₂.coeff 0 2 = ⟨⟨![3,0,0]⟩, ⟨![33,9,52]⟩, ⟨![57,19,24]⟩⟩ := by
  rw [y₂02_formula, x₂11_checked, x₂02_checked, jacobian01_73]
  ext i <;> fin_cases i <;> decide +kernel

noncomputable def q₂ : Shape A := q₁+shapeTerm D 2 z₂+shapeTerm D 0 x₂+shapeTerm D 1 y₂

theorem q₂_eq : particularStep 1 E q₁ D κ τ ν c P = q₂ := by
  have hhalf : (((↑(1 : ℕ) : ZMod 73)+1)⁻¹) = 1/2 := by norm_num [one_div]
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
theorem chartSeven_cubicBinormalDegreeTwo73 :
    let z := (particularStep 1 E q₁ D κ τ ν c P).shape 1
    z.coeff 2 0 = 0 ∧
    z.coeff 1 1 = ⟨⟨![68,0,0]⟩, ⟨![49,45,45]⟩, ⟨![32,57,45]⟩⟩ ∧
    z.coeff 0 2 = ⟨⟨![3,0,0]⟩, ⟨![33,9,52]⟩, ⟨![57,19,24]⟩⟩ := by
  dsimp only
  rw [q₂_eq, binormal₂_coeff, binormal₂_coeff, binormal₂_coeff, y₂20_checked, y₂11_checked, y₂02_checked]
  simp [q₁, leading, cadd, cmul20, cmul11, cmul02, u, v, DiskCoefficientEvaluation.scalar, term]

end ChartSevenCubic73

export ChartSevenCubic73 (chartSeven_cubicBinormalDegreeTwo73)

end GarrenBoozer.Generic
