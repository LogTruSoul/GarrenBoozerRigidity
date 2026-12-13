import GarrenBoozer.Generic.ChartSevenCubicFactorNormalOrderThree73

/-! The third-order binormal particular solution in the characteristic 73 cubic factor. -/

namespace GarrenBoozer.Generic
namespace ChartSevenCubic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

theorem x₃_off (i j : ℕ) (h : i+j ≠ 3) : x₃.coeff i j = 0 := by
  simp [x₃, coeff_mul_scalar, homogeneous, h]

noncomputable def y₃ : Coefficients A :=
  let qX := q₂Plus+shapeTerm D 2 z₃+shapeTerm D 0 x₃
  let invSucc := fun j : ℕ => E (((j : ZMod 73)+1)⁻¹)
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

private theorem jacobianCoeff73 (i j : ℕ) (v : ZMod 73)
    (h : (targets x y (RingHom.id _)).jacobian.coeff i j = v) :
    P.jacobian.coeff i j = E v := by
  rw [← mapBaseTargets73]
  change E ((targets x y (RingHom.id _)).jacobian.coeff i j) = E v
  exact congrArg E h

private theorem y₃_formulas :
    y₃.coeff 2 1 = -J₂₀*c ∧
    y₃.coeff 1 2 = -J₁₁*c*E (1/2) ∧
    y₃.coeff 0 3 = -J₀₂*c*E (1/3) := by
  have hhalf : (((↑(1 : ℕ) : ZMod 73)+1)⁻¹) = 1/2 := by norm_num [one_div]
  have hthird : (((↑(2 : ℕ) : ZMod 73)+1)⁻¹) = 1/3 := by norm_num [one_div]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [y₃, DiskCoefficientEvaluation.primitiveV, q₂Plus, q₂, leading_term_shape, Shape.rawJacobian,
      vectorDot, vectorCross, Shape.toroidalTangent, Shape.toroidalChange, Shape.partial, shapeTerm, add_shape_apply,
      add_toroidal_apply, mapCoefficients, cadd, csub, cneg, czero, coeff_mul30, coeff_mul21, coeff_mul12,
      coeff_mul03, cmul20, cmul11, cmul02, cmul10, cmul01,
      cmul00, homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, coeff_mul_scalar, term,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, z₂_off, x₂_off, y₂_off, z₃_off, x₃_off,
      y₂20_checked, hhalf, hthird, J₂₀, J₁₁, J₀₂, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
      crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₃21_checked : y₃.coeff 2 1 = ⟨⟨![66, 0, 0]⟩, ⟨![42, 70, 14]⟩, ⟨![15, 48, 24]⟩⟩ := by
  have hTarget := jacobianCoeff73 2 0 5 (by decide +kernel)
  rw [y₃_formulas.1]
  simp only [J₂₀, J₁₁, J₀₂, hTarget, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
    crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀, z₂20_checked, z₂11_checked,
    z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₃12_checked : y₃.coeff 1 2 = ⟨⟨![8, 0, 0]⟩, ⟨![67, 39, 15]⟩, ⟨![42, 61, 38]⟩⟩ := by
  have hTarget := jacobianCoeff73 1 1 69 (by decide +kernel)
  rw [y₃_formulas.2.1]
  simp only [J₂₀, J₁₁, J₀₂, hTarget, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
    crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀, z₂20_checked, z₂11_checked,
    z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₃03_checked : y₃.coeff 0 3 = ⟨⟨![49, 0, 0]⟩, ⟨![54, 22, 3]⟩, ⟨![65, 32, 18]⟩⟩ := by
  have hTarget := jacobianCoeff73 0 2 18 (by decide +kernel)
  rw [y₃_formulas.2.2]
  simp only [J₂₀, J₁₁, J₀₂, hTarget, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
    crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀, z₂20_checked, z₂11_checked,
    z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

end ChartSevenCubic73
end GarrenBoozer.Generic
