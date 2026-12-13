import GarrenBoozer.Generic.ChartSevenCubicFactorBinormalOrderThree73

/-! The third-order covariant curl in the characteristic 73 cubic factor. -/

namespace GarrenBoozer.Generic
namespace ChartSevenCubic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

theorem y₃_off (i j : ℕ) (h : i+j ≠ 3) : y₃.coeff i j = 0 := by
  cases j with
  | zero => simp [y₃, DiskCoefficientEvaluation.primitiveV]
  | succ j => simp [y₃, DiskCoefficientEvaluation.primitiveV, coeff_mul_scalar, cneg, homogeneous,
      show i+j ≠ 2 by omega]

noncomputable def q₃ : Shape A := q₂Plus+shapeTerm D 2 z₃+shapeTerm D 0 x₃+shapeTerm D 1 y₃

theorem q₃_eq : particularStep 2 E q₂Plus D κ τ ν c P = q₃ := by
  have hthird : (((↑(2 : ℕ) : ZMod 73)+1)⁻¹) = 1/3 := by norm_num [one_div]
  simp only [particularStep, q₃, z₃, x₃, y₃, hthird]

noncomputable def F₃ : Coefficients A := cache 2 (q₃.curlRow 3 1 κ τ P.pitch P.covU P.covV)

private noncomputable def shear : A := P.pitch.coeff 2 0
private noncomputable def α₂₁ : A :=
  D (x₃.coeff 2 1)-τ*y₃.coeff 2 1+κ*z₃.coeff 2 1+w*(2*x₃.coeff 1 2-3*x₃.coeff 3 0)-shear*a
private noncomputable def α₁₂ : A :=
  D (x₃.coeff 1 2)-τ*y₃.coeff 1 2+κ*z₃.coeff 1 2+w*(3*x₃.coeff 0 3-2*x₃.coeff 2 1)
private noncomputable def α₀₃ : A :=
  D (x₃.coeff 0 3)-τ*y₃.coeff 0 3+κ*z₃.coeff 0 3-w*x₃.coeff 1 2-shear*a
private noncomputable def γ₃₀ : A := τ*x₃.coeff 3 0+w*y₃.coeff 2 1+shear*c
private noncomputable def γ₂₁ : A := D (y₃.coeff 2 1)+τ*x₃.coeff 2 1+2*w*y₃.coeff 1 2-shear*b
private noncomputable def γ₁₂ : A := D (y₃.coeff 1 2)+τ*x₃.coeff 1 2+w*(3*y₃.coeff 0 3-2*y₃.coeff 2 1)+shear*c
private noncomputable def γ₀₃ : A := D (y₃.coeff 0 3)+τ*x₃.coeff 0 3-w*y₃.coeff 1 2-shear*b

private noncomputable def C₃₀ : A :=
  c*γ₃₀+α₂₀*x₂.coeff 1 1+γ₂₀*y₂.coeff 1 1+δ₂₀*z₂.coeff 1 1+
    α₁₀*x₃.coeff 2 1+γ₁₀*y₃.coeff 2 1+δ₁₀*z₃.coeff 2 1-P.covV.coeff 3 0
private noncomputable def C₂₁ : A :=
  c*γ₂₁+α₂₀*(2*x₂.coeff 0 2)+α₁₁*x₂.coeff 1 1+γ₂₀*(2*y₂.coeff 0 2)+γ₁₁*y₂.coeff 1 1+
    δ₂₀*(2*z₂.coeff 0 2)+δ₁₁*z₂.coeff 1 1+α₁₀*(2*x₃.coeff 1 2)+α₀₁*x₃.coeff 2 1+
    γ₁₀*(2*y₃.coeff 1 2)+γ₀₁*y₃.coeff 2 1+δ₁₀*(2*z₃.coeff 1 2)-P.covV.coeff 2 1
private noncomputable def C₁₂ : A :=
  c*γ₁₂+α₁₁*(2*x₂.coeff 0 2)+α₀₂*x₂.coeff 1 1+γ₁₁*(2*y₂.coeff 0 2)+γ₀₂*y₂.coeff 1 1+
    δ₁₁*(2*z₂.coeff 0 2)+δ₀₂*z₂.coeff 1 1+α₁₀*(3*x₃.coeff 0 3)+α₀₁*(2*x₃.coeff 1 2)+
    γ₁₀*(3*y₃.coeff 0 3)+γ₀₁*(2*y₃.coeff 1 2)+δ₁₀*(3*z₃.coeff 0 3)-P.covV.coeff 1 2

private noncomputable def A₂₁ : A :=
  a*α₂₁+b*γ₂₁+α₂₀*x₂.coeff 1 1+α₁₁*(2*x₂.coeff 2 0)+γ₂₀*y₂.coeff 1 1+γ₁₁*(2*h₂)+
    δ₂₀*z₂.coeff 1 1+δ₁₁*(2*z₂.coeff 2 0)+α₁₀*(2*x₃.coeff 2 1)+α₀₁*(3*x₃.coeff 3 0)+
    γ₁₀*(2*y₃.coeff 2 1)+δ₁₀*(2*z₃.coeff 2 1)-P.covU.coeff 2 1
private noncomputable def A₁₂ : A :=
  a*α₁₂+b*γ₁₂+α₁₁*x₂.coeff 1 1+α₀₂*(2*x₂.coeff 2 0)+γ₁₁*y₂.coeff 1 1+γ₀₂*(2*h₂)+
    δ₁₁*z₂.coeff 1 1+δ₀₂*(2*z₂.coeff 2 0)+α₁₀*x₃.coeff 1 2+α₀₁*(2*x₃.coeff 2 1)+
    γ₁₀*y₃.coeff 1 2+γ₀₁*(2*y₃.coeff 2 1)+δ₁₀*z₃.coeff 1 2-P.covU.coeff 1 2
private noncomputable def A₀₃ : A :=
  a*α₀₃+b*γ₀₃+α₀₂*x₂.coeff 1 1+γ₀₂*y₂.coeff 1 1+δ₀₂*z₂.coeff 1 1+
    α₀₁*x₃.coeff 1 2+γ₀₁*y₃.coeff 1 2-P.covU.coeff 0 3

private theorem pitchCoeff73 (i j : ℕ) (v : ZMod 73)
    (h : (targets x y (RingHom.id _)).pitch.coeff i j = v) :
    P.pitch.coeff i j = E v := by
  rw [← mapBaseTargets73]
  change E ((targets x y (RingHom.id _)).pitch.coeff i j) = E v
  exact congrArg E h

private theorem pitch11_73 : P.pitch.coeff 1 1 = 0 := by
  have h := pitchCoeff73 1 1 0 (by decide +kernel)
  simpa only [map_zero] using h

private theorem pitch02_eq_shear : P.pitch.coeff 0 2 = shear := by
  have h₀ := pitchCoeff73 2 0 16 (by decide +kernel)
  have h₂ := pitchCoeff73 0 2 16 (by decide +kernel)
  exact h₂.trans h₀.symm

private theorem F₃_formulas :
    F₃.coeff 2 0 = 3*C₃₀-A₂₁ ∧ F₃.coeff 1 1 = 2*C₂₁-2*A₁₂ ∧ F₃.coeff 0 2 = C₁₂-3*A₀₃ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [F₃, q₃, q₂Plus, q₂, leading_term_shape, Shape.curlRow, Shape.rawCovariant, vectorDot, Shape.fieldLine,
      Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply,
      mapCoefficients, cadd, csub, czero, coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, cmul20,
      cmul11, cmul02, cmul10, cmul01, cmul00, homogeneous, derivative, u, v,
      DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      z₂_off, x₂_off, y₂_off, z₃_off, x₃_off, y₃_off, y₂20_checked, y₃30_zero, pitch10_73, pitch01_73,
      pitch11_73, pitch02_eq_shear, shear,
      w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
      α₂₁, α₁₂, α₀₃, γ₃₀, γ₂₁, γ₁₂, γ₀₃, C₃₀, C₂₁, C₁₂, A₂₁, A₁₂, A₀₃] <;> ring

private theorem shear_73 : shear = E 16 := pitchCoeff73 2 0 16 (by decide +kernel)

private theorem covUCoeff73 (i j : ℕ) (v : ZMod 73)
    (h : (targets x y (RingHom.id _)).covU.coeff i j = v) :
    P.covU.coeff i j = E v := by
  rw [← mapBaseTargets73]
  change E ((targets x y (RingHom.id _)).covU.coeff i j) = E v
  exact congrArg E h

private theorem covVCoeff73 (i j : ℕ) (v : ZMod 73)
    (h : (targets x y (RingHom.id _)).covV.coeff i j = v) :
    P.covV.coeff i j = E v := by
  rw [← mapBaseTargets73]
  change E ((targets x y (RingHom.id _)).covV.coeff i j) = E v
  exact congrArg E h

set_option maxRecDepth 8192 in
private theorem covU21_73 : P.covU.coeff 2 1 = E 32 := covUCoeff73 2 1 32 (by decide +kernel)
set_option maxRecDepth 8192 in
private theorem covU12_73 : P.covU.coeff 1 2 = E 29 := covUCoeff73 1 2 29 (by decide +kernel)
set_option maxRecDepth 8192 in
private theorem covU03_73 : P.covU.coeff 0 3 = E 18 := covUCoeff73 0 3 18 (by decide +kernel)
set_option maxRecDepth 8192 in
private theorem covV30_73 : P.covV.coeff 3 0 = E 16 := covVCoeff73 3 0 16 (by decide +kernel)
set_option maxRecDepth 8192 in
private theorem covV21_73 : P.covV.coeff 2 1 = E 44 := covVCoeff73 2 1 44 (by decide +kernel)
set_option maxRecDepth 8192 in
private theorem covV12_73 : P.covV.coeff 1 2 = E 30 := covVCoeff73 1 2 30 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem F₃20_checked : F₃.coeff 2 0 = ⟨⟨![0, 0, 0]⟩, ⟨![44, 27, 48]⟩, ⟨![25, 43, 60]⟩⟩ := by
  rw [F₃_formulas.1]
  simp only [C₃₀, C₂₁, C₁₂, A₂₁, A₁₂, A₀₃, α₂₁, α₁₂, α₀₃, γ₃₀, γ₂₁, γ₁₂, γ₀₃,
    α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂, w, shear_73,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked, y₃21_checked, y₃12_checked, y₃03_checked,
    covU21_73, covU12_73, covU03_73, covV30_73, covV21_73, covV12_73]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem F₃11_checked : F₃.coeff 1 1 = ⟨⟨![60, 0, 0]⟩, ⟨![63, 6, 2]⟩, ⟨![39, 29, 52]⟩⟩ := by
  rw [F₃_formulas.2.1]
  simp only [C₃₀, C₂₁, C₁₂, A₂₁, A₁₂, A₀₃, α₂₁, α₁₂, α₀₃, γ₃₀, γ₂₁, γ₁₂, γ₀₃,
    α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂, w, shear_73,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked, y₃21_checked, y₃12_checked, y₃03_checked,
    covU21_73, covU12_73, covU03_73, covV30_73, covV21_73, covV12_73]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem F₃02_checked : F₃.coeff 0 2 = ⟨⟨![0, 0, 0]⟩, ⟨![54, 62, 53]⟩, ⟨![12, 20, 4]⟩⟩ := by
  rw [F₃_formulas.2.2]
  simp only [C₃₀, C₂₁, C₁₂, A₂₁, A₁₂, A₀₃, α₂₁, α₁₂, α₀₃, γ₃₀, γ₂₁, γ₁₂, γ₀₃,
    α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂, w, shear_73,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked, y₃21_checked, y₃12_checked, y₃03_checked,
    covU21_73, covU12_73, covU03_73, covV30_73, covV21_73, covV12_73]
  ext k <;> fin_cases k <;> decide +kernel

end ChartSevenCubic73
end GarrenBoozer.Generic
