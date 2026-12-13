import GarrenBoozer.Generic.ChartSixExactPhaseSupport
import GarrenBoozer.Generic.ChartSixExactCurvatureBinormalThree

namespace GarrenBoozer.Generic.ChartSixExactCurvature

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

theorem y₃_off (i j : ℕ) (h : i+j ≠ 3) : y₃.coeff i j = 0 := by
  cases j with
  | zero => simp [y₃, DiskCoefficientEvaluation.primitiveV]
  | succ j => simp [y₃, DiskCoefficientEvaluation.primitiveV, invSucc, map_one, coeff_mul_scalar, cneg, homogeneous,
      show i+j ≠ 2 by omega]

noncomputable def q₃ : Shape A := q₂Plus+shapeTerm D 2 z₃+shapeTerm D 0 x₃+shapeTerm D 1 y₃

theorem q₃_eq : particularStepWithConstants 2 q₂Plus D κ τ ν c half invSucc P = q₃ := by
  simp only [particularStepWithConstants, half, q₃, z₃, x₃, y₃, invSucc]

noncomputable def F₃ : Coefficients A := cache 2 (q₃.curlRow 3 1 κ τ P.pitch P.covU P.covV)

noncomputable def shear : A := P.pitch.coeff 2 0
noncomputable def α₂₁ : A :=
  D (x₃.coeff 2 1)-τ*y₃.coeff 2 1+κ*z₃.coeff 2 1+w*(2*x₃.coeff 1 2-3*x₃.coeff 3 0)-shear*a
noncomputable def α₁₂ : A :=
  D (x₃.coeff 1 2)-τ*y₃.coeff 1 2+κ*z₃.coeff 1 2+w*(3*x₃.coeff 0 3-2*x₃.coeff 2 1)
noncomputable def α₀₃ : A :=
  D (x₃.coeff 0 3)-τ*y₃.coeff 0 3+κ*z₃.coeff 0 3-w*x₃.coeff 1 2-shear*a
noncomputable def γ₃₀ : A := τ*x₃.coeff 3 0+w*y₃.coeff 2 1+shear*c
noncomputable def γ₂₁ : A := D (y₃.coeff 2 1)+τ*x₃.coeff 2 1+2*w*y₃.coeff 1 2-shear*b
noncomputable def γ₁₂ : A := D (y₃.coeff 1 2)+τ*x₃.coeff 1 2+w*(3*y₃.coeff 0 3-2*y₃.coeff 2 1)+shear*c
noncomputable def γ₀₃ : A := D (y₃.coeff 0 3)+τ*x₃.coeff 0 3-w*y₃.coeff 1 2-shear*b

noncomputable def C₃₀ : A :=
  c*γ₃₀+α₂₀*x₂.coeff 1 1+γ₂₀*y₂.coeff 1 1+δ₂₀*z₂.coeff 1 1+
    α₁₀*x₃.coeff 2 1+γ₁₀*y₃.coeff 2 1+δ₁₀*z₃.coeff 2 1-P.covV.coeff 3 0
noncomputable def C₂₁ : A :=
  c*γ₂₁+α₂₀*(2*x₂.coeff 0 2)+α₁₁*x₂.coeff 1 1+γ₂₀*(2*y₂.coeff 0 2)+γ₁₁*y₂.coeff 1 1+
    δ₂₀*(2*z₂.coeff 0 2)+δ₁₁*z₂.coeff 1 1+α₁₀*(2*x₃.coeff 1 2)+α₀₁*x₃.coeff 2 1+
    γ₁₀*(2*y₃.coeff 1 2)+γ₀₁*y₃.coeff 2 1+δ₁₀*(2*z₃.coeff 1 2)-P.covV.coeff 2 1
noncomputable def C₁₂ : A :=
  c*γ₁₂+α₁₁*(2*x₂.coeff 0 2)+α₀₂*x₂.coeff 1 1+γ₁₁*(2*y₂.coeff 0 2)+γ₀₂*y₂.coeff 1 1+
    δ₁₁*(2*z₂.coeff 0 2)+δ₀₂*z₂.coeff 1 1+α₁₀*(3*x₃.coeff 0 3)+α₀₁*(2*x₃.coeff 1 2)+
    γ₁₀*(3*y₃.coeff 0 3)+γ₀₁*(2*y₃.coeff 1 2)+δ₁₀*(3*z₃.coeff 0 3)-P.covV.coeff 1 2

noncomputable def A₂₁ : A :=
  a*α₂₁+b*γ₂₁+α₂₀*x₂.coeff 1 1+α₁₁*(2*x₂.coeff 2 0)+γ₂₀*y₂.coeff 1 1+γ₁₁*(2*h₂)+
    δ₂₀*z₂.coeff 1 1+δ₁₁*(2*z₂.coeff 2 0)+α₁₀*(2*x₃.coeff 2 1)+α₀₁*(3*x₃.coeff 3 0)+
    γ₁₀*(2*y₃.coeff 2 1)+δ₁₀*(2*z₃.coeff 2 1)-P.covU.coeff 2 1
noncomputable def A₁₂ : A :=
  a*α₁₂+b*γ₁₂+α₁₁*x₂.coeff 1 1+α₀₂*(2*x₂.coeff 2 0)+γ₁₁*y₂.coeff 1 1+γ₀₂*(2*h₂)+
    δ₁₁*z₂.coeff 1 1+δ₀₂*(2*z₂.coeff 2 0)+α₁₀*x₃.coeff 1 2+α₀₁*(2*x₃.coeff 2 1)+
    γ₁₀*y₃.coeff 1 2+γ₀₁*(2*y₃.coeff 2 1)+δ₁₀*z₃.coeff 1 2-P.covU.coeff 1 2
noncomputable def A₀₃ : A :=
  a*α₀₃+b*γ₀₃+α₀₂*x₂.coeff 1 1+γ₀₂*y₂.coeff 1 1+δ₀₂*z₂.coeff 1 1+
    α₀₁*x₃.coeff 1 2+γ₀₁*y₃.coeff 1 2-P.covU.coeff 0 3



theorem pitch11_73 : P.pitch.coeff 1 1 = 0 :=
  target_pitch_11

theorem pitch02_eq_shear : P.pitch.coeff 0 2 = shear := by
  have h₀ := target_pitch_20
  have h₂ := target_pitch_02
  exact h₂.trans h₀.symm

theorem F₃_formulas :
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

theorem shear_73 : shear = E ⟨![-781313334603113662000098738274987/815039247319014923835460992000000, -5573540100864418155376165343/3080269264244198502779520000, -129270930653344720090125/67053480582186634074112, -678544514648437500/4677279616502973917]⟩ := target_pitch_20





set_option maxRecDepth 8192 in
theorem covU21_73 : P.covU.coeff 2 1 = E ⟨![-18390415091/7139790000, 4474006/2549925, 0, 0]⟩ :=
  target_covU_21
set_option maxRecDepth 8192 in
theorem covU12_73 : P.covU.coeff 1 2 = 0 :=
  target_covU_12
set_option maxRecDepth 8192 in
theorem covU03_73 : P.covU.coeff 0 3 = E ⟨![364666163/475986000, -1200803/1133300, 0, 0]⟩ :=
  target_covU_03
set_option maxRecDepth 8192 in
theorem covV30_73 : P.covV.coeff 3 0 = E ⟨![-385581103/2379930000, -56384/283325, 0, 0]⟩ :=
  target_covV_30
set_option maxRecDepth 8192 in
theorem covV21_73 : P.covV.coeff 2 1 = 0 :=
  target_covV_21
set_option maxRecDepth 8192 in
theorem covV12_73 : P.covV.coeff 1 2 = E ⟨![-5003430169/1427958000, 26673427/10199700, 0, 0]⟩ :=
  target_covV_12

end

end GarrenBoozer.Generic.ChartSixExactCurvature
