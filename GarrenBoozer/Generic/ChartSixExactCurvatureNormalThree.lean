import GarrenBoozer.Generic.ChartSixExactCurvatureTangentThree

namespace GarrenBoozer.Generic.ChartSixExactCurvature

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

theorem z₃_off (i j : ℕ) (h : i+j ≠ 3) : z₃.coeff i j = 0 := by
  simp only [z₃, cache_eq, coeff_mul_scalar, cneg, cadd, u, v, coeff_term_mul, one_mul, homogeneous]
  split_ifs
  all_goals first | omega | simp only [zero_add, neg_zero, zero_mul]

noncomputable def x₃ : Coefficients A :=
  let qZ := q₂Plus+shapeTerm D 2 z₃
  cache 3 (homogeneous 3 (qZ.rawMetric 1 κ τ P.pitch P.metric)*DiskCoefficientEvaluation.scalar (E (qScalar (1/2))*ν))

noncomputable def δ₂₀ : A := D (z₂.coeff 2 0)-κ*x₂.coeff 2 0+w*z₂.coeff 1 1
noncomputable def δ₁₁ : A := D (z₂.coeff 1 1)-κ*x₂.coeff 1 1+2*w*(z₂.coeff 0 2-z₂.coeff 2 0)
noncomputable def δ₀₂ : A := D (z₂.coeff 0 2)-κ*x₂.coeff 0 2-w*z₂.coeff 1 1





private theorem x₃_formulas :
    x₃.coeff 3 0 = (2*(α₁₀*α₂₀+γ₁₀*γ₂₀+δ₁₀*δ₂₀+D (z₃.coeff 3 0)+w*z₃.coeff 2 1)-
      P.metric.coeff 3 0)*(E (qScalar (1/2))*ν) ∧
    x₃.coeff 2 1 = (2*(α₁₀*α₁₁+α₀₁*α₂₀+γ₁₀*γ₁₁+γ₀₁*γ₂₀+δ₁₀*δ₁₁+
      D (z₃.coeff 2 1)+w*(2*z₃.coeff 1 2-3*z₃.coeff 3 0))-P.metric.coeff 2 1)*(E (qScalar (1/2))*ν) ∧
    x₃.coeff 1 2 = (2*(α₁₀*α₀₂+α₀₁*α₁₁+γ₁₀*γ₀₂+γ₀₁*γ₁₁+δ₁₀*δ₀₂+
      D (z₃.coeff 1 2)+w*(3*z₃.coeff 0 3-2*z₃.coeff 2 1))-P.metric.coeff 1 2)*(E (qScalar (1/2))*ν) ∧
    x₃.coeff 0 3 = (2*(α₀₁*α₀₂+γ₀₁*γ₀₂+D (z₃.coeff 0 3)-w*z₃.coeff 1 2)-
      P.metric.coeff 0 3)*(E (qScalar (1/2))*ν) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [x₃, q₂Plus, q₂, leading_term_shape, Shape.rawMetric, vectorDot, Shape.fieldLine, Shape.toroidalChange,
      Shape.partial, shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients, cadd, csub, czero,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00,
      homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, coeff_mul_scalar, term, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, z₂_off, x₂_off, y₂_off, z₃_off, y₂20_checked, pitch10_73, pitch01_73,
      w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃30_checked : x₃.coeff 3 0 = ⟨S ⟨![124058164176439073054024806445329/232868356376861406810131712000000, 816269666287855554419100781/880076932641199572222720000, -12040917554973447211625/19158137309196181164032, 134657239746093750/4677279616502973917]⟩, ⟨![⟨![-150737751073039388348571470123047/33266908053837343830018816000000, -1884392029522743816673692781/880076932641199572222720000, 12040917554973447211625/19158137309196181164032, -134657239746093750/4677279616502973917]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  have hTarget := target_metric_30
  rw [x₃_formulas.1, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;> apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃21_checked : x₃.coeff 2 1 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![300909484133/52477456500, -517707/396655, 0, 0]⟩]⟩⟩ := by
  have hTarget := target_metric_21
  rw [x₃_formulas.2.1, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;> apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃12_checked : x₃.coeff 1 2 = ⟨S ⟨![-9819051903514216699203931957790039/1164341781884307034050658560000000, -15032957223922644781322419657/1466794887735332620371200000, -189713977326261807711245/19158137309196181164032, -9476240601269531250/4677279616502973917]⟩, ⟨![⟨![-4678781520546411625875622044129961/1164341781884307034050658560000000, 2395592132573364045279659951/209542126819333231481600000, 189713977326261807711245/19158137309196181164032, 9476240601269531250/4677279616502973917]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  have hTarget := target_metric_12
  rw [x₃_formulas.2.2.1, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;> apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃03_checked : x₃.coeff 0 3 = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![19071176837/26238728250, -370845/4442536, 0, 0]⟩]⟩⟩ := by
  have hTarget := target_metric_03
  rw [x₃_formulas.2.2.2, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  apply TrivSqZeroExt.ext <;> apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

end

end GarrenBoozer.Generic.ChartSixExactCurvature
