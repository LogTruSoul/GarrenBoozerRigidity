import GarrenBoozer.Generic.ChartSevenCubicFactorTangentOrderThree73
import GarrenBoozer.Generic.ChartSevenTargetsOrderThree73
import GarrenBoozer.Generic.CubicDiskProducts

/-! The third-order normal coefficients in the characteristic 73 cubic factor. -/

namespace GarrenBoozer.Generic
namespace ChartSevenCubic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

theorem z₃_off (i j : ℕ) (h : i+j ≠ 3) : z₃.coeff i j = 0 := by
  simp only [z₃, cache_eq, coeff_mul_scalar, cneg, cadd, u, v, coeff_term_mul, one_mul, homogeneous]
  split_ifs
  all_goals first | omega | simp only [zero_add, neg_zero, zero_mul]

noncomputable def x₃ : Coefficients A :=
  let qZ := q₂Plus+shapeTerm D 2 z₃
  cache 3 (homogeneous 3 (qZ.rawMetric 1 κ τ P.pitch P.metric)*DiskCoefficientEvaluation.scalar (E (1/2)*ν))

noncomputable def δ₂₀ : A := D (z₂.coeff 2 0)-κ*x₂.coeff 2 0+w*z₂.coeff 1 1
noncomputable def δ₁₁ : A := D (z₂.coeff 1 1)-κ*x₂.coeff 1 1+2*w*(z₂.coeff 0 2-z₂.coeff 2 0)
noncomputable def δ₀₂ : A := D (z₂.coeff 0 2)-κ*x₂.coeff 0 2-w*z₂.coeff 1 1

theorem mapBaseTargets73 : (targets x y (RingHom.id _)).map E = P := by
  simpa only [P, RingHom.comp_id] using targets_map x y (RingHom.id _) E

private theorem metricCoeff73 (i j : ℕ) (v : ZMod 73)
    (h : (targets x y (RingHom.id _)).metric.coeff i j = v) :
    P.metric.coeff i j = E v := by
  rw [← mapBaseTargets73]
  change E ((targets x y (RingHom.id _)).metric.coeff i j) = E v
  exact congrArg E h

private theorem x₃_formulas :
    x₃.coeff 3 0 = (2*(α₁₀*α₂₀+γ₁₀*γ₂₀+δ₁₀*δ₂₀+D (z₃.coeff 3 0)+w*z₃.coeff 2 1)-
      P.metric.coeff 3 0)*(E (1/2)*ν) ∧
    x₃.coeff 2 1 = (2*(α₁₀*α₁₁+α₀₁*α₂₀+γ₁₀*γ₁₁+γ₀₁*γ₂₀+δ₁₀*δ₁₁+
      D (z₃.coeff 2 1)+w*(2*z₃.coeff 1 2-3*z₃.coeff 3 0))-P.metric.coeff 2 1)*(E (1/2)*ν) ∧
    x₃.coeff 1 2 = (2*(α₁₀*α₀₂+α₀₁*α₁₁+γ₁₀*γ₀₂+γ₀₁*γ₁₁+δ₁₀*δ₀₂+
      D (z₃.coeff 1 2)+w*(3*z₃.coeff 0 3-2*z₃.coeff 2 1))-P.metric.coeff 1 2)*(E (1/2)*ν) ∧
    x₃.coeff 0 3 = (2*(α₀₁*α₀₂+γ₀₁*γ₀₂+D (z₃.coeff 0 3)-w*z₃.coeff 1 2)-
      P.metric.coeff 0 3)*(E (1/2)*ν) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [x₃, q₂Plus, q₂, leading_term_shape, Shape.rawMetric, vectorDot, Shape.fieldLine, Shape.toroidalChange,
      Shape.partial, shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients, cadd, csub, czero,
      coeff_mul30, coeff_mul21, coeff_mul12, coeff_mul03, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00,
      homogeneous, derivative, u, v, DiskCoefficientEvaluation.scalar, coeff_mul_scalar, term, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, z₂_off, x₂_off, y₂_off, z₃_off, y₂20_checked, pitch10_73, pitch01_73,
      w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃30_checked : x₃.coeff 3 0 = ⟨⟨![17, 0, 0]⟩, ⟨![38, 39, 38]⟩, ⟨![36, 23, 10]⟩⟩ := by
  have hTarget := metricCoeff73 3 0 67 (by decide +kernel)
  rw [x₃_formulas.1, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃21_checked : x₃.coeff 2 1 = ⟨⟨![6, 0, 0]⟩, ⟨![64, 5, 30]⟩, ⟨![25, 68, 27]⟩⟩ := by
  have hTarget := metricCoeff73 2 1 62 (by decide +kernel)
  rw [x₃_formulas.2.1, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃12_checked : x₃.coeff 1 2 = ⟨⟨![15, 0, 0]⟩, ⟨![69, 29, 13]⟩, ⟨![4, 33, 17]⟩⟩ := by
  have hTarget := metricCoeff73 1 2 70 (by decide +kernel)
  rw [x₃_formulas.2.2.1, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃03_checked : x₃.coeff 0 3 = ⟨⟨![12, 0, 0]⟩, ⟨![41, 44, 60]⟩, ⟨![59, 20, 62]⟩⟩ := by
  have hTarget := metricCoeff73 0 3 69 (by decide +kernel)
  rw [x₃_formulas.2.2.2, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

end ChartSevenCubic73
end GarrenBoozer.Generic
