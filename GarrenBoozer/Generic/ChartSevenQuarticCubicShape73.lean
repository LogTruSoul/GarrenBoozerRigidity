import GarrenBoozer.Generic.ChartSevenQuarticQuadraticCurl73
import GarrenBoozer.Generic.CubicDiskProducts


namespace GarrenBoozer.Generic.ChartSevenQuartic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private theorem scalar_u_square (v : A) :
    DiskCoefficientEvaluation.scalar v * (u^2) = term v 2 0 := by
  have h₁ : (DiskCoefficientEvaluation.scalar (1 : A) * u) = u := by
    apply Coefficients.extensional
    intro i j
    simp [DiskCoefficientEvaluation.scalar, u, coeff_term_mul]
  have h₂ : (u*u : Coefficients A) = term 1 2 0 := by
    apply Coefficients.extensional
    intro i j
    simp only [u, coeff_term_mul]
    by_cases h : 1 ≤ i
    · have hi : i-1=1 ↔ i=2 := by omega
      simp [term, h, hi]
    · have hi : i ≠ 2 := by omega
      simp [term, h, hi]
  change DiskCoefficientEvaluation.scalar v * ((DiskCoefficientEvaluation.scalar 1 * u)*u) = _
  rw [h₁, h₂]
  apply Coefficients.extensional
  intro i j
  simp only [DiskCoefficientEvaluation.scalar, coeff_term_mul, Nat.zero_le, and_self, if_true, Nat.sub_zero]
  simp [term, mul_ite]

private theorem map_term_angle (v : A) : mapCoefficients D (term v 2 0) = term (D v) 2 0 := by
  apply Coefficients.extensional
  intro i j
  simp [mapCoefficients, term, apply_ite D, map_zero]

noncomputable def q₂Plus : Shape A := q₂+shapeTerm D 1 (term h₂ 2 0)

private theorem freeBinormal_zero_eq (h : A) : freeBinormal 0 h (D h) = shapeTerm D 1 (term h 2 0) := by
  simp only [freeBinormal, shapeTerm, show (0 : ℕ)+2 = 2 by decide, scalar_u_square, map_term_angle]
  congr <;> funext i <;> fin_cases i <;> rfl

theorem q₂Plus_eq : q₂+freeBinormal 0 h₂ (D h₂) = q₂Plus :=
  congrArg (q₂ + ·) (freeBinormal_zero_eq h₂)

private theorem scalar_mul_u (v : A) : DiskCoefficientEvaluation.scalar v*u = term v 1 0 := by
  apply Coefficients.extensional
  intro i j
  simp only [DiskCoefficientEvaluation.scalar, u, coeff_term_mul, Nat.zero_le, and_self, if_true, Nat.sub_zero]
  simp [term, mul_ite]

private theorem scalar_mul_v (u : A) : DiskCoefficientEvaluation.scalar u*v = term u 0 1 := by
  apply Coefficients.extensional
  intro i j
  simp only [DiskCoefficientEvaluation.scalar, v, coeff_term_mul, Nat.zero_le, and_self, if_true, Nat.sub_zero]
  simp [term, mul_ite]

theorem leading_term_shape : q₁ =
    ⟨![term a 1 0, term b 1 0+term c 0 1, 0], ![term (D a) 1 0, term (D b) 1 0+term (D c) 0 1, 0]⟩ := by
  simp [q₁, leading, scalar_mul_u, scalar_mul_v]

noncomputable def z₃ : Coefficients A :=
  let U := homogeneous 2 (q₂Plus.rawCovariant 1 κ τ P.pitch P.covU 0)
  let V := homogeneous 2 (q₂Plus.rawCovariant 1 κ τ P.pitch P.covV 1)
  cache 3 (-(u*U+v*V)*DiskCoefficientEvaluation.scalar (E (1/3)))

theorem mapBaseTargets73 : (targets x y (RingHom.id _)).map E = P := by
  simpa only [P, RingHom.comp_id] using targets_map x y (RingHom.id _) E

set_option maxRecDepth 8192 in
private theorem covU20_73 : P.covU.coeff 2 0 = 0 := by
  rw [← mapBaseTargets73]
  change E ((targets x y (RingHom.id _)).covU.coeff 2 0) = 0
  rw [show (targets x y (RingHom.id _)).covU.coeff 2 0 = 0 by decide +kernel, map_zero]

set_option maxRecDepth 8192 in
private theorem covV02_73 : P.covV.coeff 0 2 = E 71 := by
  rw [← mapBaseTargets73]
  change E ((targets x y (RingHom.id _)).covV.coeff 0 2) = E 71
  exact congrArg E (by decide +kernel)

noncomputable def w : A := P.pitch.coeff 0 0
noncomputable def α₁₀ : A := D a-τ*b
noncomputable def α₀₁ : A := -τ*c-w*a
noncomputable def γ₁₀ : A := D b+τ*a+w*c
noncomputable def γ₀₁ : A := D c-w*b
noncomputable def δ₁₀ : A := -(κ*a)

noncomputable def α₂₀ : A := D (x₂.coeff 2 0)-τ*h₂+κ*z₂.coeff 2 0+w*x₂.coeff 1 1
noncomputable def α₁₁ : A := D (x₂.coeff 1 1)-τ*y₂.coeff 1 1+κ*z₂.coeff 1 1+2*w*(x₂.coeff 0 2-x₂.coeff 2 0)
noncomputable def α₀₂ : A := D (x₂.coeff 0 2)-τ*y₂.coeff 0 2+κ*z₂.coeff 0 2-w*x₂.coeff 1 1
noncomputable def γ₂₀ : A := D h₂+τ*x₂.coeff 2 0+w*y₂.coeff 1 1
noncomputable def γ₁₁ : A := D (y₂.coeff 1 1)+τ*x₂.coeff 1 1+2*w*(y₂.coeff 0 2-h₂)
noncomputable def γ₀₂ : A := D (y₂.coeff 0 2)+τ*x₂.coeff 0 2-w*y₂.coeff 1 1

private noncomputable def A₂₀ : A :=
  a*α₂₀+b*γ₂₀+2*x₂.coeff 2 0*α₁₀+2*h₂*γ₁₀+2*z₂.coeff 2 0*δ₁₀-P.covU.coeff 2 0
private noncomputable def A₁₁ : A :=
  a*α₁₁+b*γ₁₁+2*x₂.coeff 2 0*α₀₁+x₂.coeff 1 1*α₁₀+2*h₂*γ₀₁+y₂.coeff 1 1*γ₁₀+
    z₂.coeff 1 1*δ₁₀-P.covU.coeff 1 1
private noncomputable def A₀₂ : A :=
  a*α₀₂+b*γ₀₂+x₂.coeff 1 1*α₀₁+y₂.coeff 1 1*γ₀₁-P.covU.coeff 0 2
private noncomputable def C₂₀ : A :=
  c*γ₂₀+x₂.coeff 1 1*α₁₀+y₂.coeff 1 1*γ₁₀+z₂.coeff 1 1*δ₁₀-P.covV.coeff 2 0
private noncomputable def C₁₁ : A :=
  c*γ₁₁+x₂.coeff 1 1*α₀₁+2*x₂.coeff 0 2*α₁₀+y₂.coeff 1 1*γ₀₁+2*y₂.coeff 0 2*γ₁₀+
    2*z₂.coeff 0 2*δ₁₀-P.covV.coeff 1 1
private noncomputable def C₀₂ : A :=
  c*γ₀₂+2*x₂.coeff 0 2*α₀₁+2*y₂.coeff 0 2*γ₀₁-P.covV.coeff 0 2

private theorem z₃_formulas :
    z₃.coeff 3 0 = -A₂₀*E (1/3) ∧
    z₃.coeff 2 1 = -(A₁₁+C₂₀)*E (1/3) ∧
    z₃.coeff 1 2 = -(A₀₂+C₁₁)*E (1/3) ∧
    z₃.coeff 0 3 = -C₀₂*E (1/3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [z₃, cache_eq, coeff_mul_scalar, cneg, cadd, u, v, coeff_term_mul, one_mul] <;>
    simp [homogeneous, q₂Plus, q₂, leading_term_shape, Shape.rawCovariant, vectorDot, Shape.fieldLine,
      Shape.toroidalChange, Shape.partial, shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients, cadd, csub, czero,
      cmul20, cmul11, cmul02, cmul10, cmul01, cmul00, derivative, u, v,
      DiskCoefficientEvaluation.scalar, coeff_mul_scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, z₂_off, x₂_off, y₂_off, y₂20_checked, pitch10_73, pitch01_73,
      A₂₀, A₁₁, A₀₂, C₂₀, C₁₁, C₀₂, w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀,
      α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₃30_checked : z₃.coeff 3 0 = ⟨⟨![7, 0, 0, 0]⟩, ⟨![21, 4, 15, 0]⟩, ⟨![45, 45, 62, 39]⟩⟩ := by
  rw [z₃_formulas.1]
  simp only [A₂₀, A₁₁, A₀₂, C₂₀, C₁₁, C₀₂, w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀,
    α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, z₂20_checked, z₂11_checked, z₂02_checked,
    x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    pitch00_73, covU20_73, covU11_73, covU02_73, covV20_73, covV11_73, covV02_73]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₃21_checked : z₃.coeff 2 1 = ⟨⟨![54, 0, 0, 0]⟩, ⟨![17, 0, 10, 32]⟩, ⟨![2, 7, 51, 9]⟩⟩ := by
  rw [z₃_formulas.2.1]
  simp only [A₂₀, A₁₁, A₀₂, C₂₀, C₁₁, C₀₂, w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀,
    α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, z₂20_checked, z₂11_checked, z₂02_checked,
    x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    pitch00_73, covU20_73, covU11_73, covU02_73, covV20_73, covV11_73, covV02_73]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₃12_checked : z₃.coeff 1 2 = ⟨⟨![3, 0, 0, 0]⟩, ⟨![32, 50, 8, 5]⟩, ⟨![39, 37, 41, 34]⟩⟩ := by
  rw [z₃_formulas.2.2.1]
  simp only [A₂₀, A₁₁, A₀₂, C₂₀, C₁₁, C₀₂, w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀,
    α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, z₂20_checked, z₂11_checked, z₂02_checked,
    x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    pitch00_73, covU20_73, covU11_73, covU02_73, covV20_73, covV11_73, covV02_73]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₃03_checked : z₃.coeff 0 3 = ⟨⟨![22, 0, 0, 0]⟩, ⟨![46, 46, 65, 25]⟩, ⟨![44, 47, 4, 10]⟩⟩ := by
  rw [z₃_formulas.2.2.2]
  simp only [A₂₀, A₁₁, A₀₂, C₂₀, C₁₁, C₀₂, w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀,
    α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, z₂20_checked, z₂11_checked, z₂02_checked,
    x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    pitch00_73, covU20_73, covU11_73, covU02_73, covV20_73, covV11_73, covV02_73]
  ext k <;> fin_cases k <;> decide +kernel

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
theorem x₃30_checked : x₃.coeff 3 0 = ⟨⟨![17, 0, 0, 0]⟩, ⟨![5, 16, 10, 22]⟩, ⟨![46, 61, 65, 39]⟩⟩ := by
  have hTarget := metricCoeff73 3 0 67 (by decide +kernel)
  rw [x₃_formulas.1, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃21_checked : x₃.coeff 2 1 = ⟨⟨![6, 0, 0, 0]⟩, ⟨![20, 7, 12, 71]⟩, ⟨![34, 49, 31, 39]⟩⟩ := by
  have hTarget := metricCoeff73 2 1 62 (by decide +kernel)
  rw [x₃_formulas.2.1, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃12_checked : x₃.coeff 1 2 = ⟨⟨![15, 0, 0, 0]⟩, ⟨![71, 64, 7, 16]⟩, ⟨![19, 20, 4, 58]⟩⟩ := by
  have hTarget := metricCoeff73 1 2 70 (by decide +kernel)
  rw [x₃_formulas.2.2.1, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₃03_checked : x₃.coeff 0 3 = ⟨⟨![12, 0, 0, 0]⟩, ⟨![68, 13, 43, 58]⟩, ⟨![52, 44, 18, 7]⟩⟩ := by
  have hTarget := metricCoeff73 0 3 69 (by decide +kernel)
  rw [x₃_formulas.2.2.2, hTarget]
  simp only [w, α₁₀, α₀₁, γ₁₀, γ₀₁, δ₁₀, α₂₀, α₁₁, α₀₂, γ₂₀, γ₁₁, γ₀₂, δ₂₀, δ₁₁, δ₀₂,
    z₂20_checked, z₂11_checked, z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked,
    y₂02_checked, h₂_checked, pitch00_73, z₃30_checked, z₃21_checked, z₃12_checked, z₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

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
theorem y₃21_checked : y₃.coeff 2 1 = ⟨⟨![66, 0, 0, 0]⟩, ⟨![19, 23, 48, 30]⟩, ⟨![62, 68, 65, 72]⟩⟩ := by
  have hTarget := jacobianCoeff73 2 0 5 (by decide +kernel)
  rw [y₃_formulas.1]
  simp only [J₂₀, J₁₁, J₀₂, hTarget, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
    crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀, z₂20_checked, z₂11_checked,
    z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₃12_checked : y₃.coeff 1 2 = ⟨⟨![8, 0, 0, 0]⟩, ⟨![59, 25, 55, 54]⟩, ⟨![57, 58, 23, 72]⟩⟩ := by
  have hTarget := jacobianCoeff73 1 1 69 (by decide +kernel)
  rw [y₃_formulas.2.1]
  simp only [J₂₀, J₁₁, J₀₂, hTarget, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
    crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀, z₂20_checked, z₂11_checked,
    z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem y₃03_checked : y₃.coeff 0 3 = ⟨⟨![49, 0, 0, 0]⟩, ⟨![19, 14, 55, 39]⟩, ⟨![38, 41, 66, 53]⟩⟩ := by
  have hTarget := jacobianCoeff73 0 2 18 (by decide +kernel)
  rw [y₃_formulas.2.2]
  simp only [J₂₀, J₁₁, J₀₂, hTarget, toroidalX₁₀, toroidalX₀₁, toroidalY₁₀, toroidalY₀₁,
    crossX₁₀, crossX₀₁, crossY₁₀, crossY₀₁, crossZ₁₀, crossZ₀₁, δ₁₀, z₂20_checked, z₂11_checked,
    z₂02_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, h₂_checked,
    x₃30_checked, x₃21_checked, x₃12_checked, x₃03_checked]
  ext k <;> fin_cases k <;> decide +kernel

end GarrenBoozer.Generic.ChartSevenQuartic73
