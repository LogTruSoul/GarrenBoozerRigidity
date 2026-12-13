import GarrenBoozer.Generic.ChartSevenCubicQuadraticStage73

/-! The degree-two normal shape of the actual cubic-factor recurrence. -/

namespace GarrenBoozer.Generic

namespace ChartSevenCubic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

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
theorem x₂20_checked : x₂.coeff 2 0 = ⟨⟨![48,0,0]⟩, ⟨![3,28,61]⟩, ⟨![52,16,3]⟩⟩ := by
  rw [x₂20_formula, z₂20_checked, z₂11_checked]
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₂11_checked : x₂.coeff 1 1 = ⟨⟨![2,0,0]⟩, ⟨![44,62,39]⟩, ⟨![2,53,64]⟩⟩ := by
  rw [x₂11_formula, z₂11_checked, z₂02_checked, z₂20_checked]
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem x₂02_checked : x₂.coeff 0 2 = ⟨⟨![50,0,0]⟩, ⟨![14,0,50]⟩, ⟨![70,0,30]⟩⟩ := by
  rw [x₂02_formula, z₂02_checked, z₂11_checked]
  ext i <;> fin_cases i <;> decide +kernel


private theorem normal₂_coeff (i j : ℕ) :
    ((particularStep 1 E q₁ D κ τ ν c P).shape 0).coeff i j = (q₁.shape 0).coeff i j+x₂.coeff i j := by
  have h₀ (p : Coefficients A) : (shapeTerm D 0 p).shape 0 = p := by simp [shapeTerm]
  have h₁ (p : Coefficients A) : (shapeTerm D 1 p).shape 0 = 0 := by
    simp [shapeTerm, show (0 : Fin 3) ≠ 1 by decide]
  have h₂ (p : Coefficients A) : (shapeTerm D 2 p).shape 0 = 0 := by
    simp [shapeTerm, show (0 : Fin 3) ≠ 2 by decide]
  have hhalf : (((↑(1 : ℕ) : ZMod 73)+1)⁻¹) = 1/2 := by norm_num [one_div]
  simp only [particularStep, add_shape_apply, h₀, h₁, h₂, add_coeff_apply, zero_coeff_apply,
    add_zero, hhalf, z₂, x₂]

/-- The three degree-two normal coefficients in the actual cubic-factor recurrence. -/
theorem chartSeven_cubicNormalDegreeTwo73 :
    let x₂ := (particularStep 1 E q₁ D κ τ ν c P).shape 0
    x₂.coeff 2 0 = ⟨⟨![48,0,0]⟩, ⟨![3,28,61]⟩, ⟨![52,16,3]⟩⟩ ∧
    x₂.coeff 1 1 = ⟨⟨![2,0,0]⟩, ⟨![44,62,39]⟩, ⟨![2,53,64]⟩⟩ ∧
    x₂.coeff 0 2 = ⟨⟨![50,0,0]⟩, ⟨![14,0,50]⟩, ⟨![70,0,30]⟩⟩ := by
  dsimp only
  rw [normal₂_coeff, normal₂_coeff, normal₂_coeff, x₂20_checked, x₂11_checked, x₂02_checked]
  simp [q₁, leading, cmul20, cmul11, cmul02, u, DiskCoefficientEvaluation.scalar, term]

end ChartSevenCubic73

export ChartSevenCubic73 (chartSeven_cubicNormalDegreeTwo73)

end GarrenBoozer.Generic
