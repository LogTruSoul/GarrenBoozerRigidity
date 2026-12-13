import GarrenBoozer.Generic.ChartSevenModulus113QuadraticShape

namespace GarrenBoozer.Generic.ChartSevenModulus113

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

theorem z₂_off (i j : ℕ) (h : i+j ≠ 2) : z₂.coeff i j = 0 := by
  simp only [z₂, cache_eq, coeff_mul_scalar, cneg, cadd, u, v, coeff_term_mul, one_mul, homogeneous]
  split_ifs
  all_goals first | omega | simp only [zero_add, neg_zero, zero_mul]

theorem x₂_off (i j : ℕ) (h : i+j ≠ 2) : x₂.coeff i j = 0 := by
  simp [x₂, coeff_mul_scalar, homogeneous, h]

theorem y₂_off (i j : ℕ) (h : i+j ≠ 2) : y₂.coeff i j = 0 := by
  cases j with
  | zero => simp [y₂, DiskCoefficientEvaluation.primitiveV]
  | succ j => simp [y₂, DiskCoefficientEvaluation.primitiveV, coeff_mul_scalar, cneg, homogeneous,
      show i+j ≠ 1 by omega]

noncomputable def F₂ : Coefficients A := cache 1 (q₂.curlRow 2 1 κ τ P.pitch P.covU P.covV)



set_option maxRecDepth 8192 in
theorem pitch00_113 : P.pitch.coeff 0 0 = E 81 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).pitch.coeff 0 0 = 81)

set_option maxRecDepth 8192 in
theorem pitch10_113 : P.pitch.coeff 1 0 = 0 := by
  rw [← mapBaseTargets113, ← E.map_zero]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).pitch.coeff 1 0 = 0)

set_option maxRecDepth 8192 in
theorem pitch01_113 : P.pitch.coeff 0 1 = 0 := by
  rw [← mapBaseTargets113, ← E.map_zero]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).pitch.coeff 0 1 = 0)

set_option maxRecDepth 8192 in
theorem covU11_113 : P.covU.coeff 1 1 = E 112 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covU.coeff 1 1 = 112)

set_option maxRecDepth 8192 in
theorem covU02_113 : P.covU.coeff 0 2 = 0 := by
  rw [← mapBaseTargets113, ← E.map_zero]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covU.coeff 0 2 = 0)

set_option maxRecDepth 8192 in
theorem covV20_113 : P.covV.coeff 2 0 = E 60 := by
  rw [← mapBaseTargets113]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covV.coeff 2 0 = 60)

set_option maxRecDepth 8192 in
theorem covV11_113 : P.covV.coeff 1 1 = 0 := by
  rw [← mapBaseTargets113, ← E.map_zero]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covV.coeff 1 1 = 0)

private theorem F₂01_formula :
    let w := P.pitch.coeff 0 0
    let α₁₀ := D a-τ*b
    let α₀₁ := -τ*c-w*a
    let γ₁₀ := D b+τ*a+w*c
    let γ₀₁ := D c-w*b
    let γ₁₁ := D (y₂.coeff 1 1)+τ*x₂.coeff 1 1+2*w*y₂.coeff 0 2
    let C₁₁ := c*γ₁₁+x₂.coeff 1 1*α₀₁+2*x₂.coeff 0 2*α₁₀+
      y₂.coeff 1 1*γ₀₁+2*y₂.coeff 0 2*γ₁₀-2*z₂.coeff 0 2*κ*a-P.covV.coeff 1 1
    let α₀₂ := D (x₂.coeff 0 2)-τ*y₂.coeff 0 2+κ*z₂.coeff 0 2-w*x₂.coeff 1 1
    let γ₀₂ := D (y₂.coeff 0 2)+τ*x₂.coeff 0 2-w*y₂.coeff 1 1
    let A₀₂ := a*α₀₂+b*γ₀₂+x₂.coeff 1 1*α₀₁+y₂.coeff 1 1*γ₀₁-P.covU.coeff 0 2
    F₂.coeff 0 1 = C₁₁-2*A₀₂ := by
  simp [F₂, q₂, q₁, Shape.curlRow, Shape.rawCovariant, vectorDot, Shape.fieldLine,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients,
    cadd, csub, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    z₂_off, x₂_off, y₂_off, y₂20_checked, pitch10_113, pitch01_113] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem F₂01_checked : F₂.coeff 0 1 = ⟨⟨![6, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 36, 42, 57, 17, 90, 0]⟩, ⟨![12, 103, 52, 98, 51, 56, 30]⟩⟩ := by
  rw [F₂01_formula]
  simp only [z₂02_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, pitch00_113,
    covV11_113, covU02_113]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  ext i <;> fin_cases i <;> decide +kernel

noncomputable def h₂ : A := F₂.coeff 0 1*(a*E ((2*x.w)⁻¹))

set_option maxRecDepth 8192 in
theorem h₂_checked : h₂ = ⟨⟨![31, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 109, 82, 12, 10, 13, 0]⟩, ⟨![4, 2, 19, 78, 53, 27, 53]⟩⟩ := by
  rw [h₂, F₂01_checked]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  ext i <;> fin_cases i <;> decide +kernel

noncomputable def b₀ : A := 2*b*E x.w-D c

private theorem F₂10_formula :
    let w := P.pitch.coeff 0 0
    let α₁₀ := D a-τ*b
    let α₀₁ := -τ*c-w*a
    let γ₁₀ := D b+τ*a+w*c
    let γ₂₀ := τ*x₂.coeff 2 0+w*y₂.coeff 1 1
    let α₁₁ := D (x₂.coeff 1 1)-τ*y₂.coeff 1 1+κ*z₂.coeff 1 1+2*w*(x₂.coeff 0 2-x₂.coeff 2 0)
    let γ₁₁ := D (y₂.coeff 1 1)+τ*x₂.coeff 1 1+2*w*y₂.coeff 0 2
    let C₂₀ := c*γ₂₀+x₂.coeff 1 1*α₁₀+y₂.coeff 1 1*γ₁₀-z₂.coeff 1 1*κ*a-P.covV.coeff 2 0
    let A₁₁ := a*α₁₁+b*γ₁₁+2*x₂.coeff 2 0*α₀₁+x₂.coeff 1 1*α₁₀+
      y₂.coeff 1 1*γ₁₀-z₂.coeff 1 1*κ*a-P.covU.coeff 1 1
    F₂.coeff 1 0 = 2*C₂₀-A₁₁ := by
  simp [F₂, q₂, q₁, Shape.curlRow, Shape.rawCovariant, vectorDot, Shape.fieldLine,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients,
    cadd, csub, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    z₂_off, x₂_off, y₂_off, y₂20_checked, pitch10_113, pitch01_113] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem F₂10_checked : F₂.coeff 1 0 = ⟨⟨![0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 43, 54, 53, 83, 66, 24]⟩, ⟨![89, 41, 24, 5, 70, 96, 60]⟩⟩ := by
  rw [F₂10_formula]
  simp only [z₂11_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked,
    pitch00_113, covU11_113, covV20_113]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked]
  ext i <;> fin_cases i <;> decide +kernel

private theorem rows_zero_of_particular {K U : Type*} [Field K] [CommRing U] (X : CircularParameters K)
    (Y : CircularCompletion K) (ι : K →+* U) (angle : U → U) (curv tors curvInv tilt : U)
    (P : Targets U) (a b c : U) (q₁ q₂ : Shape U)
    (hP : P = targets X Y ι) (ha : a = ι X.eta*curvInv) (hc : c = curv*ι X.eta⁻¹)
    (hb : b = tilt*c) (h₁ : q₁ = leading a b c (angle a) (angle b) (angle c))
    (h₂ : q₂ = particularStep 1 ι q₁ angle curv tors curvInv c P)
    (F : Coefficients U) (h β : U)
    (hF : F = cache 1 (q₂.curlRow 2 1 curv tors P.pitch P.covU P.covV))
    (hh : h = F.coeff 0 1*(a*ι ((2*X.w)⁻¹))) (hβ : β = 2*b*ι X.w-angle c) :
    rows X Y ι angle curv tors curvInv tilt 0 = F.coeff 1 0+2*(c*angle h+β*h) := by
  subst β h F q₂ q₁ b c a P
  rfl

private theorem rows_cubic_zero113 :
    rows x y E D κ τ ν σ 0 = F₂.coeff 1 0+2*(c*D h₂+b₀*h₂) :=
  rows_zero_of_particular x y E D κ τ ν σ P a b c q₁ q₂ rfl rfl rfl rfl rfl q₂_eq.symm
    F₂ h₂ b₀ rfl rfl rfl

set_option maxRecDepth 8192 in
/-- The exact first quadratic response row in the cubic factor quotient. -/
theorem chartSeven_factorQuadraticFirst113 : circularQuadraticCoefficientRows x y S d k t 0 = ⟨![39, 16, 51, 77, 104, 91, 107]⟩ := by
  have hEval : (F₂.coeff 1 0+2*(c*D h₂+b₀*h₂)).quadratic = ⟨![39, 16, 51, 77, 104, 91, 107]⟩ := by
    rw [h₂_checked, F₂10_checked]
    ext i
    fin_cases i <;> decide +kernel
  exact (chartSeven_factorQuadraticRows113_input 0).trans ((congrArg AmplitudeTwo.quadratic rows_cubic_zero113).trans hEval)

end

end GarrenBoozer.Generic.ChartSevenModulus113

#print axioms GarrenBoozer.Generic.ChartSevenModulus113.F₂10_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.F₂01_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.h₂_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.chartSeven_factorQuadraticFirst113
