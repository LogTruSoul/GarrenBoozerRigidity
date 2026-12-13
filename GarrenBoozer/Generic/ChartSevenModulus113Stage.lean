import GarrenBoozer.Generic.ChartSevenModulus113Leading

namespace GarrenBoozer.Generic.ChartSevenModulus113

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

noncomputable def z₂ : Coefficients A :=
  let U := homogeneous 1 (q₁.rawCovariant 1 κ τ P.pitch P.covU 0)
  let V := homogeneous 1 (q₁.rawCovariant 1 κ τ P.pitch P.covV 1)
  cache 2 (-(u*U + v*V) * DiskCoefficientEvaluation.scalar (E (1/2)))

theorem cmul00 (p q : Coefficients A) :
    (p*q).coeff 0 0 = p.coeff 0 0*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 1 ×ˢ Finset.range 1, p.coeff r.1 r.2*q.coeff (0-r.1) (0-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem cmul10 (p q : Coefficients A) :
    (p*q).coeff 1 0 = p.coeff 0 0*q.coeff 1 0+p.coeff 1 0*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 2 ×ˢ Finset.range 1, p.coeff r.1 r.2*q.coeff (1-r.1) (0-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem cmul20 (p q : Coefficients A) :
    (p*q).coeff 2 0 = p.coeff 0 0*q.coeff 2 0+p.coeff 1 0*q.coeff 1 0+p.coeff 2 0*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 3 ×ˢ Finset.range 1, p.coeff r.1 r.2*q.coeff (2-r.1) (0-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem cmul01 (p q : Coefficients A) :
    (p*q).coeff 0 1 = p.coeff 0 0*q.coeff 0 1+p.coeff 0 1*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 1 ×ˢ Finset.range 2, p.coeff r.1 r.2*q.coeff (0-r.1) (1-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem cmul02 (p q : Coefficients A) :
    (p*q).coeff 0 2 = p.coeff 0 0*q.coeff 0 2+p.coeff 0 1*q.coeff 0 1+p.coeff 0 2*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 1 ×ˢ Finset.range 3, p.coeff r.1 r.2*q.coeff (0-r.1) (2-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem cmul11 (p q : Coefficients A) :
    (p*q).coeff 1 1 =
      p.coeff 0 0*q.coeff 1 1+p.coeff 0 1*q.coeff 1 0+p.coeff 1 0*q.coeff 0 1+p.coeff 1 1*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 2 ×ˢ Finset.range 2, p.coeff r.1 r.2*q.coeff (1-r.1) (1-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ, add_assoc]

theorem cadd (p q : Coefficients A) (i j : ℕ) :
    (p+q).coeff i j = p.coeff i j+q.coeff i j := rfl

theorem csub (p q : Coefficients A) (i j : ℕ) :
    (p-q).coeff i j = p.coeff i j-q.coeff i j := rfl

theorem cneg (p : Coefficients A) (i j : ℕ) : (-p).coeff i j = -(p.coeff i j) := rfl

theorem czero (i j : ℕ) : (0 : Coefficients A).coeff i j = 0 := by
  change (if i=0 ∧ j=0 then (0 : A) else 0) = 0
  simp

private theorem z₂20_formula :
    z₂.coeff 2 0 = -((D a-τ*b)*a+(D b+τ*a+P.pitch.coeff 0 0*c)*b-P.covU.coeff 1 0)*E (1/2) := by
  simp [z₂, q₁, Shape.rawCovariant, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    cadd, csub, cneg, czero, cmul20, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

private theorem z₂11_formula :
    z₂.coeff 1 1 = -((-τ*c-P.pitch.coeff 0 0*a)*a+(D c-P.pitch.coeff 0 0*b)*b-P.covU.coeff 0 1+
      ((D b+τ*a+P.pitch.coeff 0 0*c)*c-P.covV.coeff 1 0))*E (1/2) := by
  simp [z₂, q₁, Shape.rawCovariant, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    cadd, csub, cneg, czero, cmul11, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    sub_eq_add_neg] <;> ring

private theorem z₂02_formula :
    z₂.coeff 0 2 = -((D c-P.pitch.coeff 0 0*b)*c-P.covV.coeff 0 1)*E (1/2) := by
  simp [z₂, q₁, Shape.rawCovariant, vectorDot, Shape.fieldLine, Shape.toroidalChange, Shape.partial, leading,
    cadd, csub, cneg, czero, cmul02, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    sub_eq_add_neg] <;> ring



set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₂20_checked : z₂.coeff 2 0 = ⟨⟨![0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 14, 59, 84, 0, 27, 0]⟩, ⟨![96, 108, 54, 48, 76, 19, 28]⟩⟩ := by
  rw [z₂20_formula]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked, tangentPitch00, tangentCovU10, tangentCovU01, tangentCovV10, tangentCovV01]
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₂11_checked : z₂.coeff 1 1 = ⟨⟨![69, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 66, 84, 87, 36, 0, 0]⟩, ⟨![67, 99, 45, 32, 37, 4, 6]⟩⟩ := by
  rw [z₂11_formula]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked, tangentPitch00, tangentCovU10, tangentCovU01, tangentCovV10, tangentCovV01]
  ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem z₂02_checked : z₂.coeff 0 2 = ⟨⟨![0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 99, 36, 40, 0, 59, 0]⟩, ⟨![94, 6, 94, 94, 101, 19, 21]⟩⟩ := by
  rw [z₂02_formula]
  try simp only [leading_a_checked, leading_b_checked, leading_c_checked, leading_nu_checked, tangentPitch00, tangentCovU10, tangentCovU01, tangentCovV10, tangentCovV01]
  ext i <;> fin_cases i <;> decide +kernel

theorem add_shape_apply (q r : Shape A) (i : Fin 3) : (q+r).shape i = q.shape i+r.shape i := rfl

theorem add_coeff_apply (p q : Coefficients A) (i j : ℕ) :
    (p+q).coeff i j = p.coeff i j + q.coeff i j := rfl

theorem zero_coeff_apply (i j : ℕ) : (0 : Coefficients A).coeff i j = 0 := by
  change (if i=0 ∧ j=0 then (0 : A) else 0) = 0
  simp

private theorem tangent₂_coeff (i j : ℕ) :
    ((particularStep 1 E q₁ D κ τ ν c P).shape 2).coeff i j = z₂.coeff i j := by
  have h₀ (p : Coefficients A) : (shapeTerm D 0 p).shape 2 = 0 := by
    simp [shapeTerm, show (2 : Fin 3) ≠ 0 by decide]
  have h₁ (p : Coefficients A) : (shapeTerm D 1 p).shape 2 = 0 := by
    simp [shapeTerm, show (2 : Fin 3) ≠ 1 by decide]
  have h₂ (p : Coefficients A) : (shapeTerm D 2 p).shape 2 = p := by simp [shapeTerm]
  have hq : q₁.shape 2 = 0 := by simp [q₁, leading]
  have hhalf : (((↑(1 : ℕ) : ZMod 113)+1)⁻¹) = 1/2 := by norm_num [one_div]
  simp only [particularStep, add_shape_apply, h₀, h₁, h₂, hq, add_coeff_apply, zero_coeff_apply,
    zero_add, add_zero, hhalf, z₂]



/-- The three degree-two tangent coefficients in the actual scalar recurrence. -/
theorem chartSeven_factorTangentDegreeTwo113 :
    let z := (particularStep 1 E q₁ D κ τ ν c P).shape 2
    z.coeff 2 0 = ⟨⟨![0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 14, 59, 84, 0, 27, 0]⟩, ⟨![96, 108, 54, 48, 76, 19, 28]⟩⟩ ∧
    z.coeff 1 1 = ⟨⟨![69, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 66, 84, 87, 36, 0, 0]⟩, ⟨![67, 99, 45, 32, 37, 4, 6]⟩⟩ ∧
    z.coeff 0 2 = ⟨⟨![0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 99, 36, 40, 0, 59, 0]⟩, ⟨![94, 6, 94, 94, 101, 19, 21]⟩⟩ := by
  dsimp only
  rw [tangent₂_coeff, tangent₂_coeff, tangent₂_coeff]
  exact ⟨z₂20_checked, z₂11_checked, z₂02_checked⟩

end

end GarrenBoozer.Generic.ChartSevenModulus113

#print axioms GarrenBoozer.Generic.ChartSevenModulus113.chartSeven_factorQuadraticRows113_input
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.z₂20_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.z₂11_checked
#print axioms GarrenBoozer.Generic.ChartSevenModulus113.z₂02_checked
