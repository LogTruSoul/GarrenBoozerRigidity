import GarrenBoozer.Generic.LinearMinorPole

/-! The algebraic conversion from the leading entries of the circular linear
symbol to the leading coefficients of its two signed minors. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem frequencyCoeff_single (a : K) (i j : ℤ) :
    (C a*T i : LaurentPolynomial K).coeff j = if j = i then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

private theorem LaurentRange.remove_top {lo hi : ℤ} {p : LaurentPolynomial K}
    (hp : LaurentRange lo hi p) :
    LaurentRange lo (hi-1) (p-C (p.coeff hi)*T hi) := by
  intro j hj
  by_contra h
  apply Finsupp.mem_support_iff.mp hj
  have hn : ¬ (lo ≤ j ∧ j ≤ hi-1) := h
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, frequencyCoeff_single]
  by_cases he : j = hi
  · simp [he]
  · have ho : j < lo ∨ hi < j := by omega
    rw [hp.coeff_zero _ ho, ite_eq_right he, sub_self]

theorem LaurentRange.nextTop_mul {l₁ h₁ l₂ h₂ : ℤ} {p q : LaurentPolynomial K}
    (hp : LaurentRange l₁ h₁ p) (hq : LaurentRange l₂ h₂ q) :
    (p*q).coeff (h₁+h₂-1) = p.coeff h₁*q.coeff (h₂-1)+p.coeff (h₁-1)*q.coeff h₂ := by
  let S := C (p.coeff h₁)*T h₁
  have he : p*q = (p-S)*q+S*q := by ring
  have hh := hp.remove_top.top_mul hq
  change ((p-S)*q).coeff (h₁-1+h₂) = (p-S).coeff (h₁-1)*q.coeff h₂ at hh
  have h₀ : (p-S).coeff (h₁-1) = p.coeff (h₁-1) := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    simp [S, frequencyCoeff_single, show h₁-1 ≠ h₁ by omega]
  rw [he,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,show h₁+h₂-1 = h₁-1+h₂ by omega,hh,h₀]
  dsimp only [S]
  rw [laurentCoeff_monomial_mul, show h₁-1+h₂-h₁ = h₂-1 by omega, add_comm]

/-- Leading scalar identities for the signed minors. The hypotheses explicitly
give the projected linear row bounds and coefficients needed from the recurrence. -/
theorem circularSignedLinearMinors_leading_of_entries (x : CircularParameters K) (y : CircularCompletion K)
    (h : x.Regular)
    (hK : ∀ j, LaurentRange (-1) (![2,4,4] j) (circularLinearFrequencyRows x y 1 1 0 j))
    (hS : ∀ j, LaurentRange (-1) (![2,4,4] j) (circularLinearFrequencyRows x y 1 0 1 j)) :
    let a := x.eta
    let w := x.w
    let s := x.sineTwo
    let K₁ := circularLinearFrequencyRows x y 1 1 0
    let S₁ := circularLinearFrequencyRows x y 1 0 1
    (K₁ 0).coeff 2 = -2*(3*a^4*w^2-3*w^2-1)/(a*w) →
    (S₁ 0).coeff 2 = 4*(a^4-1)/a^3 →
    (K₁ 1).coeff 4 = (42*a^8*w^2-39*a^4*w^2-10*a^4-3*w^2+3)/(3*a^4*w) →
    (S₁ 1).coeff 4 = -2*(a^4-1)*(10*a^4-3)/(3*a^6) →
    (K₁ 2).coeff 4 = (3*a^4*w^2-3*w^2+1)/(3*a^4*w) →
    (S₁ 2).coeff 4 = 2*(a^4-1)/(3*a^6) →
    (K₁ 0).coeff 1 = -24*a*s → (S₁ 0).coeff 1 = 0 →
    (K₁ 2).coeff 3 = -4*s/a^2 → (S₁ 2).coeff 3 = 0 →
    (circularSignedLinearMinor x y 1 1).coeff 6 = 16*w*(a^4-1)^2*(1+a^4)/a^7 ∧
    (circularSignedLinearMinor x y 1 2).coeff 6 = 8*w*(a^4-1)^2/a^7 ∧
    (circularSignedLinearMinor x y 1 2).coeff 5 = 0 := by
  intro a w s K₁ S₁ hA₂ hB₂ hKd₄ hSd₄ hKa₄ hSa₄ hA₁ hB₁ hKa₃ hSa₃
  have ha : a ≠ 0 := (x.regular_pivots h).1
  have hw : w ≠ 0 := (x.regular_pivots h).2.1
  have hK₀ : LaurentRange (-1) 2 (K₁ 0) := hK 0
  have hS₀ : LaurentRange (-1) 2 (S₁ 0) := hS 0
  have hKd : LaurentRange (-1) 4 (K₁ 1) := hK 1
  have hSd : LaurentRange (-1) 4 (S₁ 1) := hS 1
  have hKa : LaurentRange (-1) 4 (K₁ 2) := hK 2
  have hSa : LaurentRange (-1) 4 (S₁ 2) := hS 2
  constructor
  · change (S₁ 0*K₁ 1-K₁ 0*S₁ 1).coeff (2+4) = _
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hS₀.top_mul hKd, hK₀.top_mul hSd,
      hA₂,hB₂,hKd₄,hSd₄]
    field_simp [ha,hw]
    ring
  constructor
  · change (S₁ 0*K₁ 2-K₁ 0*S₁ 2).coeff (2+4) = _
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hS₀.top_mul hKa, hK₀.top_mul hSa,
      hA₂,hB₂,hKa₄,hSa₄]
    field_simp [ha,hw]
    ring
  · change (S₁ 0*K₁ 2-K₁ 0*S₁ 2).coeff (2+4-1) = _
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hS₀.nextTop_mul hKa,
      hK₀.nextTop_mul hSa]
    change (S₁ 0).coeff 2*(K₁ 2).coeff 3+(S₁ 0).coeff 1*(K₁ 2).coeff 4-
      ((K₁ 0).coeff 2*(S₁ 2).coeff 3+(K₁ 0).coeff 1*(S₁ 2).coeff 4) = 0
    rw [hA₂,hB₂,hKa₄,hSa₄,hA₁,hB₁,hKa₃,hSa₃]
    field_simp [ha,hw]
    ring

end

end GarrenBoozer.Generic
