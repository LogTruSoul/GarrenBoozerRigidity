import GarrenBoozer.Generic.LinearFrequencyCharts
import GarrenBoozer.Generic.FrequencyQuotientEvaluation
import GarrenBoozer.Generic.LinearFirstRowInterpolation

namespace GarrenBoozer.Generic

open Polynomial LaurentPolynomial FrequencyQuotientCoordinates

variable {K : Type*} [Field K]

/-- The pole-cleared minor follows from the four pole-cleared columns and a
polynomial identity. The common frequency factor is a Laurent unit. -/
theorem signedLinearMinor_cleared_of_polynomial_columns
    (x : CircularParameters K) (y : CircularCompletion K) (s : K) (j : Fin 3)
    (k₀ t₀ kⱼ tⱼ p : K[X])
    (hk₀ : T 1*circularLinearFrequencyRows x y s 1 0 0 = k₀.toLaurent)
    (ht₀ : T 1*circularLinearFrequencyRows x y s 0 1 0 = t₀.toLaurent)
    (hkⱼ : T 1*circularLinearFrequencyRows x y s 1 0 j = kⱼ.toLaurent)
    (htⱼ : T 1*circularLinearFrequencyRows x y s 0 1 j = tⱼ.toLaurent)
    (h : t₀*kⱼ-k₀*tⱼ = X*p) :
    T 1*circularSignedLinearMinor x y s j = p.toLaurent := by
  apply (isUnit_T 1).mul_left_cancel
  calc
    _ = (t₀*kⱼ-k₀*tⱼ).toLaurent := by
      rw [map_sub,map_mul,map_mul,← ht₀,← hkⱼ,← hk₀,← htⱼ]
      unfold circularSignedLinearMinor
      ring
    _ = _ := by rw [h,map_mul,Polynomial.toLaurent_X]

theorem coordinateLaurentEvaluation_eq_of_poleCleared {n : ℕ}
    (a : Fin (n+1) → K) (ha : a 0 ≠ 0) {G : LaurentPolynomial K}
    {p : Polynomial K} {v : FrequencyQuotientCoordinates a}
    (hG : T 1*G = p.toLaurent)
    (hv : frequencyRoot a*v = p.eval₂ (scalarHom a) (frequencyRoot a)) :
    coordinateLaurentEvaluation a ha G = v := by
  let d := frequencyRootUnit a ha
  let y := coordinateLaurentEvaluation a ha G
  have h : d.val*y = d.val*v := by
    rw [show y = d⁻¹.val*p.eval₂ (scalarHom a) d.val from eval₂_eq_of_cleared_frequency _ _ _ _ hG]
    rw [← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
    exact hv.symm
  have h' := congrArg (fun w => d⁻¹.val*w) h
  simpa only [← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul] using h'

theorem evenFrequencyPolynomial_of_cleared_even {G : LaurentPolynomial K} {p : K[X]}
    (h₂ : (2 : K) ≠ 0) (hG : T 1*G = (X*p).toLaurent)
    (hp : p.comp (Polynomial.C (-1)*X) = p) : evenFrequencyPolynomial G = p := by
  have hnum : X*p-(X*p).comp (Polynomial.C (-1)*X) = (Polynomial.C 2*p)*X := by
    rw [mul_comp,X_comp,hp]
    simp only [map_neg,map_one,map_ofNat]
    ring
  have hdiv : ((Polynomial.C 2*p)*X).divX = Polynomial.C 2*p := by
    apply mul_right_cancel₀ X_ne_zero
    have h := divX_mul_X_add ((Polynomial.C 2*p)*X)
    simpa only [coeff_mul_X_zero,map_zero,add_zero] using h
  rw [evenFrequencyPolynomial,clearFrequencyPole,hG,trunc_toLaurent,hnum,hdiv,
    ← mul_assoc,← map_mul,inv_mul_cancel₀ h₂,map_one,one_mul]

theorem lowPolynomial_comp_neg_X {n : ℕ} (a : Fin n → K) (h : ∀ i, Odd i.val → a i = 0) :
    (lowPolynomial a).comp (Polynomial.C (-1)*X) = lowPolynomial a := by
  ext i
  rw [comp_C_mul_X_coeff]
  rcases Nat.even_or_odd i with he|ho
  · rw [he.neg_one_pow,mul_one]
  · have hz : (lowPolynomial a).coeff i = 0 := by
      by_cases hi : i < n
      · exact (coeff_lowPolynomial a ⟨i,hi⟩).trans (h ⟨i,hi⟩ ho)
      · exact coeff_eq_zero_of_degree_lt ((degree_lowPolynomial_lt a).trans_le (by exact_mod_cast le_of_not_gt hi))
    rw [hz,zero_mul]

theorem monicModulus_comp_neg_X {n : ℕ} (a : Fin (n+1) → K)
    (hn : Even (n+1)) (h : ∀ i, Odd i.val → a i = 0) :
    (monicModulus a).comp (Polynomial.C (-1)*X) = monicModulus a := by
  simp only [monicModulus,add_comp,pow_comp,X_comp,lowPolynomial_comp_neg_X _ h,mul_pow,← map_pow,
    hn.neg_one_pow,map_one,one_mul]

end GarrenBoozer.Generic
