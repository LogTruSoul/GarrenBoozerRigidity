import GarrenBoozer.Generic.LinearCoefficientSpecialization

/-! Evaluating a scaled linear frequency symbol is ordinary evaluation at the scaled unit. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial

variable {K R : Type*} [Field K] [CommRing R]

/-- Scale can be moved from the recurrence inputs to the frequency unit. -/
theorem circularLinearCoefficientRows_scale_at_unit (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (d : Rˣ) (s : Kˣ) (k t : K) (j : Fin 3) :
    circularLinearCoefficientRows x y ι d s.val k t j =
      circularLinearCoefficientRows x y ι (Units.map ι.toMonoidHom s * d) 1 k t j := by
  let e := Units.map ι.toMonoidHom s * d
  let z := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)
  have hval : e.val = ι s.val * d.val := rfl
  have hinv : e⁻¹.val = d⁻¹.val * ι s⁻¹.val := rfl
  have hσ : ι (z/s.val)*d⁻¹.val = ι z*e⁻¹.val := by
    rw [div_eq_mul_inv, map_mul, ← Units.val_inv_eq_inv_val, hinv]
    ring
  change circularLinearCoefficientRows x y ι d s.val k t j = circularLinearCoefficientRows x y ι e 1 k t j
  simp only [circularLinearCoefficientRows, hval, map_one, one_mul, div_one, hσ, z]

/-- The actual Laurent symbol at a scaled frequency can use the unscaled cleared certificate. -/
theorem circularLinearFrequencyRows_eval₂_scale (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (d : Rˣ) (s : Kˣ) (k t : K) (j : Fin 3) :
    LaurentPolynomial.eval₂ ι d (circularLinearFrequencyRows x y s.val k t j) =
      LaurentPolynomial.eval₂ ι (Units.map ι.toMonoidHom s * d) (circularLinearFrequencyRows x y 1 k t j) := by
  rw [circularLinearFrequencyRows_eval₂_coefficients, circularLinearFrequencyRows_eval₂_coefficients,
    circularLinearCoefficientRows_scale_at_unit]

end GarrenBoozer.Generic
