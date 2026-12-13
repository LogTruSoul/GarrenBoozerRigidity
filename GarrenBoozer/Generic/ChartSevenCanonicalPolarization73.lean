import GarrenBoozer.Generic.ChartSevenModulusFactors73
import GarrenBoozer.Generic.QuadraticCoefficientSpecialization

/-! Exact canonical polarization in the two factor quotients of the characteristic 73 chart. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial Matrix FrequencyQuotientCoordinates

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private abbrev chartParameters : CircularParameters (ZMod 73) := chartSevenParameters _
private abbrev chartCompletion : CircularCompletion (ZMod 73) := chartSevenCompletionCandidate _

private theorem chartSeven73_canonicalCurvature_eval₂ {R : Type*} [CommRing R]
    (ι : ZMod 73 →+* R) (d : Rˣ) :
    LaurentPolynomial.eval₂ ι d (circularCanonicalCurvature chartParameters chartCompletion) =
      d.val * chartSevenTorsionFirstRowPolynomial73.eval₂ ι d.val := by
  rw [circularCanonicalCurvature, map_mul,
    show LaurentPolynomial.eval₂ ι d (T 2) = d.val^2 from LaurentPolynomial.eval₂_T_n ι d 2,
    eval₂_eq_of_cleared_frequency _ _ _ _ chartSeven_torsionFirstRow73_cleared,
    pow_two, mul_assoc, d.mul_inv_cancel_left]

private theorem chartSeven73_canonicalTorsion_eval₂ {R : Type*} [CommRing R]
    (ι : ZMod 73 →+* R) (d : Rˣ) :
    LaurentPolynomial.eval₂ ι d (circularCanonicalTorsion chartParameters chartCompletion) =
      -(d.val * chartSevenCurvatureFirstRowPolynomial73.eval₂ ι d.val) := by
  rw [circularCanonicalTorsion, map_neg, map_mul,
    show LaurentPolynomial.eval₂ ι d (T 2) = d.val^2 from LaurentPolynomial.eval₂_T_n ι d 2,
    eval₂_eq_of_cleared_frequency _ _ _ _ chartSeven_curvatureFirstRow73_cleared,
    pow_two, mul_assoc, d.mul_inv_cancel_left]

private theorem chartSeven73_canonicalCurvature_horner {n : ℕ}
    (a : Fin (n+1) → ZMod 73) (h₀ : a 0 ≠ 0) :
    coordinateLaurentEvaluation a h₀ (circularCanonicalCurvature chartParameters chartCompletion) =
      let d := frequencyRoot a
      d * (scalarHom a 6 + d * (scalarHom a 50 + d * (d * scalarHom a 62))) := by
  unfold coordinateLaurentEvaluation
  rw [chartSeven73_canonicalCurvature_eval₂]
  change frequencyRoot a * chartSevenTorsionFirstRowPolynomial73.eval₂ (scalarHom a) (frequencyRoot a) = _
  simp only [chartSevenTorsionFirstRowPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  ring

private theorem chartSeven73_canonicalTorsion_horner {n : ℕ}
    (a : Fin (n+1) → ZMod 73) (h₀ : a 0 ≠ 0) :
    coordinateLaurentEvaluation a h₀ (circularCanonicalTorsion chartParameters chartCompletion) =
      let d := frequencyRoot a;
      -(d * (scalarHom a 58 + d * (scalarHom a 21 + d * (scalarHom a 10 + d * scalarHom a 15)))) := by
  unfold coordinateLaurentEvaluation
  rw [chartSeven73_canonicalTorsion_eval₂]
  change -(frequencyRoot a * chartSevenCurvatureFirstRowPolynomial73.eval₂ (scalarHom a) (frequencyRoot a)) = _
  simp only [chartSevenCurvatureFirstRowPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  ring

set_option maxRecDepth 8192 in
theorem chartSeven_canonicalCurvature73_cubic :
    coordinateLaurentEvaluation chartSevenCubicTail73 chartSevenCubicTail73_regular
      (circularCanonicalCurvature chartParameters chartCompletion) = ⟨![30, 12, 69]⟩ := by
  rw [chartSeven73_canonicalCurvature_horner]
  dsimp only
  simp only [frequencyRoot_mul]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_canonicalTorsion73_cubic :
    coordinateLaurentEvaluation chartSevenCubicTail73 chartSevenCubicTail73_regular
      (circularCanonicalTorsion chartParameters chartCompletion) = ⟨![52, 60, 37]⟩ := by
  rw [chartSeven73_canonicalTorsion_horner]
  dsimp only
  simp only [frequencyRoot_mul]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_canonicalCurvature73_quartic :
    coordinateLaurentEvaluation chartSevenQuarticTail73 chartSevenQuarticTail73_regular
      (circularCanonicalCurvature chartParameters chartCompletion) = ⟨![54, 72, 10, 19]⟩ := by
  rw [chartSeven73_canonicalCurvature_horner]
  dsimp only
  simp only [frequencyRoot_mul]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_canonicalTorsion73_quartic :
    coordinateLaurentEvaluation chartSevenQuarticTail73 chartSevenQuarticTail73_regular
      (circularCanonicalTorsion chartParameters chartCompletion) = ⟨![67, 32, 24, 69]⟩ := by
  rw [chartSeven73_canonicalTorsion_horner]
  dsimp only
  simp only [frequencyRoot_mul]
  ext i
  fin_cases i <;> decide +kernel

end GarrenBoozer.Generic
