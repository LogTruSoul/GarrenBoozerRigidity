import GarrenBoozer.Generic.ChartSevenFirstRowTorsion73
import GarrenBoozer.Generic.FrequencyQuotientEvaluation

/-!
# First-row coordinates modulo the candidate seven-dimensional modulus

The two Laurent response entries are evaluated using their pole-cleared cubic
polynomials. Multiplication by the frequency is a single coordinate shift and
reduction. The coefficient vector of the modulus is the staged mod 73 vector.
-/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial Matrix FrequencyQuotientCoordinates

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

/-- Coefficients below the leading term of the staged mod 73 frequency modulus. -/
def chartSevenCandidateModulusTail73 : Fin 7 → ZMod 73 := ![63, 45, 39, 18, 64, 15, 64]

theorem chartSevenCandidateModulusTail73_regular : chartSevenCandidateModulusTail73 0 ≠ 0 := by
  decide +kernel

private theorem coordinateLaurentEvaluation_eq_of_shift73 {G : LaurentPolynomial (ZMod 73)}
    {p : Polynomial (ZMod 73)} {v : FrequencyQuotientCoordinates chartSevenCandidateModulusTail73}
    (hG : T 1 * G = p.toLaurent)
    (hv : frequencyRoot chartSevenCandidateModulusTail73 * v =
      p.eval₂ (scalarHom chartSevenCandidateModulusTail73) (frequencyRoot chartSevenCandidateModulusTail73)) :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular G = v := by
  let a := chartSevenCandidateModulusTail73
  let d := frequencyRootUnit a chartSevenCandidateModulusTail73_regular
  let y := coordinateLaurentEvaluation a chartSevenCandidateModulusTail73_regular G
  have h : d.val * y = d.val * v := by
    rw [show y = d⁻¹.val * p.eval₂ (scalarHom a) d.val from eval₂_eq_of_cleared_frequency _ _ _ _ hG]
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    exact hv.symm
  have h' := congrArg (fun t => d⁻¹.val * t) h
  simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h'

set_option maxRecDepth 8192 in
/-- The actual curvature response's first row in the staged mod 73 power coordinates. -/
theorem chartSeven_curvatureFirstRow73_coordinates :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular
      (circularLinearFrequencyRows (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 1 0 0) =
    ⟨![63, 61, 61, 50, 14, 50, 35]⟩ := by
  apply coordinateLaurentEvaluation_eq_of_shift73 chartSeven_curvatureFirstRow73_cleared
  let a := chartSevenCandidateModulusTail73
  let d := frequencyRoot a
  have h : chartSevenCurvatureFirstRowPolynomial73.eval₂ (scalarHom a) d =
      scalarHom a 58 + d * (scalarHom a 21 + d * (scalarHom a 10 + d * scalarHom a 15)) := by
    simp only [chartSevenCurvatureFirstRowPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ring
  rw [h]
  change frequencyRoot a * _ = scalarHom a 58 + frequencyRoot a *
    (scalarHom a 21 + frequencyRoot a * (scalarHom a 10 + frequencyRoot a * scalarHom a 15))
  simp only [frequencyRoot_mul]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
/-- The actual torsion response's first row in the staged mod 73 power coordinates. -/
theorem chartSeven_torsionFirstRow73_coordinates :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular
      (circularLinearFrequencyRows (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 0 1 0) =
    ⟨![4, 38, 29, 53, 9, 53, 59]⟩ := by
  apply coordinateLaurentEvaluation_eq_of_shift73 chartSeven_torsionFirstRow73_cleared
  let a := chartSevenCandidateModulusTail73
  let d := frequencyRoot a
  have h : chartSevenTorsionFirstRowPolynomial73.eval₂ (scalarHom a) d =
      scalarHom a 6 + d * (scalarHom a 50 + d * (d * scalarHom a 62)) := by
    simp only [chartSevenTorsionFirstRowPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ring
  rw [h]
  change frequencyRoot a * _ = scalarHom a 6 + frequencyRoot a *
    (scalarHom a 50 + frequencyRoot a * (frequencyRoot a * scalarHom a 62))
  simp only [frequencyRoot_mul]
  ext i
  fin_cases i <;> decide +kernel

end GarrenBoozer.Generic
