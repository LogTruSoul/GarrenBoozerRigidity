import GarrenBoozer.Generic.ChartSevenFirstRowTorsion113
import GarrenBoozer.Generic.FrequencyQuotientEvaluation

/-!
# First-row coordinates modulo the candidate seven-dimensional modulus

The two Laurent response entries are evaluated using their pole-cleared cubic
polynomials. Multiplication by the frequency is a single coordinate shift and
reduction. The coefficient vector of the modulus is the staged mod 113 vector.
-/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial Matrix FrequencyQuotientCoordinates

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

/-- Coefficients below the leading term of the staged mod 113 frequency modulus. -/
def chartSevenCandidateModulusTail113 : Fin 7 → ZMod 113 := ![90, 75, 23, 58, 103, 79, 18]

theorem chartSevenCandidateModulusTail113_regular : chartSevenCandidateModulusTail113 0 ≠ 0 := by
  decide +kernel

private theorem coordinateLaurentEvaluation_eq_of_shift113 {G : LaurentPolynomial (ZMod 113)}
    {p : Polynomial (ZMod 113)} {v : FrequencyQuotientCoordinates chartSevenCandidateModulusTail113}
    (hG : T 1 * G = p.toLaurent)
    (hv : frequencyRoot chartSevenCandidateModulusTail113 * v =
      p.eval₂ (scalarHom chartSevenCandidateModulusTail113) (frequencyRoot chartSevenCandidateModulusTail113)) :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail113 chartSevenCandidateModulusTail113_regular G = v := by
  let a := chartSevenCandidateModulusTail113
  let d := frequencyRootUnit a chartSevenCandidateModulusTail113_regular
  let y := coordinateLaurentEvaluation a chartSevenCandidateModulusTail113_regular G
  have h : d.val * y = d.val * v := by
    rw [show y = d⁻¹.val * p.eval₂ (scalarHom a) d.val from eval₂_eq_of_cleared_frequency _ _ _ _ hG]
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    exact hv.symm
  have h' := congrArg (fun t => d⁻¹.val * t) h
  simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h'

set_option maxRecDepth 8192 in
/-- The actual curvature response's first row in the staged mod 113 power coordinates. -/
theorem chartSeven_curvatureFirstRow113_coordinates :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail113 chartSevenCandidateModulusTail113_regular
      (circularLinearFrequencyRows (chartSevenParameters (ZMod 113)) (chartSevenCompletionCandidate _) 1 1 0 0) =
    ⟨![33, 4, 4, 98, 62, 27, 58]⟩ := by
  apply coordinateLaurentEvaluation_eq_of_shift113 chartSeven_curvatureFirstRow113_cleared
  let a := chartSevenCandidateModulusTail113
  let d := frequencyRoot a
  have h : chartSevenCurvatureFirstRowPolynomial113.eval₂ (scalarHom a) d =
      scalarHom a 91 + d * (scalarHom a 90 + d * (scalarHom a 26 + d * scalarHom a 30)) := by
    simp only [chartSevenCurvatureFirstRowPolynomial113, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ring
  rw [h]
  change frequencyRoot a * _ = scalarHom a 91 + frequencyRoot a *
    (scalarHom a 90 + frequencyRoot a * (scalarHom a 26 + frequencyRoot a * scalarHom a 30))
  simp only [frequencyRoot_mul]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
/-- The actual torsion response's first row in the staged mod 113 power coordinates. -/
theorem chartSeven_torsionFirstRow113_coordinates :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail113 chartSevenCandidateModulusTail113_regular
      (circularLinearFrequencyRows (chartSevenParameters (ZMod 113)) (chartSevenCompletionCandidate _) 1 0 1 0) =
    ⟨![60, 28, 34, 91, 106, 17, 70]⟩ := by
  apply coordinateLaurentEvaluation_eq_of_shift113 chartSeven_torsionFirstRow113_cleared
  let a := chartSevenCandidateModulusTail113
  let d := frequencyRoot a
  have h : chartSevenTorsionFirstRowPolynomial113.eval₂ (scalarHom a) d =
      scalarHom a 28 + d * (scalarHom a 8 + d * (d * scalarHom a 42)) := by
    simp only [chartSevenTorsionFirstRowPolynomial113, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ring
  rw [h]
  change frequencyRoot a * _ = scalarHom a 28 + frequencyRoot a *
    (scalarHom a 8 + frequencyRoot a * (frequencyRoot a * scalarHom a 42))
  simp only [frequencyRoot_mul]
  ext i
  fin_cases i <;> decide +kernel

end GarrenBoozer.Generic
