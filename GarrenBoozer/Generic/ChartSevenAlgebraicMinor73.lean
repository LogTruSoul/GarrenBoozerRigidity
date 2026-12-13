import GarrenBoozer.Generic.ChartSevenAlgebraicTorsion73
import GarrenBoozer.Generic.ChartSevenDifferentialMinor73
import Mathlib.Tactic.ComputeDegree

/-! The actual algebraic minor over `ZMod 73` and its coordinates in the verified chart. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial Matrix FrequencyQuotientCoordinates

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

/-- The ordinary polynomial obtained by clearing the algebraic minor's simple pole. -/
noncomputable def chartSevenAlgebraicMinorPolynomial73 : Polynomial (ZMod 73) :=
  Polynomial.C 34 + Polynomial.C 54 * X + Polynomial.C 62 * X^2 + Polynomial.C 15 * X^3 +
    Polynomial.C 57 * X^4 + Polynomial.C 69 * X^5 + Polynomial.C 19 * X^7

private theorem chartSevenAlgebraicMinor73_multiply_frequency :
    T 1 * (T 1 * circularSignedLinearMinor (chartSevenParameters (ZMod 73))
        (chartSevenCompletionCandidate _) 1 2) =
      (chartSevenTorsionFirstRowPolynomial73 * chartSevenAlgebraicCurvaturePolynomial73 -
        chartSevenCurvatureFirstRowPolynomial73 * chartSevenAlgebraicTorsionPolynomial73).toLaurent := by
  rw [map_sub, map_mul, map_mul, ← chartSeven_torsionFirstRow73_cleared,
    ← chartSeven_algebraicCurvature73_cleared, ← chartSeven_curvatureFirstRow73_cleared,
    ← chartSeven_algebraicTorsion73_cleared]
  unfold circularSignedLinearMinor
  ring

private theorem chartSevenAlgebraicMinor73_polynomial_identity :
    chartSevenTorsionFirstRowPolynomial73 * chartSevenAlgebraicCurvaturePolynomial73 -
      chartSevenCurvatureFirstRowPolynomial73 * chartSevenAlgebraicTorsionPolynomial73 =
      X * chartSevenAlgebraicMinorPolynomial73 := by
  let points : Finset (ZMod 73) := {0, 1, 2, 3, 4, 5, 6, 7, 8}
  have hpts : 8 < points.card := by decide +kernel
  have hleft : (chartSevenTorsionFirstRowPolynomial73 * chartSevenAlgebraicCurvaturePolynomial73 -
      chartSevenCurvatureFirstRowPolynomial73 * chartSevenAlgebraicTorsionPolynomial73).natDegree ≤ 8 := by
    unfold chartSevenTorsionFirstRowPolynomial73 chartSevenAlgebraicCurvaturePolynomial73
      chartSevenCurvatureFirstRowPolynomial73 chartSevenAlgebraicTorsionPolynomial73
    compute_degree
  have hright : (X * chartSevenAlgebraicMinorPolynomial73).natDegree ≤ 8 := by
    unfold chartSevenAlgebraicMinorPolynomial73
    compute_degree
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ points ?_ ((max_le hleft hright).trans_lt hpts)
  intro d hd
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [chartSevenTorsionFirstRowPolynomial73, chartSevenAlgebraicCurvaturePolynomial73,
      chartSevenCurvatureFirstRowPolynomial73, chartSevenAlgebraicTorsionPolynomial73,
      chartSevenAlgebraicMinorPolynomial73, eval_mul, eval_sub, eval_add, eval_C, eval_pow, eval_X] <;>
    decide +kernel

/-- The actual pole-cleared algebraic minor at the characteristic 73 witness. -/
theorem chartSeven_algebraicMinor73_cleared :
    T 1 * circularSignedLinearMinor (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 2 =
      chartSevenAlgebraicMinorPolynomial73.toLaurent := by
  apply (isUnit_T 1).mul_left_cancel
  rw [chartSevenAlgebraicMinor73_multiply_frequency, chartSevenAlgebraicMinor73_polynomial_identity,
    map_mul, Polynomial.toLaurent_X]

set_option maxRecDepth 8192 in
/-- The algebraic minor in power coordinates of the verified characteristic 73 modulus. -/
theorem chartSeven_algebraicMinor73_coordinates :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular
      (circularSignedLinearMinor (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 2) =
    ⟨![61, 34, 47, 41, 47, 57, 37]⟩ := by
  let a := chartSevenCandidateModulusTail73
  let d := frequencyRootUnit a chartSevenCandidateModulusTail73_regular
  apply d.isUnit.mul_left_cancel
  unfold coordinateLaurentEvaluation
  rw [eval₂_eq_of_cleared_frequency _ _ _ _ chartSeven_algebraicMinor73_cleared]
  change d.val * (d⁻¹.val * _) = d.val * _
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  let r := frequencyRoot a
  have h : chartSevenAlgebraicMinorPolynomial73.eval₂ (scalarHom a) r =
      scalarHom a 34 + r * (scalarHom a 54 + r * (scalarHom a 62 + r * (scalarHom a 15 +
        r * (scalarHom a 57 + r * (scalarHom a 69 + r * (r * scalarHom a 19)))))) := by
    simp only [chartSevenAlgebraicMinorPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ring
  change chartSevenAlgebraicMinorPolynomial73.eval₂ (scalarHom a) r = r * _
  rw [h]
  dsimp only [r]
  simp only [frequencyRoot_mul]
  ext i
  fin_cases i <;> decide +kernel

end GarrenBoozer.Generic
