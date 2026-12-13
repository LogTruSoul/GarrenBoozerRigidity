import GarrenBoozer.Generic.ChartSevenDifferentialTorsion73
import GarrenBoozer.Generic.ChartSevenFirstRowCoordinates73
import GarrenBoozer.Generic.LinearChartCoordinateNorm
import Mathlib.Tactic.ComputeDegree

/-! The actual differential minor and its monic frequency modulus over `ZMod 73`. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private noncomputable def chartSevenDifferentialMinor73 : LaurentPolynomial (ZMod 73) :=
  circularSignedLinearMinor (chartSevenParameters _) (chartSevenCompletionCandidate _) 1 1

private theorem chartSevenDifferentialMinor73_multiply_frequency :
    T 1 * (T 1 * chartSevenDifferentialMinor73) =
      (chartSevenTorsionFirstRowPolynomial73 * chartSevenDifferentialCurvaturePolynomial73 -
        chartSevenCurvatureFirstRowPolynomial73 * chartSevenDifferentialTorsionPolynomial73).toLaurent := by
  rw [map_sub, map_mul, map_mul, ← chartSeven_torsionFirstRow73_cleared,
    ← chartSeven_differentialCurvature73_cleared, ← chartSeven_curvatureFirstRow73_cleared,
    ← chartSeven_differentialTorsion73_cleared]
  unfold chartSevenDifferentialMinor73 circularSignedLinearMinor
  ring

private theorem chartSevenDifferentialMinor73_polynomial_identity :
    chartSevenTorsionFirstRowPolynomial73 * chartSevenDifferentialCurvaturePolynomial73 -
      chartSevenCurvatureFirstRowPolynomial73 * chartSevenDifferentialTorsionPolynomial73 =
      X * (Polynomial.C 26 * monicModulus chartSevenCandidateModulusTail73) := by
  let points : Finset (ZMod 73) := {0, 1, 2, 3, 4, 5, 6, 7, 8}
  have hpts : 8 < points.card := by decide +kernel
  have hleft : (chartSevenTorsionFirstRowPolynomial73 * chartSevenDifferentialCurvaturePolynomial73 -
      chartSevenCurvatureFirstRowPolynomial73 * chartSevenDifferentialTorsionPolynomial73).natDegree ≤ 8 := by
    unfold chartSevenTorsionFirstRowPolynomial73 chartSevenDifferentialCurvaturePolynomial73
      chartSevenCurvatureFirstRowPolynomial73 chartSevenDifferentialTorsionPolynomial73
    compute_degree
  have hright : (X * (Polynomial.C 26 * monicModulus chartSevenCandidateModulusTail73)).natDegree ≤ 8 := by
    calc
      _ ≤ X.natDegree + ((Polynomial.C 26) * monicModulus chartSevenCandidateModulusTail73).natDegree :=
        natDegree_mul_le
      _ ≤ X.natDegree + (monicModulus chartSevenCandidateModulusTail73).natDegree :=
        Nat.add_le_add_left (natDegree_C_mul_le _ _) _
      _ = 8 := by rw [natDegree_X, monicModulus_natDegree]
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ points ?_ ((max_le hleft hright).trans_lt hpts)
  intro d hd
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [chartSevenTorsionFirstRowPolynomial73, chartSevenDifferentialCurvaturePolynomial73,
      chartSevenCurvatureFirstRowPolynomial73, chartSevenDifferentialTorsionPolynomial73,
      monicModulus, lowPolynomial, eval_finsetSum, eval_mul, eval_sub, eval_add, eval_C, eval_pow, eval_X] <;>
    decide +kernel

/-- The pole-cleared signed differential minor is a nonzero scalar times the Laurent image
of the monic modulus used for its power coordinates. -/
theorem chartSeven_differentialMinor73_cleared :
    T 1 * circularSignedLinearMinor (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 1 =
      (Polynomial.C 26 * monicModulus chartSevenCandidateModulusTail73).toLaurent := by
  apply (isUnit_T 1).mul_left_cancel
  calc
    _ = (chartSevenTorsionFirstRowPolynomial73 * chartSevenDifferentialCurvaturePolynomial73 -
        chartSevenCurvatureFirstRowPolynomial73 * chartSevenDifferentialTorsionPolynomial73).toLaurent :=
      chartSevenDifferentialMinor73_multiply_frequency
    _ = _ := by
      rw [chartSevenDifferentialMinor73_polynomial_identity, map_mul, Polynomial.toLaurent_X]

/-- The actual seven-dimensional chart modulus over characteristic 73 before monic normalization. -/
theorem chartSeven_actualModulus73 :
    circularFrequencyChartSeven (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 =
      Polynomial.C 26 * monicModulus chartSevenCandidateModulusTail73 := by
  unfold circularFrequencyChartSeven clearFrequencyPole
  rw [chartSeven_differentialMinor73_cleared, Polynomial.trunc_toLaurent]

/-- Monic normalization of the actual chart gives the exact seven-dimensional
modulus used in the power-coordinate evaluation. -/
theorem chartSeven_actualModulus73_monic_normalization :
    let p := circularFrequencyChartSeven (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1
    Polynomial.C p.leadingCoeff⁻¹ * p = monicModulus chartSevenCandidateModulusTail73 := by
  dsimp only
  rw [chartSeven_actualModulus73, leadingCoeff_mul_monic (monicModulus_monic _), leadingCoeff_C,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ (show (26 : ZMod 73) ≠ 0 by decide +kernel), map_one, one_mul]

/-- The chart's normalized coordinates agree with the modulus tail used by the finite witness. -/
theorem chartSeven_actualModulus73_normalizedCoefficients :
    normalizedFrequencyCoefficients
      (circularFrequencyChartSeven (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1) 6 =
      chartSevenCandidateModulusTail73 := by
  funext i
  have h := congrArg (fun p : Polynomial (ZMod 73) => p.coeff i.val) chartSeven_actualModulus73_monic_normalization
  simp only [coeff_C_mul, monicModulus, coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt i.isLt),
    zero_add, coeff_lowPolynomial] at h
  exact h

end GarrenBoozer.Generic
