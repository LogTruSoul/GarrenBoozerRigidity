import GarrenBoozer.Generic.ChartSevenAlgebraicMinor73
import GarrenBoozer.Generic.ChartSevenCanonicalPolarization73
import GarrenBoozer.Generic.FrequencyScaleSpecialization

/-! The actual doubled-frequency columns in the characteristic 73 factor quotients. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial Matrix FrequencyQuotientCoordinates

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private abbrev chartParameters : CircularParameters (ZMod 73) := chartSevenParameters _
private abbrev chartCompletion : CircularCompletion (ZMod 73) := chartSevenCompletionCandidate _

private def twoUnit73 : (ZMod 73)ˣ := Units.mk0 2 (by decide +kernel)

private theorem linearCoefficient_eval_twice_of_cleared73 {n : ℕ} (a : Fin (n+1) → ZMod 73)
    (h₀ : a 0 ≠ 0) (k t : ZMod 73) (j : Fin 3) (p : Polynomial (ZMod 73))
    (hp : T 1 * circularLinearFrequencyRows chartParameters chartCompletion 1 k t j = p.toLaurent) :
    circularLinearCoefficientRows chartParameters chartCompletion (scalarHom a) (frequencyRootUnit a h₀) 2 k t j =
      let doubled := Units.map (scalarHom a).toMonoidHom twoUnit73 * frequencyRootUnit a h₀
      doubled⁻¹.val * p.eval₂ (scalarHom a) doubled.val := by
  rw [show (2 : ZMod 73) = twoUnit73.val from rfl, circularLinearCoefficientRows_scale_at_unit,
    ← circularLinearFrequencyRows_eval₂_coefficients, eval₂_eq_of_cleared_frequency _ _ _ _ hp]

set_option maxRecDepth 8192 in
theorem chartSeven_doubledCurvature73_cubic (j : Fin 3) :
    circularLinearCoefficientRows chartParameters chartCompletion (scalarHom chartSevenCubicTail73)
      (frequencyRootUnit chartSevenCubicTail73 chartSevenCubicTail73_regular) 2 1 0 j =
    ⟨![![45, 42, 53], ![16, 3, 48], ![64, 68, 41]] j⟩ := by
  fin_cases j
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 1 0 0 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_curvatureFirstRow73_cleared]
    simp only [chartSevenCurvatureFirstRowPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 1 0 1 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_differentialCurvature73_cleared]
    simp only [chartSevenDifferentialCurvaturePolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 1 0 2 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_algebraicCurvature73_cleared]
    simp only [chartSevenAlgebraicCurvaturePolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_doubledTorsion73_cubic (j : Fin 3) :
    circularLinearCoefficientRows chartParameters chartCompletion (scalarHom chartSevenCubicTail73)
      (frequencyRootUnit chartSevenCubicTail73 chartSevenCubicTail73_regular) 2 0 1 j =
    ⟨![![55, 35, 61], ![22, 26, 49], ![69, 50, 50]] j⟩ := by
  fin_cases j
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 0 1 0 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_torsionFirstRow73_cleared]
    simp only [chartSevenTorsionFirstRowPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 0 1 1 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_differentialTorsion73_cleared]
    simp only [chartSevenDifferentialTorsionPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 0 1 2 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_algebraicTorsion73_cleared]
    simp only [chartSevenAlgebraicTorsionPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_doubledCurvature73_quartic (j : Fin 3) :
    circularLinearCoefficientRows chartParameters chartCompletion (scalarHom chartSevenQuarticTail73)
      (frequencyRootUnit chartSevenQuarticTail73 chartSevenQuarticTail73_regular) 2 1 0 j =
    ⟨![![18, 55, 16, 36], ![63, 1, 6, 70], ![6, 63, 46, 14]] j⟩ := by
  fin_cases j
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 1 0 0 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_curvatureFirstRow73_cleared]
    simp only [chartSevenCurvatureFirstRowPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 1 0 1 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_differentialCurvature73_cleared]
    simp only [chartSevenDifferentialCurvaturePolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 1 0 2 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_algebraicCurvature73_cleared]
    simp only [chartSevenAlgebraicCurvaturePolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_doubledTorsion73_quartic (j : Fin 3) :
    circularLinearCoefficientRows chartParameters chartCompletion (scalarHom chartSevenQuarticTail73)
      (frequencyRootUnit chartSevenQuarticTail73 chartSevenQuarticTail73_regular) 2 0 1 j =
    ⟨![![22, 59, 32, 44], ![4, 39, 7, 53], ![35, 70, 49, 22]] j⟩ := by
  fin_cases j
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 0 1 0 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_torsionFirstRow73_cleared]
    simp only [chartSevenTorsionFirstRowPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 0 1 1 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_differentialTorsion73_cleared]
    simp only [chartSevenDifferentialTorsionPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel
  · change circularLinearCoefficientRows chartParameters chartCompletion _ _ 2 0 1 2 = _
    rw [linearCoefficient_eval_twice_of_cleared73 _ _ _ _ _ _ chartSeven_algebraicTorsion73_cleared]
    simp only [chartSevenAlgebraicTorsionPolynomial73, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ext i
    fin_cases i <;> decide +kernel

end GarrenBoozer.Generic
