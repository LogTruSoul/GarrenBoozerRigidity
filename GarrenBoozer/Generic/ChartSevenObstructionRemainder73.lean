import GarrenBoozer.Generic.ChartSevenObstructionFactorInterface73
import GarrenBoozer.Generic.FiniteFieldWitnesses

/-! Lifting the two small obstruction residues to the full determinant certificate. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial Matrix FrequencyQuotientCoordinates

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private abbrev chartParameters : CircularParameters (ZMod 73) := chartSevenParameters _
private abbrev chartCompletion : CircularCompletion (ZMod 73) := chartSevenCompletionCandidate _

private def obstructionResidue73 : Fin 7 → ZMod 73 := ![3, 51, 18, 54, 0, 22, 57]

set_option maxRecDepth 8192 in
private theorem obstructionResidue73_cubic :
    coordinateLaurentEvaluation chartSevenCubicTail73 chartSevenCubicTail73_regular
      (lowPolynomial obstructionResidue73).toLaurent = ⟨![31, 52, 56]⟩ := by
  unfold coordinateLaurentEvaluation
  rw [LaurentPolynomial.eval₂_toLaurent]
  simp only [lowPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem obstructionResidue73_quartic :
    coordinateLaurentEvaluation chartSevenQuarticTail73 chartSevenQuarticTail73_regular
      (lowPolynomial obstructionResidue73).toLaurent = ⟨![27, 44, 70, 70]⟩ := by
  unfold coordinateLaurentEvaluation
  rw [LaurentPolynomial.eval₂_toLaurent]
  simp only [lowPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

private theorem coordinateLaurentEvaluation_lowPolynomial {n : ℕ} (a v : Fin (n+1) → ZMod 73)
    (h₀ : a 0 ≠ 0) : coordinateLaurentEvaluation a h₀ (lowPolynomial v).toLaurent = ⟨v⟩ := by
  apply FrequencyQuotientCoordinates.ext
  apply quotientCoordinates_injective a
  change representHom a (coordinateLaurentEvaluation a h₀ (lowPolynomial v).toLaurent) = _
  rw [coordinateLaurentEvaluation_represents, quotientLaurentEvaluation_polynomial]

/-- The two exact local evaluations imply the full obstruction residue. -/
theorem chartSeven_obstruction73_coordinates_of_factor_evaluations
    (hc : coordinateLaurentEvaluation chartSevenCubicTail73 chartSevenCubicTail73_regular
      (circularCanonicalObstructionRaw chartParameters chartCompletion) = ⟨![31, 52, 56]⟩)
    (hq : coordinateLaurentEvaluation chartSevenQuarticTail73 chartSevenQuarticTail73_regular
      (circularCanonicalObstructionRaw chartParameters chartCompletion) = ⟨![27, 44, 70, 70]⟩) :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular
      (circularCanonicalObstructionRaw chartParameters chartCompletion) = ⟨![3, 51, 18, 54, 0, 22, 57]⟩ := by
  calc
    _ = coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular
        (lowPolynomial obstructionResidue73).toLaurent :=
      chartSeven73_coordinates_eq_of_factor_coordinates _ _ (hc.trans obstructionResidue73_cubic.symm)
        (hq.trans obstructionResidue73_quartic.symm)
    _ = _ := coordinateLaurentEvaluation_lowPolynomial _ _ _

private theorem coordinateDet_congr_modulus73 {a b : Fin 7 → ZMod 73} (ha : a 0 ≠ 0) (hb : b 0 ≠ 0)
    (h : a = b) (f : LaurentPolynomial (ZMod 73)) :
    (quotientMulMatrix a (coordinateLaurentEvaluation a ha f).coeff).det =
      (quotientMulMatrix b (coordinateLaurentEvaluation b hb f).coeff).det := by
  subst b
  rfl

theorem chartSeven_actualModulus73_regular :
    ((CircularFrequencyChart.seven).modulus chartParameters chartCompletion 1).coeff 0 ≠ 0 := by
  change (circularFrequencyChartSeven chartParameters chartCompletion 1).coeff 0 ≠ 0
  rw [chartSeven_actualModulus73, coeff_C_mul, monicModulus_coeff_zero]
  exact mul_ne_zero (by decide +kernel) chartSevenCandidateModulusTail73_regular

theorem chartSeven_coordinateDetRaw_eq_actualQuotient73 :
    (CircularFrequencyChart.seven).canonicalCoordinateDetRaw chartParameters chartCompletion 6
      chartSeven_actualModulus73_regular =
      (quotientMulMatrix chartSevenCandidateModulusTail73
        (coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular
          (circularSignedLinearMinor chartParameters chartCompletion 1 2+
            circularCanonicalObstructionRaw chartParameters chartCompletion)).coeff).det := by
  let chart := CircularFrequencyChart.seven
  let a := normalizedFrequencyCoefficients (chart.modulus chartParameters chartCompletion 1) 6
  let f := chart.secondMember chartParameters chartCompletion 1+circularCanonicalObstructionRaw chartParameters chartCompletion
  have ha : a = chartSevenCandidateModulusTail73 := chartSeven_actualModulus73_normalizedCoefficients
  exact coordinateDet_congr_modulus73
    (normalizedFrequencyCoefficients_zero_ne _ chartSeven_actualModulus73_regular)
    chartSevenCandidateModulusTail73_regular ha f

set_option maxRecDepth 8192 in
/-- The actual seven-dimensional determinant follows from the two factor obstruction evaluations. -/
theorem chartSeven_actualCoordinateDet73_of_factor_evaluations
    (hc : coordinateLaurentEvaluation chartSevenCubicTail73 chartSevenCubicTail73_regular
      (circularCanonicalObstructionRaw chartParameters chartCompletion) = ⟨![31, 52, 56]⟩)
    (hq : coordinateLaurentEvaluation chartSevenQuarticTail73 chartSevenQuarticTail73_regular
      (circularCanonicalObstructionRaw chartParameters chartCompletion) = ⟨![27, 44, 70, 70]⟩) :
    (CircularFrequencyChart.seven).canonicalCoordinateDetRaw chartParameters chartCompletion 6
      chartSeven_actualModulus73_regular = 67 := by
  have hs : (⟨![61, 34, 47, 41, 47, 57, 37]⟩ + ⟨![3, 51, 18, 54, 0, 22, 57]⟩ :
      FrequencyQuotientCoordinates chartSevenCandidateModulusTail73).coeff = ![64, 12, 65, 22, 47, 6, 21] := by
    funext i
    fin_cases i <;> decide +kernel
  rw [chartSeven_coordinateDetRaw_eq_actualQuotient73,map_add,chartSeven_algebraicMinor73_coordinates,
    chartSeven_obstruction73_coordinates_of_factor_evaluations hc hq,hs]
  exact quotient_norm_7_73

end GarrenBoozer.Generic
