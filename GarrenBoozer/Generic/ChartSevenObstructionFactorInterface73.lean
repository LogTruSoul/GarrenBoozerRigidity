import GarrenBoozer.Generic.ChartSevenDoubledColumns73

/-! The obstruction determinant in the factor quotients, with its linear inputs certified. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial Matrix FrequencyQuotientCoordinates

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private abbrev chartParameters : CircularParameters (ZMod 73) := chartSevenParameters _
private abbrev chartCompletion : CircularCompletion (ZMod 73) := chartSevenCompletionCandidate _

private theorem obstruction_coordinates_eq_det {n : ℕ} (a : Fin (n+1) → ZMod 73) (h₀ : a 0 ≠ 0) :
    let E := coordinateLaurentEvaluation a h₀
    let d := frequencyRootUnit a h₀
    E (circularCanonicalObstructionRaw chartParameters chartCompletion) =
      Pressure.detThree (fun j ↦ ![circularLinearCoefficientRows chartParameters chartCompletion (scalarHom a) d 2 1 0 j,
        circularLinearCoefficientRows chartParameters chartCompletion (scalarHom a) d 2 0 1 j,
        circularQuadraticCoefficientRows chartParameters chartCompletion (scalarHom a) d
          (E (circularCanonicalCurvature chartParameters chartCompletion))
          (E (circularCanonicalTorsion chartParameters chartCompletion)) j]) := by
  let E := coordinateLaurentEvaluation a h₀
  let d := frequencyRootUnit a h₀
  have hT : E (T 2) = d.val^2 := LaurentPolynomial.eval₂_T_n (scalarHom a) d 2
  have hk : E (circularCanonicalCurvature chartParameters chartCompletion) =
      d.val^2 * circularLinearCoefficientRows chartParameters chartCompletion (scalarHom a) d 1 0 1 0 := by
    rw [circularCanonicalCurvature, map_mul, hT]
    exact congrArg (fun z => d.val^2 * z)
      (circularLinearFrequencyRows_eval₂_coefficients chartParameters chartCompletion (scalarHom a) d 1 0 1 0)
  have ht : E (circularCanonicalTorsion chartParameters chartCompletion) =
      -(d.val^2 * circularLinearCoefficientRows chartParameters chartCompletion (scalarHom a) d 1 1 0 0) := by
    rw [circularCanonicalTorsion, map_neg, map_mul, hT]
    exact congrArg (fun z => -(d.val^2 * z))
      (circularLinearFrequencyRows_eval₂_coefficients chartParameters chartCompletion (scalarHom a) d 1 1 0 0)
  dsimp only
  rw [hk, ht]
  exact circularCanonicalObstructionRaw_eval₂_coefficients chartParameters chartCompletion (scalarHom a) d

/-- The actual cubic-factor determinant has these exact two linear columns. -/
theorem chartSeven_obstruction73_cubic_formula :
    let a := chartSevenCubicTail73
    let h₀ := chartSevenCubicTail73_regular
    coordinateLaurentEvaluation a h₀ (circularCanonicalObstructionRaw chartParameters chartCompletion) =
      Pressure.detThree (fun j ↦ ![⟨![![45,42,53],![16,3,48],![64,68,41]] j⟩,
        ⟨![![55,35,61],![22,26,49],![69,50,50]] j⟩,
        circularQuadraticCoefficientRows chartParameters chartCompletion (scalarHom a) (frequencyRootUnit a h₀)
          ⟨![30,12,69]⟩ ⟨![52,60,37]⟩ j]) := by
  dsimp only
  rw [obstruction_coordinates_eq_det]
  simp only [chartSeven_doubledCurvature73_cubic, chartSeven_doubledTorsion73_cubic,
    chartSeven_canonicalCurvature73_cubic, chartSeven_canonicalTorsion73_cubic]

/-- The actual quartic-factor determinant has these exact two linear columns. -/
theorem chartSeven_obstruction73_quartic_formula :
    let a := chartSevenQuarticTail73
    let h₀ := chartSevenQuarticTail73_regular
    coordinateLaurentEvaluation a h₀ (circularCanonicalObstructionRaw chartParameters chartCompletion) =
      Pressure.detThree (fun j ↦ ![⟨![![18,55,16,36],![63,1,6,70],![6,63,46,14]] j⟩,
        ⟨![![22,59,32,44],![4,39,7,53],![35,70,49,22]] j⟩,
        circularQuadraticCoefficientRows chartParameters chartCompletion (scalarHom a) (frequencyRootUnit a h₀)
          ⟨![54,72,10,19]⟩ ⟨![67,32,24,69]⟩ j]) := by
  dsimp only
  rw [obstruction_coordinates_eq_det]
  simp only [chartSeven_doubledCurvature73_quartic, chartSeven_doubledTorsion73_quartic,
    chartSeven_canonicalCurvature73_quartic, chartSeven_canonicalTorsion73_quartic]

end GarrenBoozer.Generic
