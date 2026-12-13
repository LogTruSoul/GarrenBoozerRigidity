import GarrenBoozer.Generic.ChartSixActualNorm113
import GarrenBoozer.Generic.SymmetricWitnessInputs

namespace GarrenBoozer.Generic.SixWitness

open Polynomial GoodReductionRing WitnessData

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev F := ZMod 113
private abbrev x₁₁₃ := coefficients (42 : F) 60
private abbrev y₁₁₃ : CircularCompletion F := ⟨22,74,112⟩
private abbrev Ψ₁₁₃ := CircularFrequencyChart.six.secondMember x₁₁₃ y₁₁₃ 1+
  circularCanonicalObstructionRaw x₁₁₃ y₁₁₃

/-- The second residue field independently certifies the real six-chart witness. -/
theorem chartSix_real_valid_of_residue113 (a : ℝ) (ha : Pressure.evalInt a chart6WitnessQuartic = 0) :
    CircularFrequencyChart.six.Valid
      (coefficients a (Pressure.evalInt a chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ))) := by
  let chart := CircularFrequencyChart.six
  let x := coefficients a (Pressure.evalInt a chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ))
  let e := exactReduction a ha
  let he := exactReduction_injective a ha
  let red := reduction root113
  let R := recurrence root113 goodConstants113 pivotDenominators113
  have hx : x.Regular := by norm_num [x,coefficients,CircularParameters.Regular]
  have hex := chart_map_exact root113 goodConstants113 pivotDenominators113 a ha chart
  have hr := chart_map_residue113 chart
  dsimp only at hex hr
  have hmod : (R.chartPolynomial chart).map (residue red) = C 41*monicModulus chartSixTail113 := by
    refine hr.1.trans ?_
    change chart.modulus x₁₁₃ (solveCircularCompletion x₁₁₃) 1 = _
    rw [chartSix_completion_actual113]
    exact chartSix_actualModulus113
  have hΨ : AddMonoidAlgebra.mapRingHom ℤ (residue red) (R.chartRepresentative chart) = Ψ₁₁₃ := by
    refine hr.2.trans ?_
    change chart.secondMember x₁₁₃ (solveCircularCompletion x₁₁₃) 1+
      circularCanonicalObstructionRaw x₁₁₃ (solveCircularCompletion x₁₁₃) = Ψ₁₁₃
    rw [chartSix_completion_actual113]
  refine chart.valid_of_residue_monicNorm x hx red e he (R.chartPolynomial chart) (R.chartRepresentative chart)
    hex.1 hex.2 chartSixTail113 (c := 41) (by decide) chartSixTail113_regular hmod ?_
  rw [hΨ]
  change (quotientMulMatrix (n := 5) chartSixTail113
    (coordinateLaurentEvaluation chartSixTail113 chartSixTail113_regular Ψ₁₁₃).coeff).det ≠ 0
  rw [chartSix_norm113_of_factor_evaluations Ψ₁₁₃ chartSix_combinedQuadratic113
    chartSix_combinedPlus113 chartSix_combinedMinus113]
  decide

end

end GarrenBoozer.Generic.SixWitness

#print axioms GarrenBoozer.Generic.SixWitness.chartSix_real_valid_of_residue113
