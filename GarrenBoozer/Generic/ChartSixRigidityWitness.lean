import GarrenBoozer.Generic.ChartSixFactors73
import GarrenBoozer.Generic.PolynomialNormReduction
import GarrenBoozer.Generic.SymmetricWitnessInputs

namespace GarrenBoozer.Generic.SixWitness

open Polynomial GoodReductionRing WitnessData

noncomputable section

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private abbrev x₇₃ := coefficients (8 : ZMod 73) 26
private abbrev y₇₃ := solveCircularCompletion x₇₃
private abbrev Φ₇₃ := CircularFrequencyChart.six.modulus x₇₃ y₇₃ 1
private abbrev Ψ₇₃ := CircularFrequencyChart.six.secondMember x₇₃ y₇₃ 1+circularCanonicalObstructionRaw x₇₃ y₇₃

theorem valid_of_factor_certificate73
    (hΦ : Φ₇₃ = C 26*monicModulus chartSixTail73)
    (h₂ : coordinateLaurentEvaluation chartSixQuadraticTail73 chartSixQuadraticTail73_regular Ψ₇₃ = ⟨![53,0]⟩)
    (h₄ : coordinateLaurentEvaluation chartSixQuarticTail73 chartSixQuarticTail73_regular Ψ₇₃ = ⟨![30,0,13,0]⟩)
    (a : ℝ) (ha : Pressure.evalInt a chart6WitnessQuartic = 0) :
    CircularFrequencyChart.six.Valid
      (coefficients a (Pressure.evalInt a chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ))) := by
  let chart := CircularFrequencyChart.six
  let x := coefficients a (Pressure.evalInt a chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ))
  let e := exactReduction a ha
  let he := exactReduction_injective a ha
  let red := reduction root73
  let R := recurrence root73 goodConstants73 pivotDenominators73
  have hx : x.Regular := by norm_num [x,coefficients,CircularParameters.Regular]
  have hex := chart_map_exact root73 goodConstants73 pivotDenominators73 a ha chart
  have hr := chart_map_residue73 chart
  dsimp only at hex hr
  refine chart.valid_of_residue_monicNorm x hx red e he (R.chartPolynomial chart) (R.chartRepresentative chart)
    hex.1 hex.2 chartSixTail73 (c := 26) (by decide) chartSixTail73_regular (hr.1.trans hΦ) ?_
  have hΨ : AddMonoidAlgebra.mapRingHom ℤ (residue red) (R.chartRepresentative chart) = Ψ₇₃ := hr.2
  rw [hΨ]
  change (quotientMulMatrix (n := 5) chartSixTail73
    (coordinateLaurentEvaluation chartSixTail73 chartSixTail73_regular Ψ₇₃).coeff).det ≠ 0
  rw [chartSix_norm73_of_factor_evaluations Ψ₇₃ h₂ h₄]
  decide

end

end GarrenBoozer.Generic.SixWitness
