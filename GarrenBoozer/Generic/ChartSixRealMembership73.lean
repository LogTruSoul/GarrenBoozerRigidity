import GarrenBoozer.Generic.ChartSixActualNorm73
import GarrenBoozer.Generic.ChartSixRigidityWitness

namespace GarrenBoozer.Generic.SixWitness

open WitnessData

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

/-- The actual two factor remainders give chart membership at every real
root of the witness quartic once the finite-field completion is identified. -/
theorem valid_of_verified_obstruction73
    (hComplete : solveCircularCompletion (coefficients (8 : ZMod 73) 26) = ⟨64,14,42⟩)
    (a : ℝ) (ha : Pressure.evalInt a chart6WitnessQuartic = 0) :
    CircularFrequencyChart.six.Valid
      (coefficients a (Pressure.evalInt a chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ))) := by
  let x := coefficients (8 : ZMod 73) 26
  let y := solveCircularCompletion x
  have hy : y = ⟨64,14,42⟩ := hComplete
  apply valid_of_factor_certificate73 _ _ _ a ha
  · change CircularFrequencyChart.six.modulus x y 1 = _
    rw [hy]
    exact chartSix_actualModulus73
  · change coordinateLaurentEvaluation chartSixQuadraticTail73 chartSixQuadraticTail73_regular
      (CircularFrequencyChart.six.secondMember x y 1 + circularCanonicalObstructionRaw x y) = _
    rw [hy]
    exact chartSixCombinedQuadratic73 ChartSixQuadratic73.chartSix_actualObstructionQuadratic73
  · change coordinateLaurentEvaluation chartSixQuarticTail73 chartSixQuarticTail73_regular
      (CircularFrequencyChart.six.secondMember x y 1 + circularCanonicalObstructionRaw x y) = _
    rw [hy]
    exact chartSixCombinedQuartic73 ChartSixQuartic73.chartSix_actualObstructionQuartic73

end GarrenBoozer.Generic.SixWitness
