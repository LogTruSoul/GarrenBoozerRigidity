import GarrenBoozer.Generic.ChartSixRealMembership73
import GarrenBoozer.Generic.SixWitnessAffineCompletion
import GarrenBoozer.Generic.ChartSixRawStatic73

namespace GarrenBoozer.Generic.SixWitness

open WitnessData

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private abbrev x := coefficients (8 : ZMod 73) 26

theorem completion_actual73 : solveCircularCompletion x = ⟨64,14,42⟩ :=
  completion73_of_staticRows ChartSixQuadratic73.chartSix_staticRows73

theorem chartSix_actualConstant73_regular_atSolved :
    (CircularFrequencyChart.six.modulus x (solveCircularCompletion x) 1).coeff 0 ≠ 0 := by
  rw [completion_actual73]
  exact chartSix_actualConstant73_regular

theorem chartSix_actualCoordinateDet73_atSolved :
    CircularFrequencyChart.six.canonicalCoordinateDetRaw x (solveCircularCompletion x) 5
      chartSix_actualConstant73_regular_atSolved = 61 := by
  have h (y : CircularCompletion (ZMod 73)) (h₀ : (CircularFrequencyChart.six.modulus x y 1).coeff 0 ≠ 0)
      (hy : y = ⟨64,14,42⟩) : CircularFrequencyChart.six.canonicalCoordinateDetRaw x y 5 h₀ = 61 := by
    subst y
    exact chartSix_actualCoordinateDet73_atCandidate
  exact h _ _ completion_actual73

theorem chartSix_real_valid (a : ℝ) (ha : Pressure.evalInt a chart6WitnessQuartic = 0) :
    CircularFrequencyChart.six.Valid
      (coefficients a (Pressure.evalInt a chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ))) :=
  valid_of_verified_obstruction73 completion_actual73 a ha

end GarrenBoozer.Generic.SixWitness
