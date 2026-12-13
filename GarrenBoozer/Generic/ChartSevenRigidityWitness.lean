import GarrenBoozer.Generic.CircularChartOpen
import GarrenBoozer.Generic.ChartSevenLocalizedObstruction
import GarrenBoozer.Generic.ChartSevenObstructionRemainder73
import GarrenBoozer.Generic.ChartSevenStaticCompletion
import GarrenBoozer.Generic.ChartSevenCubicObstruction73
import GarrenBoozer.Generic.ChartSevenQuarticObstruction73

namespace GarrenBoozer.Generic

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

theorem chartSeven_valid_of_actualDet73
    (h : CircularFrequencyChart.seven.canonicalCoordinateDetRaw (chartSevenParameters (ZMod 73))
      (chartSevenCompletionCandidate _) 6 chartSeven_actualModulus73_regular ≠ 0) :
    CircularFrequencyChart.seven.Valid (chartSevenParameters ℚ) := by
  let x := chartSevenParameters ℚ
  let y := solveCircularCompletion x
  let chart := CircularFrequencyChart.seven
  have hC : chartSevenCompletionCandidate ℚ = y := chartSevenCompletionCandidate_correct
  have h₀ : (chart.modulus x y 1).coeff 0 ≠ 0 := by
    rw [← hC]
    exact chartSeven_actualModulusRat_regular
  refine ⟨chartSevenParameters_regular,h₀,?_,?_⟩
  · change (circularFrequencyChartSeven x y 1).natDegree = 7
    apply circularFrequencyChartSeven_natDegree <;>
      norm_num [x,chartSevenParameters,CircularParameters.w]
  · have hLift := chartSeven_actualCoordinateDetRat_of_residue73
      (by rwa [chartSeven_coordinateDetRaw_eq_actualQuotient73] at h)
    rw [← CircularFrequencyChart.canonicalCoordinateDetRaw_eq chart _ _ chartSevenParameters_regular]
    change CircularFrequencyChart.seven.canonicalCoordinateDetRaw x y 6 h₀ ≠ 0
    simpa only [hC] using hLift

/-- The rational witness suffices for density in all ten parameters once
the two actual factor evaluations have been certified. -/
theorem circularRigidityOpen_dense_of_chartSeven73
    (hc : coordinateLaurentEvaluation chartSevenCubicTail73 chartSevenCubicTail73_regular
      (circularCanonicalObstructionRaw (chartSevenParameters (ZMod 73))
        (chartSevenCompletionCandidate _)) = ⟨![31,52,56]⟩)
    (hq : coordinateLaurentEvaluation chartSevenQuarticTail73 chartSevenQuarticTail73_regular
      (circularCanonicalObstructionRaw (chartSevenParameters (ZMod 73))
        (chartSevenCompletionCandidate _)) = ⟨![27,44,70,70]⟩) :
    Dense circularRigidityOpen := by
  apply circularRigidityOpen_dense_of_witness .seven (chartSevenParameters ℚ)
  apply chartSeven_valid_of_actualDet73
  rw [chartSeven_actualCoordinateDet73_of_factor_evaluations hc hq]
  decide +kernel

theorem chartSeven_actualCoordinateDet73 :
    CircularFrequencyChart.seven.canonicalCoordinateDetRaw (chartSevenParameters (ZMod 73))
      (chartSevenCompletionCandidate _) 6 chartSeven_actualModulus73_regular = 67 :=
  chartSeven_actualCoordinateDet73_of_factor_evaluations
    ChartSevenCubic73.chartSeven_obstruction73_cubic_coordinates
    ChartSevenQuartic73.chartSeven_obstruction73_quartic_coordinates

theorem chartSeven_rational_valid : CircularFrequencyChart.seven.Valid (chartSevenParameters ℚ) := by
  apply chartSeven_valid_of_actualDet73
  rw [chartSeven_actualCoordinateDet73]
  decide +kernel

theorem circularRigidityOpen_dense : Dense circularRigidityOpen :=
  circularRigidityOpen_dense_of_witness .seven (chartSevenParameters ℚ) chartSeven_rational_valid

theorem circularRigidityOpen_open_dense : IsOpen circularRigidityOpen ∧ Dense circularRigidityOpen :=
  ⟨circularRigidityOpen_isOpen,circularRigidityOpen_dense⟩

end GarrenBoozer.Generic
