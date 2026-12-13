import GarrenBoozer.Generic.CircularPivots
import Mathlib.Algebra.Field.ZMod

namespace GarrenBoozer.Generic

/-! Input point and scalar denominator checks for the seven-dimensional
frequency chart of Appendix A. -/

def chartSevenParameters (K : Type*) [Field K] : CircularParameters K :=
  ⟨-1/9, 881/2800, 4/5, 3, 5, 1, 2, 1, 3, 2⟩

def chartSevenCompletionCandidate (K : Type*) [Field K] : CircularCompletion K :=
  ⟨-396898/509985, -4290008416620495351409/1038591029113640997750,
    -13711858586433008371631/969351627172731597900⟩

theorem chartSevenParameters_regular : (chartSevenParameters ℚ).Regular := by
  norm_num [chartSevenParameters, CircularParameters.Regular]

theorem chartSevenParameters_pitch : (chartSevenParameters ℚ).w = 2/7 := by
  norm_num [chartSevenParameters, CircularParameters.w]

theorem chartSevenCompletion_mean :
    (solveCircularCompletion (chartSevenParameters ℚ)).mean =
      (chartSevenCompletionCandidate ℚ).mean := by
  let x := chartSevenParameters ℚ
  let y := solveCircularCompletion x
  have h := solveCircularCompletion_quadratic x chartSevenParameters_regular
  have hz := constantQuadraticRow_formula x y chartSevenParameters_regular
  change circularConstantRows x y 0 = 0 at h
  rw [h] at hz
  change y.mean = (-396898/509985 : ℚ)
  norm_num [x, chartSevenParameters, CircularParameters.w] at hz
  linarith

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

theorem chartSevenParameters_good73 :
    (chartSevenParameters (ZMod 73)).Regular ∧
      (chartSevenParameters (ZMod 73)).w = 2/7 ∧
      (chartSevenParameters (ZMod 73)).alpha ≠ 0 ∧
      (chartSevenParameters (ZMod 73)).gamma.det ≠ 0 ∧
      ((509985 : ZMod 73) * 1038591029113640997750 * 969351627172731597900) ≠ 0 := by
  constructor
  · unfold CircularParameters.Regular
    decide +kernel
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · rw [Matrix.det_fin_two]
      decide +kernel
    · decide +kernel

theorem chartSevenParameters_good113 :
    (chartSevenParameters (ZMod 113)).Regular ∧
      (chartSevenParameters (ZMod 113)).w = 2/7 ∧
      (chartSevenParameters (ZMod 113)).alpha ≠ 0 ∧
      (chartSevenParameters (ZMod 113)).gamma.det ≠ 0 ∧
      ((509985 : ZMod 113) * 1038591029113640997750 * 969351627172731597900) ≠ 0 := by
  constructor
  · unfold CircularParameters.Regular
    decide +kernel
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · rw [Matrix.det_fin_two]
      decide +kernel
    · decide +kernel

end GarrenBoozer.Generic
