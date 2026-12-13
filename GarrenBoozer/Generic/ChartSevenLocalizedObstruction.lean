import GarrenBoozer.Generic.CircularQuadraticReduction
import GarrenBoozer.Generic.ChartSevenLocalizedModulus

namespace GarrenBoozer.Generic

open GoodReductionRing

noncomputable section

variable {p : ℕ} [Fact (Nat.Prime p)]

local notation "red" => Int.castRingHom (ZMod p)
local notation "L" => ChartSevenLocalRing p

theorem chartSevenLocalObstruction_exact (hp : ChartSevenGoodPrime p) :
    AddMonoidAlgebra.mapRingHom ℤ (chartSevenLocalExact (p := p)) (chartSevenLocalScalars hp).canonicalDet =
      circularCanonicalObstructionRaw (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) := by
  rw [CircularRecurrenceScalars.map_canonicalDet]
  let F : L →+* ℚ := chartSevenLocalExact
  let P := (chartSevenLocalScalars hp).map F
  let x := chartSevenParameters ℚ
  let y := chartSevenCompletionCandidate ℚ
  have hw : P.w = x.w := by
    simp [P,x,F,CircularRecurrenceScalars.map,chartSevenLocalScalars,CircularRecurrenceScalars.fromRing,
      chartSevenLocalExact,chartSevenParameters_pitch]
  have ha : P.eta = x.eta := by
    simp [P,x,F,CircularRecurrenceScalars.map,chartSevenLocalScalars,CircularRecurrenceScalars.fromRing,
      chartSevenLocalExact,chartSevenLocalParameters,chartSevenParameters]
  have hh : P.half = (2 : ℚ)⁻¹ := by
    simp [P,F,CircularRecurrenceScalars.map,chartSevenLocalScalars,CircularRecurrenceScalars.fromRing,
      chartSevenLocalExact]
  have hLin s k t j : P.linearRows s s⁻¹ k t j = circularLinearFrequencyRows x y s k t j := by
    apply P.linearRows_eq x y hw ha
    dsimp only
    intro a b c d
    dsimp only [P]
    rw [CircularRecurrenceScalars.map_comp]
    exact congrFun (chartSevenLocalScalars_exact hp _ _ _ a b c d) j
  change P.canonicalDet = circularCanonicalObstructionRaw x y
  apply P.canonicalDet_eq x y
  · exact fun k t j => by simpa only [inv_one] using hLin 1 k t j
  · exact fun k t j => by rw [hh]; exact hLin 2 k t j
  · intro j
    apply P.canonicalRows_eq x y hw ha hh
    dsimp only
    intro a b c d
    dsimp only [P]
    rw [CircularRecurrenceScalars.map_comp]
    exact congrFun (chartSevenLocalScalars_exact hp _ _ _ a b c d) j

theorem chartSevenLocalObstruction_residue (hp : ChartSevenGoodPrime p)
    (hPitch : (chartSevenParameters (ZMod p)).w = 2/7) :
    AddMonoidAlgebra.mapRingHom ℤ (residue red) (chartSevenLocalScalars hp).canonicalDet =
      circularCanonicalObstructionRaw (chartSevenParameters (ZMod p)) (chartSevenCompletionCandidate _) := by
  rw [CircularRecurrenceScalars.map_canonicalDet]
  let F := residue red
  let P := (chartSevenLocalScalars hp).map F
  let x := chartSevenParameters (ZMod p)
  let y := chartSevenCompletionCandidate (ZMod p)
  have hw : P.w = x.w := by
    simp [P,x,F,CircularRecurrenceScalars.map,chartSevenLocalScalars,CircularRecurrenceScalars.fromRing,hPitch]
  have ha : P.eta = x.eta := by
    simp [P,x,F,CircularRecurrenceScalars.map,chartSevenLocalScalars,CircularRecurrenceScalars.fromRing,
      chartSevenLocalParameters,chartSevenParameters]
  have hh : P.half = (2 : ZMod p)⁻¹ := by
    simp [P,F,CircularRecurrenceScalars.map,chartSevenLocalScalars,CircularRecurrenceScalars.fromRing]
  have hLin s k t j : P.linearRows s s⁻¹ k t j = circularLinearFrequencyRows x y s k t j := by
    apply P.linearRows_eq x y hw ha
    dsimp only
    intro a b c d
    dsimp only [P]
    rw [CircularRecurrenceScalars.map_comp]
    exact congrFun (chartSevenLocalScalars_residue hp hPitch _ _ _ a b c d) j
  change P.canonicalDet = circularCanonicalObstructionRaw x y
  apply P.canonicalDet_eq x y
  · exact fun k t j => by simpa only [inv_one] using hLin 1 k t j
  · exact fun k t j => by rw [hh]; exact hLin 2 k t j
  · intro j
    apply P.canonicalRows_eq x y hw ha hh
    dsimp only
    intro a b c d
    dsimp only [P]
    rw [CircularRecurrenceScalars.map_comp]
    exact congrFun (chartSevenLocalScalars_residue hp hPitch _ _ _ a b c d) j

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

theorem chartSeven_actualModulusRat_regular :
    (CircularFrequencyChart.seven.modulus (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1).coeff 0 ≠ 0 := by
  intro h
  apply chartSeven_exactModulusTail_zero_ne
  change (circularFrequencyChartSeven (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1).coeff 0 = 0 at h
  simp [chartSevenExactModulusTail,normalizedFrequencyCoefficients,h]

/-- Once the actual mod 73 obstruction coordinates are checked, the
same physical recurrence gives the characteristic-zero norm witness. -/
theorem chartSeven_actualCoordinateDetRat_of_residue73
    (hNorm : (quotientMulMatrix chartSevenCandidateModulusTail73
      (coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular
        (circularSignedLinearMinor (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 2+
          circularCanonicalObstructionRaw (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _))).coeff).det ≠ 0) :
    (CircularFrequencyChart.seven).canonicalCoordinateDetRaw (chartSevenParameters ℚ)
      (chartSevenCompletionCandidate ℚ) 6 chartSeven_actualModulusRat_regular ≠ 0 := by
  let x := chartSevenParameters ℚ
  let y := chartSevenCompletionCandidate ℚ
  let g := chartSevenLocalMinor 2+(chartSevenLocalScalars chartSevenGoodPrime73).canonicalDet
  have he : AddMonoidAlgebra.mapRingHom ℤ (chartSevenLocalExact (p := 73)) g =
      circularSignedLinearMinor x y 1 2+circularCanonicalObstructionRaw x y := by
    rw [show g = _ from rfl,map_add,chartSevenLocalMinor_exact,chartSevenLocalObstruction_exact]
  have h73 : (AddMonoidAlgebra.mapRingHom ℤ (residue (Int.castRingHom (ZMod 73)))) g =
      circularSignedLinearMinor (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 2+
        circularCanonicalObstructionRaw (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) := by
    rw [show g = _ from rfl,map_add,chartSevenLocalMinor_residue,
      chartSevenLocalObstruction_residue _ chartSevenParameters_good73.2.1]
  change (quotientMulMatrix chartSevenExactModulusTail
    (coordinateLaurentEvaluation chartSevenExactModulusTail chartSeven_exactModulusTail_zero_ne
      (circularSignedLinearMinor x y 1 2+circularCanonicalObstructionRaw x y)).coeff).det ≠ 0
  rw [← he]
  apply chartSeven_coordinateNorm_lift73
  rwa [h73]

end

end GarrenBoozer.Generic
