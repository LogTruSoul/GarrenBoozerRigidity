import GarrenBoozer.Generic.ChartFourSplitCoordinates73
import GarrenBoozer.Generic.PolynomialNormReduction
import GarrenBoozer.Generic.PressureSliceResonance
import GarrenBoozer.Generic.SymmetricWitnessInputs

namespace GarrenBoozer.Generic

open Polynomial GoodReductionRing

noncomputable section

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private abbrev F := ZMod 73
private abbrev x₇₃ := PressureWitness.coefficients (14 : F) 2
private abbrev y₇₃ : CircularCompletion F := ⟨51,35,9⟩
private abbrev Φ := CircularFrequencyChart.four.modulus x₇₃ y₇₃ 1
private abbrev Ψ := CircularFrequencyChart.four.secondMember x₇₃ y₇₃ 1 +
  circularCanonicalObstructionRaw x₇₃ y₇₃

theorem outwardPressure_modeTwo_valid_of_split_certificate
    (hΦ : Φ = C 19*monicModulus chartFourModulusTail73)
    (hΨ : ∀ d (hd : d ∈ chartFourSplitRoots73),
      LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 d (chartFourSplitRoots73_nonzero d hd)) Ψ =
        if d = 4 ∨ d = 69 then 24 else 68)
    (c : ℝ) (hc : Pressure.resonanceQuartic c 4 = 0) :
    CircularFrequencyChart.four.Valid (Pressure.outwardPressureParameters c (Pressure.pressureT c 4)) := by
  let chart := CircularFrequencyChart.four
  let red := PressureWitness.reduction PressureWitness.root73
  let scalars := PressureWitness.recurrence PressureWitness.root73 PressureWitness.goodConstants73
  let p := scalars.chartPolynomial chart
  let q := scalars.chartRepresentative chart
  let x := Pressure.outwardPressureParameters c (Pressure.pressureT c 4)
  have hx : x.Regular := by norm_num [x,Pressure.outwardPressureParameters,CircularParameters.Regular]
  have hRoot := (chart4_quartic_is_pressure_resonance c).trans hc
  let e := PressureWitness.exactReduction c hRoot
  let he := PressureWitness.exactReduction_injective c hRoot
  have hex := PressureWitness.chart_map_exact PressureWitness.root73 PressureWitness.goodConstants73 c hc chart
  have hred := PressureWitness.chart_map_residue73 chart
  dsimp only at hex hred
  have h19 : (19 : F) ≠ 0 := by decide
  refine chart.valid_of_residue_monicNorm x hx red e he p q hex.1 hex.2 chartFourModulusTail73 h19
    chartFourModulusTail73_regular (hred.1.trans hΦ) ?_
  have hmap : AddMonoidAlgebra.mapRingHom ℤ (residue red) q = Ψ := hred.2
  rw [hmap]
  change (quotientMulMatrix (n := 3) chartFourModulusTail73
    (coordinateLaurentEvaluation chartFourModulusTail73 chartFourModulusTail73_regular Ψ).coeff).det ≠ 0
  rwa [chartFour_norm73_of_scalar_values Ψ hΨ]

private theorem outwardPressure_reflectionSymmetric (c t : ℝ) :
    (Pressure.outwardPressureParameters c t).reflectionSymmetric := ⟨rfl,rfl,rfl⟩

theorem outwardPressure_modeTwo_symmetricMember_of_valid (c : ℝ)
    (h : CircularFrequencyChart.four.Valid (Pressure.outwardPressureParameters c (Pressure.pressureT c 4))) :
    realPoint (fun i : Fin 7 =>
      (Pressure.outwardPressureParameters c (Pressure.pressureT c 4)).coordinates (Fin.castLE (by decide) i)) ∈
      circularSymmetricRigidityOpen := by
  let x := Pressure.outwardPressureParameters c (Pressure.pressureT c 4)
  have hs := outwardPressure_reflectionSymmetric c (Pressure.pressureT c 4)
  exact (circularSymmetricRigidityOpen_mem x hs).2 ((circularRigidityOpen_mem x).2 ⟨.four,h⟩)

theorem circularSymmetricRigidityOpen_open_dense_of_pressure_modeTwo (c : ℝ)
    (h : CircularFrequencyChart.four.Valid (Pressure.outwardPressureParameters c (Pressure.pressureT c 4))) :
    IsOpen circularSymmetricRigidityOpen ∧ Dense circularSymmetricRigidityOpen :=
  circularSymmetricRigidityOpen_open_dense_of_witness .four _ (outwardPressure_reflectionSymmetric c _) h

end

end GarrenBoozer.Generic
