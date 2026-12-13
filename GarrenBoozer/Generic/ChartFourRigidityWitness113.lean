import GarrenBoozer.Generic.ChartFourWitness113

namespace GarrenBoozer.Generic

open Polynomial GoodReductionRing

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev F := ZMod 113
private abbrev x₁₁₃ := PressureWitness.coefficients (59 : F) 87
private abbrev y₁₁₃ := solveCircularCompletion x₁₁₃
private abbrev Φ := CircularFrequencyChart.four.modulus x₁₁₃ y₁₁₃ 1
private abbrev Ψ := CircularFrequencyChart.four.secondMember x₁₁₃ y₁₁₃ 1 +
  circularCanonicalObstructionRaw x₁₁₃ y₁₁₃

/-- The characteristic-113 norm certificate independently certifies the
four-dimensional chart at each real mode-two pressure root. -/
theorem outwardPressure_modeTwo_valid_of_coordinate_certificate113
    (hΦ : CircularFrequencyChart.four.modulus x₁₁₃ ⟨108,7,51⟩ 1 =
      C 88 * monicModulus chartFourModulusTail113)
    (h₀ : Φ.coeff 0 ≠ 0)
    (hN : CircularFrequencyChart.four.canonicalCoordinateDetRaw x₁₁₃ y₁₁₃ 3 h₀ = 26)
    (c : ℝ) (hc : Pressure.resonanceQuartic c 4 = 0) :
    CircularFrequencyChart.four.Valid (Pressure.outwardPressureParameters c (Pressure.pressureT c 4)) := by
  let chart := CircularFrequencyChart.four
  let red := PressureWitness.reduction PressureWitness.root113
  let scalars := PressureWitness.recurrence PressureWitness.root113 PressureWitness.goodConstants113
  let p := scalars.chartPolynomial chart
  let q := scalars.chartRepresentative chart
  let x := Pressure.outwardPressureParameters c (Pressure.pressureT c 4)
  have hx : x.Regular := by norm_num [x,Pressure.outwardPressureParameters,CircularParameters.Regular]
  have hRoot := (chart4_quartic_is_pressure_resonance c).trans hc
  let e := PressureWitness.exactReduction c hRoot
  let he := PressureWitness.exactReduction_injective c hRoot
  have hex := PressureWitness.chart_map_exact PressureWitness.root113 PressureWitness.goodConstants113 c hc chart
  have hRed := PressureWitness.chart_map_residue113 chart
  dsimp only at hex hRed
  have hY : y₁₁₃ = (⟨108,7,51⟩ : CircularCompletion F) := PressureWitness.completion113
  have hp : p.map (residue red) = Φ := hRed.1.trans
    (congrArg (fun y => chart.modulus x₁₁₃ y 1) hY.symm)
  have hq : AddMonoidAlgebra.mapRingHom ℤ (residue red) q = Ψ := hRed.2.trans
    (congrArg (fun y => chart.secondMember x₁₁₃ y 1 + circularCanonicalObstructionRaw x₁₁₃ y) hY.symm)
  have hp₀ : (p.map (residue red)).coeff 0 ≠ 0 := by rw [hp]; exact h₀
  have hdeg : (p.map (residue red)).natDegree = chart.degreeIndex + 1 := by
    change (p.map (residue red)).natDegree = 4
    rw [hRed.1.trans hΦ, natDegree_C_mul (by decide : (88 : F) ≠ 0), monicModulus_natDegree]
  refine chart.valid_of_localizedNorm x hx red e he p q hex.1 hex.2 hdeg hp₀ ?_
  have hNorm : polynomialCoordinateNorm (p.map (residue red)) 3 hp₀
      (AddMonoidAlgebra.mapRingHom ℤ (residue red) q) = 26 :=
    (polynomialCoordinateNorm_congr 3 hp₀ h₀ hp hq).trans hN
  change polynomialCoordinateNorm (p.map (residue red)) 3 hp₀
    (AddMonoidAlgebra.mapRingHom ℤ (residue red) q) ≠ 0
  rw [hNorm]
  decide

/-- The actual characteristic-113 recurrence certifies the four-dimensional
chart at both real pressure mode-two resonances. -/
theorem outwardPressure_modeTwo_valid_mod113 (c : ℝ) (hc : Pressure.resonanceQuartic c 4 = 0) :
    CircularFrequencyChart.four.Valid (Pressure.outwardPressureParameters c (Pressure.pressureT c 4)) :=
  outwardPressure_modeTwo_valid_of_coordinate_certificate113 chartFour_actual_modulus113
    chartFour_actualConstant113_regular_atSolved chartFour_actualCoordinateDet113_atSolved c hc

end

end GarrenBoozer.Generic

#print axioms GarrenBoozer.Generic.outwardPressure_modeTwo_valid_mod113
