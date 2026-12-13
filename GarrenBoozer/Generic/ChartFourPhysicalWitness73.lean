import GarrenBoozer.Generic.ChartFourLinear73
import GarrenBoozer.Generic.ChartFourObstruction73
import GarrenBoozer.Generic.ChartFourRigidityWitness

namespace GarrenBoozer.Generic

open Polynomial

noncomputable section

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private abbrev F₇₃ := ZMod 73
private abbrev x₇₃ := PressureWitness.coefficients (14 : F₇₃) 2
private abbrev y₇₃ : CircularCompletion F₇₃ := ⟨51,35,9⟩
private abbrev Φ := CircularFrequencyChart.four.modulus x₇₃ y₇₃ 1
private abbrev Ψ := CircularFrequencyChart.four.secondMember x₇₃ y₇₃ 1+circularCanonicalObstructionRaw x₇₃ y₇₃

private theorem representative73 (d : F₇₃) (hd : d ∈ chartFourSplitRoots73) :
    LaurentPolynomial.eval₂ (RingHom.id F₇₃) (Units.mk0 d (chartFourSplitRoots73_nonzero d hd)) Ψ =
      if d = 4 ∨ d = 69 then 24 else 68 := by
  change LaurentPolynomial.eval₂ (RingHom.id F₇₃) (Units.mk0 d (chartFourSplitRoots73_nonzero d hd))
    (CircularFrequencyChart.four.secondMember x₇₃ y₇₃ 1+circularCanonicalObstructionRaw x₇₃ y₇₃) = _
  rw [map_add,chartFour_actual_secondMember73 d hd,chartFour_actual_obstruction73 d hd]
  split_ifs <;> decide +kernel

theorem chartFour_actualConstant73 : Φ.coeff 0 = 25 := by
  have h := congrArg (fun p : Polynomial F₇₃ => p.coeff 0) chartFour_actual_modulus73
  change Φ.coeff 0 = (C (19 : F₇₃)*monicModulus chartFourModulusTail73).coeff 0 at h
  rw [coeff_C_mul,monicModulus_coeff_zero] at h
  exact h.trans (by decide +kernel)

theorem chartFour_actualConstant73_regular : Φ.coeff 0 ≠ 0 := by
  rw [chartFour_actualConstant73]
  decide

theorem chartFour_actualCoordinateDet73 :
    CircularFrequencyChart.four.canonicalCoordinateDetRaw x₇₃ y₇₃ 3 chartFour_actualConstant73_regular = 19 := by
  have h₀ : (C (19 : F₇₃)*monicModulus chartFourModulusTail73).coeff 0 ≠ 0 := by
    rw [← chartFour_actual_modulus73]
    exact chartFour_actualConstant73_regular
  calc
    _ = polynomialCoordinateNorm Φ 3 chartFour_actualConstant73_regular Ψ := rfl
    _ = polynomialCoordinateNorm (C 19*monicModulus chartFourModulusTail73) 3 h₀ Ψ :=
      polynomialCoordinateNorm_congr 3 _ _ chartFour_actual_modulus73 rfl
    _ = _ := (polynomialCoordinateNorm_C_mul_monicModulus chartFourModulusTail73 (by decide)
      chartFourModulusTail73_regular h₀ Ψ).trans (chartFour_norm73_of_scalar_values Ψ representative73)

theorem outwardPressure_modeTwo_valid (c : ℝ) (hc : Pressure.resonanceQuartic c 4 = 0) :
    CircularFrequencyChart.four.Valid (Pressure.outwardPressureParameters c (Pressure.pressureT c 4)) :=
  outwardPressure_modeTwo_valid_of_split_certificate chartFour_actual_modulus73 representative73 c hc

theorem outwardPressure_modeTwo_resonant_member (c : ℝ) (hc : Pressure.resonanceQuartic c 4 = 0) :
    let x := Pressure.outwardPressureParameters c (Pressure.pressureT c 4)
    realPoint x.coordinates ∈ circularRigidityOpen ∧
      (∃ k τ : ℂ, (k ≠ 0 ∨ τ ≠ 0) ∧ CircularFirstModeRows x (solveCircularCompletion x) 2 (by decide) k τ) :=
  ⟨(circularRigidityOpen_mem _).2 ⟨.four,outwardPressure_modeTwo_valid c hc⟩,
    outwardPressure_modeTwo_actualKernel c hc⟩

theorem circularSymmetricRigidityOpen_open_dense :
    IsOpen circularSymmetricRigidityOpen ∧ Dense circularSymmetricRigidityOpen := by
  obtain ⟨c,hc⟩ := PressureWitness.exists_pressure_modeTwo_root
  exact circularSymmetricRigidityOpen_open_dense_of_pressure_modeTwo c (outwardPressure_modeTwo_valid c hc)

end

end GarrenBoozer.Generic
