import GarrenBoozer.Generic.ChartFourLinear113
import GarrenBoozer.Generic.ChartFourObstruction113
import GarrenBoozer.Generic.ChartFourSplitCoordinates113
import GarrenBoozer.Generic.PolynomialNormReduction

namespace GarrenBoozer.Generic

open Polynomial

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev F₁₁₃ := ZMod 113
private abbrev x := PressureWitness.coefficients (59 : F₁₁₃) 87
private abbrev y : CircularCompletion F₁₁₃ := ⟨108,7,51⟩
private abbrev Φ := CircularFrequencyChart.four.modulus x y 1
private abbrev Ψ := CircularFrequencyChart.four.secondMember x y 1+circularCanonicalObstructionRaw x y

theorem chartFour_actualConstant113 : Φ.coeff 0 = 111 := by
  have h := congrArg (fun p : Polynomial F₁₁₃ => p.coeff 0) chartFour_actual_modulus113
  change Φ.coeff 0 = (C (88 : F₁₁₃)*monicModulus chartFourModulusTail113).coeff 0 at h
  rw [coeff_C_mul,monicModulus_coeff_zero] at h
  exact h.trans (by decide +kernel)

theorem chartFour_actualConstant113_regular : Φ.coeff 0 ≠ 0 := by
  rw [chartFour_actualConstant113]
  decide

theorem chartFour_actualCoordinateDet113_of_obstruction
    (hQ : ∀ d (hd : d ∈ chartFourSplitRoots113),
      LaurentPolynomial.eval₂ (RingHom.id F₁₁₃) (Units.mk0 d (chartFourSplitRoots113_nonzero d hd))
        (circularCanonicalObstructionRaw x y) = if d = 20 ∨ d = 93 then 39 else 97) :
    CircularFrequencyChart.four.canonicalCoordinateDetRaw x y 3 chartFour_actualConstant113_regular = 26 := by
  have h₀ : (C (88 : F₁₁₃)*monicModulus chartFourModulusTail113).coeff 0 ≠ 0 := by
    rw [← chartFour_actual_modulus113]
    exact chartFour_actualConstant113_regular
  have hΨ (d : F₁₁₃) (hd : d ∈ chartFourSplitRoots113) :
      LaurentPolynomial.eval₂ (RingHom.id F₁₁₃) (Units.mk0 d (chartFourSplitRoots113_nonzero d hd)) Ψ =
        if d = 20 ∨ d = 93 then 12 else 97 := by
    change LaurentPolynomial.eval₂ _ _ (CircularFrequencyChart.four.secondMember x y 1+
      circularCanonicalObstructionRaw x y) = _
    rw [map_add,chartFour_actual_secondMember113 d hd,hQ d hd]
    split_ifs <;> decide +kernel
  calc
    _ = polynomialCoordinateNorm Φ 3 chartFour_actualConstant113_regular Ψ := rfl
    _ = polynomialCoordinateNorm (C 88*monicModulus chartFourModulusTail113) 3 h₀ Ψ :=
      polynomialCoordinateNorm_congr 3 _ _ chartFour_actual_modulus113 rfl
    _ = _ := (polynomialCoordinateNorm_C_mul_monicModulus chartFourModulusTail113 (by decide)
      chartFourModulusTail113_regular h₀ Ψ).trans (chartFour_norm113_of_scalar_values Ψ hΨ)

theorem chartFour_actualConstant113_regular_atSolved :
    (CircularFrequencyChart.four.modulus x (solveCircularCompletion x) 1).coeff 0 ≠ 0 := by
  rw [PressureWitness.completion113]
  exact chartFour_actualConstant113_regular

theorem chartFour_actualCoordinateDet113_atSolved :
    CircularFrequencyChart.four.canonicalCoordinateDetRaw x (solveCircularCompletion x) 3
      chartFour_actualConstant113_regular_atSolved = 26 := by
  have h (z : CircularCompletion F₁₁₃) (h₀ : (CircularFrequencyChart.four.modulus x z 1).coeff 0 ≠ 0)
      (hz : z = y) : CircularFrequencyChart.four.canonicalCoordinateDetRaw x z 3 h₀ = 26 := by
    subst z
    exact chartFour_actualCoordinateDet113_of_obstruction chartFour_actual_obstruction113
  exact h _ _ PressureWitness.completion113

end

end GarrenBoozer.Generic
