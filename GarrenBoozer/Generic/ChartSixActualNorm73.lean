import GarrenBoozer.Generic.ChartSixLinear73
import GarrenBoozer.Generic.ChartSixQuadratic73Obstruction
import GarrenBoozer.Generic.ChartSixQuartic73Obstruction
import GarrenBoozer.Generic.PolynomialNormReduction

namespace GarrenBoozer.Generic

open Polynomial

noncomputable section

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private abbrev F := ZMod 73
private abbrev x := Chart6LinearK0F73.x
private abbrev y := Chart6LinearK0F73.y
private abbrev Φ := CircularFrequencyChart.six.modulus x y 1
private abbrev Q := circularCanonicalObstructionRaw x y
private abbrev Ψ := CircularFrequencyChart.six.secondMember x y 1+Q

theorem chartSix_actualConstant73 : Φ.coeff 0 = 50 := by
  have h := congrArg (fun p : Polynomial F => p.coeff 0) chartSix_actualModulus73
  change Φ.coeff 0 = (C (26 : F)*monicModulus chartSixTail73).coeff 0 at h
  rw [coeff_C_mul,monicModulus_coeff_zero] at h
  exact h.trans (by decide +kernel)

theorem chartSix_actualConstant73_regular : Φ.coeff 0 ≠ 0 := by
  rw [chartSix_actualConstant73]
  decide

set_option maxRecDepth 8192 in
private theorem baseQuadratic :
    coordinateLaurentEvaluation chartSixQuadraticTail73 chartSixQuadraticTail73_regular
      (CircularFrequencyChart.six.secondMember x y 1) = 0 := by
  rw [chartSix_actualSecondMember73,coordinateLaurentEvaluation,LaurentPolynomial.eval₂_toLaurent]
  simp only [chartSixEvenBase73,lowPolynomial,eval₂_finsetSum,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem baseQuartic :
    coordinateLaurentEvaluation chartSixQuarticTail73 chartSixQuarticTail73_regular
      (CircularFrequencyChart.six.secondMember x y 1) = ⟨![67,0,6,0]⟩ := by
  rw [chartSix_actualSecondMember73,coordinateLaurentEvaluation,LaurentPolynomial.eval₂_toLaurent]
  simp only [chartSixEvenBase73,lowPolynomial,eval₂_finsetSum,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

theorem chartSixCombinedQuadratic73
    (h : coordinateLaurentEvaluation chartSixQuadraticTail73 chartSixQuadraticTail73_regular Q = ⟨![53,0]⟩) :
    coordinateLaurentEvaluation chartSixQuadraticTail73 chartSixQuadraticTail73_regular Ψ = ⟨![53,0]⟩ := by
  change coordinateLaurentEvaluation _ _ (CircularFrequencyChart.six.secondMember x y 1+Q) = _
  rw [map_add,baseQuadratic,h,zero_add]

theorem chartSixCombinedQuartic73
    (h : coordinateLaurentEvaluation chartSixQuarticTail73 chartSixQuarticTail73_regular Q = ⟨![36,0,7,0]⟩) :
    coordinateLaurentEvaluation chartSixQuarticTail73 chartSixQuarticTail73_regular Ψ = ⟨![30,0,13,0]⟩ := by
  change coordinateLaurentEvaluation _ _ (CircularFrequencyChart.six.secondMember x y 1+Q) = _
  rw [map_add,baseQuartic,h]
  ext i
  fin_cases i <;> decide +kernel

theorem chartSix_actualCoordinateDet73_of_obstruction
    (h₂ : coordinateLaurentEvaluation chartSixQuadraticTail73 chartSixQuadraticTail73_regular Q = ⟨![53,0]⟩)
    (h₄ : coordinateLaurentEvaluation chartSixQuarticTail73 chartSixQuarticTail73_regular Q = ⟨![36,0,7,0]⟩) :
    CircularFrequencyChart.six.canonicalCoordinateDetRaw x y 5 chartSix_actualConstant73_regular = 61 := by
  have hp : Φ = C 26*monicModulus chartSixTail73 := chartSix_actualModulus73
  have h₀ : (C (26 : F)*monicModulus chartSixTail73).coeff 0 ≠ 0 := by
    rw [← hp]
    exact chartSix_actualConstant73_regular
  calc
    _ = polynomialCoordinateNorm Φ 5 chartSix_actualConstant73_regular Ψ := rfl
    _ = polynomialCoordinateNorm (C 26*monicModulus chartSixTail73) 5 h₀ Ψ :=
      polynomialCoordinateNorm_congr 5 _ _ hp rfl
    _ = _ := (polynomialCoordinateNorm_C_mul_monicModulus chartSixTail73 (by decide)
      chartSixTail73_regular h₀ Ψ).trans
      (chartSix_norm73_of_factor_evaluations Ψ (chartSixCombinedQuadratic73 h₂) (chartSixCombinedQuartic73 h₄))

theorem chartSix_actualCoordinateDet73_atCandidate :
    CircularFrequencyChart.six.canonicalCoordinateDetRaw x y 5 chartSix_actualConstant73_regular = 61 :=
  chartSix_actualCoordinateDet73_of_obstruction
    ChartSixQuadratic73.chartSix_actualObstructionQuadratic73
    ChartSixQuartic73.chartSix_actualObstructionQuartic73

end

end GarrenBoozer.Generic
