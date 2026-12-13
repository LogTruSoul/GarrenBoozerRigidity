import GarrenBoozer.Generic.ChartSixLinear113
import GarrenBoozer.Generic.ChartSixQuadratic113Obstruction
import GarrenBoozer.Generic.ChartSixPlus113Obstruction
import GarrenBoozer.Generic.ChartSixMinus113Obstruction
import GarrenBoozer.Generic.ChartSixRawStatic113
import GarrenBoozer.Generic.PolynomialNormReduction
import GarrenBoozer.Generic.SixWitnessAffineCompletion

namespace GarrenBoozer.Generic

open Polynomial

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev F := ZMod 113
private abbrev x := SixWitness.coefficients (42 : F) 60
private abbrev y : CircularCompletion F := ⟨22,74,112⟩
private abbrev Φ := CircularFrequencyChart.six.modulus x y 1
private abbrev Q := circularCanonicalObstructionRaw x y
private abbrev Ψ := CircularFrequencyChart.six.secondMember x y 1+Q

theorem chartSix_actualConstant113 : Φ.coeff 0 = 8 := by
  have h := congrArg (fun p : Polynomial F => p.coeff 0) chartSix_actualModulus113
  change Φ.coeff 0 = (C (41 : F)*monicModulus chartSixTail113).coeff 0 at h
  rw [coeff_C_mul,monicModulus_coeff_zero] at h
  exact h.trans (by decide +kernel)

private theorem constant_regular : Φ.coeff 0 ≠ 0 := by
  rw [chartSix_actualConstant113]
  decide

local macro "check_base" : tactic => `(tactic| (
  rw [show CircularFrequencyChart.six.secondMember x y 1 = _ from chartSix_actualSecondMember113,
      coordinateLaurentEvaluation, LaurentPolynomial.eval₂_toLaurent]
  simp only [chartSixEvenBase113,lowPolynomial,eval₂_finsetSum,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
  ext i
  fin_cases i <;> decide +kernel))

private theorem base₂ :
    coordinateLaurentEvaluation chartSixQuadraticTail113 chartSixQuadraticTail113_regular
      (CircularFrequencyChart.six.secondMember x y 1) = 0 := by
  check_base

private theorem basePlus :
    coordinateLaurentEvaluation chartSixPlusTail113 chartSixPlusTail113_regular
      (CircularFrequencyChart.six.secondMember x y 1) = ⟨![55,2]⟩ := by
  check_base

private theorem baseMinus :
    coordinateLaurentEvaluation chartSixMinusTail113 chartSixMinusTail113_regular
      (CircularFrequencyChart.six.secondMember x y 1) = ⟨![55,111]⟩ := by
  check_base

theorem chartSix_combinedQuadratic113 :
    coordinateLaurentEvaluation chartSixQuadraticTail113 chartSixQuadraticTail113_regular Ψ = ⟨![96,0]⟩ := by
  change coordinateLaurentEvaluation _ _ (CircularFrequencyChart.six.secondMember x y 1+Q) = _
  have hQ : coordinateLaurentEvaluation chartSixQuadraticTail113 chartSixQuadraticTail113_regular Q =
      ⟨![96,0]⟩ := ChartSixQuadratic113.chartSix_actualObstructionQuadratic113
  rw [map_add,base₂,hQ,zero_add]

theorem chartSix_combinedPlus113 :
    coordinateLaurentEvaluation chartSixPlusTail113 chartSixPlusTail113_regular Ψ = ⟨![68,17]⟩ := by
  change coordinateLaurentEvaluation _ _ (CircularFrequencyChart.six.secondMember x y 1+Q) = _
  rw [map_add,basePlus,show coordinateLaurentEvaluation chartSixPlusTail113
    chartSixPlusTail113_regular Q = _ from ChartSixPlus113.chartSix_actualObstructionPlus113]
  ext i
  fin_cases i <;> decide +kernel

theorem chartSix_combinedMinus113 :
    coordinateLaurentEvaluation chartSixMinusTail113 chartSixMinusTail113_regular Ψ = ⟨![68,96]⟩ := by
  change coordinateLaurentEvaluation _ _ (CircularFrequencyChart.six.secondMember x y 1+Q) = _
  rw [map_add,baseMinus,show coordinateLaurentEvaluation chartSixMinusTail113
    chartSixMinusTail113_regular Q = _ from ChartSixMinus113.chartSix_actualObstructionMinus113]
  ext i
  fin_cases i <;> decide +kernel

private theorem norm_at_candidate :
    CircularFrequencyChart.six.canonicalCoordinateDetRaw x y 5 constant_regular = 8 := by
  have hp : Φ = C 41*monicModulus chartSixTail113 := chartSix_actualModulus113
  have h₀ : (C (41 : F)*monicModulus chartSixTail113).coeff 0 ≠ 0 := by
    rw [← hp]
    exact constant_regular
  calc
    _ = polynomialCoordinateNorm Φ 5 constant_regular Ψ := rfl
    _ = polynomialCoordinateNorm (C 41*monicModulus chartSixTail113) 5 h₀ Ψ :=
      polynomialCoordinateNorm_congr 5 _ _ hp rfl
    _ = _ := (polynomialCoordinateNorm_C_mul_monicModulus chartSixTail113 (by decide)
      chartSixTail113_regular h₀ Ψ).trans
        (chartSix_norm113_of_factor_evaluations Ψ chartSix_combinedQuadratic113
          chartSix_combinedPlus113 chartSix_combinedMinus113)

theorem chartSix_completion_actual113 : solveCircularCompletion x = y :=
  SixWitness.completion113_of_staticRows ChartSixQuadratic113.chartSix_staticRows113

theorem chartSix_actualConstant113_regular_atSolved :
    (CircularFrequencyChart.six.modulus x (solveCircularCompletion x) 1).coeff 0 ≠ 0 := by
  rw [chartSix_completion_actual113]
  exact constant_regular

theorem chartSix_actualCoordinateDet113_atSolved :
    CircularFrequencyChart.six.canonicalCoordinateDetRaw x (solveCircularCompletion x) 5
      chartSix_actualConstant113_regular_atSolved = 8 := by
  have h (z : CircularCompletion F) (h₀ : (CircularFrequencyChart.six.modulus x z 1).coeff 0 ≠ 0)
      (hz : z = y) : CircularFrequencyChart.six.canonicalCoordinateDetRaw x z 5 h₀ = 8 := by
    subst z
    exact norm_at_candidate
  exact h _ _ chartSix_completion_actual113

end

end GarrenBoozer.Generic

#print axioms GarrenBoozer.Generic.chartSix_completion_actual113
#print axioms GarrenBoozer.Generic.chartSix_actualCoordinateDet113_atSolved
