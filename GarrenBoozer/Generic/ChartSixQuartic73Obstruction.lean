import GarrenBoozer.Generic.ChartSixQuartic73Forcing
import GarrenBoozer.Generic.FrequencyScaleSpecialization
import GarrenBoozer.Generic.LinearFirstRowInterpolation
import GarrenBoozer.Generic.ChartSixQuartic73Columns

namespace GarrenBoozer.Generic.ChartSixQuartic73

open LaurentPolynomial Polynomial

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

noncomputable section

private theorem doubledK (j : Fin 3) : circularLinearCoefficientRows x y S d 2 1 0 j = ⟨![![36,0,60,0],![45,0,3,0],![36,0,8,0]] j⟩ := by
  fin_cases j
  · exact doubledK0
  · exact doubledK1
  · exact doubledK2

private theorem doubledS (j : Fin 3) : circularLinearCoefficientRows x y S d 2 0 1 j = ⟨![![64,0,29,0],![13,0,65,0],![41,0,13,0]] j⟩ := by
  fin_cases j
  · exact doubledS0
  · exact doubledS1
  · exact doubledS2

set_option maxRecDepth 8192 in
theorem chartSix_actualObstructionQuartic73 :
    coordinateLaurentEvaluation modulusTail modulusRegular (circularCanonicalObstructionRaw x y) = ⟨![36, 0, 7, 0]⟩ := by
  change LaurentPolynomial.eval₂ S d (circularCanonicalObstructionRaw x y) = _
  have hk : d.val^2 * (⟨![64, 0, 62, 0]⟩ : R) = k := by
    ext i
    fin_cases i <;> decide +kernel
  have ht : -(d.val^2 * (⟨![36, 0, 15, 0]⟩ : R)) = t := by
    ext i
    fin_cases i <;> decide +kernel
  simp only [circularCanonicalObstructionRaw_eval₂_coefficients,firstK,firstS,hk,ht,
    doubledK,doubledS,chartSix_actualForcing73]
  ext i
  fin_cases i <;> decide +kernel

end

end GarrenBoozer.Generic.ChartSixQuartic73
