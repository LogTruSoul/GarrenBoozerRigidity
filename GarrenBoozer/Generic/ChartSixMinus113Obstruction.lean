import GarrenBoozer.Generic.ChartSixMinus113Forcing
import GarrenBoozer.Generic.FrequencyScaleSpecialization
import GarrenBoozer.Generic.LinearFirstRowInterpolation
import GarrenBoozer.Generic.ChartSixMinus113Columns

namespace GarrenBoozer.Generic.ChartSixMinus113

open LaurentPolynomial Polynomial

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

noncomputable section

private theorem doubledK (j : Fin 3) : circularLinearCoefficientRows x y S d 2 1 0 j = ⟨![![16,84],![24,77],![27,53]] j⟩ := by
  fin_cases j
  · exact doubledK0
  · exact doubledK1
  · exact doubledK2

private theorem doubledS (j : Fin 3) : circularLinearCoefficientRows x y S d 2 0 1 j = ⟨![![72,95],![110,20],![110,41]] j⟩ := by
  fin_cases j
  · exact doubledS0
  · exact doubledS1
  · exact doubledS2

set_option maxRecDepth 8192 in
theorem chartSix_actualObstructionMinus113 :
    coordinateLaurentEvaluation modulusTail modulusRegular (circularCanonicalObstructionRaw x y) = ⟨![13, 98]⟩ := by
  change LaurentPolynomial.eval₂ S d (circularCanonicalObstructionRaw x y) = _
  have hk : d.val^2 * (⟨![48, 52]⟩ : R) = k := by
    ext i
    fin_cases i <;> decide +kernel
  have ht : -(d.val^2 * (⟨![15, 21]⟩ : R)) = t := by
    ext i
    fin_cases i <;> decide +kernel
  simp only [circularCanonicalObstructionRaw_eval₂_coefficients,firstK,firstS,hk,ht,
    doubledK,doubledS,chartSix_actualForcing113]
  ext i
  fin_cases i <;> decide +kernel

end

end GarrenBoozer.Generic.ChartSixMinus113
