import GarrenBoozer.Generic.ChartSixQuadratic113Forcing
import GarrenBoozer.Generic.FrequencyScaleSpecialization
import GarrenBoozer.Generic.LinearFirstRowInterpolation
import GarrenBoozer.Generic.ChartSixQuadratic113Columns

namespace GarrenBoozer.Generic.ChartSixQuadratic113

open LaurentPolynomial Polynomial

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

noncomputable section

private theorem doubledK (j : Fin 3) : circularLinearCoefficientRows x y S d 2 1 0 j = ⟨![![62,0],![107,0],![100,0]] j⟩ := by
  fin_cases j
  · exact doubledK0
  · exact doubledK1
  · exact doubledK2

private theorem doubledS (j : Fin 3) : circularLinearCoefficientRows x y S d 2 0 1 j = ⟨![![46,0],![3,0],![30,0]] j⟩ := by
  fin_cases j
  · exact doubledS0
  · exact doubledS1
  · exact doubledS2

set_option maxRecDepth 8192 in
theorem chartSix_actualObstructionQuadratic113 :
    coordinateLaurentEvaluation modulusTail modulusRegular (circularCanonicalObstructionRaw x y) = ⟨![96, 0]⟩ := by
  change LaurentPolynomial.eval₂ S d (circularCanonicalObstructionRaw x y) = _
  have hk : d.val^2 * (⟨![98, 0]⟩ : R) = k := by
    ext i
    fin_cases i <;> decide +kernel
  have ht : -(d.val^2 * (⟨![83, 0]⟩ : R)) = t := by
    ext i
    fin_cases i <;> decide +kernel
  simp only [circularCanonicalObstructionRaw_eval₂_coefficients,firstK,firstS,hk,ht,
    doubledK,doubledS,chartSix_actualForcing113]
  ext i
  fin_cases i <;> decide +kernel

end

end GarrenBoozer.Generic.ChartSixQuadratic113
