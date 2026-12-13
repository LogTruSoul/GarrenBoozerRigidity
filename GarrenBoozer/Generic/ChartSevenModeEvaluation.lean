import GarrenBoozer.Generic.LinearCoefficientSpecialization
import GarrenBoozer.Generic.RationalWitnessParameters

/-! A finite-frequency check of the first row of the actual linear recurrence
at the seven-dimensional rational witness. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

noncomputable def chartSevenFirstRowAtOne (K : Type*) [Field K] (k t : K) : K :=
  LaurentPolynomial.eval₂ (RingHom.id K) 1
    (circularLinearFrequencyRows (chartSevenParameters K) (chartSevenCompletionCandidate K) 1 k t 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_actualFirstLinearRow_at_one73 :
    chartSevenFirstRowAtOne (ZMod 73) 1 0 = 31 ∧ chartSevenFirstRowAtOne (ZMod 73) 0 1 = 45 := by
  simp only [chartSevenFirstRowAtOne,circularLinearFrequencyRows_eval₂_coefficients]
  constructor <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_actualFirstLinearRow_at_one113 :
    chartSevenFirstRowAtOne (ZMod 113) 1 0 = 11 ∧ chartSevenFirstRowAtOne (ZMod 113) 0 1 = 78 := by
  simp only [chartSevenFirstRowAtOne,circularLinearFrequencyRows_eval₂_coefficients]
  constructor <;> decide +kernel

end GarrenBoozer.Generic
