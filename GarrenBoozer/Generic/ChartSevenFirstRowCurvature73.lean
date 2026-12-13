import GarrenBoozer.Generic.ChartSevenModeEvaluation
import GarrenBoozer.Generic.LinearFirstRowInterpolation

/-! Exact evaluations of the pole-cleared curvature column at the
seven-dimensional rational witness in characteristic 73. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

/-- The first row multiplied by the frequency to clear its simple pole. -/
noncomputable def chartSevenClearedFirstRowAt {K : Type*} [Field K] (d : Kˣ) (k t : K) : K :=
  d.val*LaurentPolynomial.eval₂ (RingHom.id K) d
    (circularLinearFrequencyRows (chartSevenParameters K) (chartSevenCompletionCandidate K) 1 k t 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_actualCurvatureFirstRow_at_two73 :
    chartSevenClearedFirstRowAt (Units.mk0 (2:ZMod 73) (by decide +kernel)) 1 0 = 41 := by
  rw [chartSevenClearedFirstRowAt,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_actualCurvatureFirstRow_at_three73 :
    chartSevenClearedFirstRowAt (Units.mk0 (3:ZMod 73) (by decide +kernel)) 1 0 = 32 := by
  rw [chartSevenClearedFirstRowAt,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_actualCurvatureFirstRow_at_four73 :
    chartSevenClearedFirstRowAt (Units.mk0 (4:ZMod 73) (by decide +kernel)) 1 0 = 21 := by
  rw [chartSevenClearedFirstRowAt,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

/-- The pole-cleared curvature entry as a polynomial in the frequency. -/
noncomputable def chartSevenCurvatureFirstRowPolynomial73 : Polynomial (ZMod 73) :=
  Polynomial.C 58+Polynomial.C 21*X+Polynomial.C 10*X^2+Polynomial.C 15*X^3

private theorem curvatureFirstRowPolynomial73_degree : chartSevenCurvatureFirstRowPolynomial73.natDegree≤3 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h1 : 1 ≠ n := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  simp [chartSevenCurvatureFirstRowPolynomial73,coeff_C,coeff_X,h0,h1,h2,h3]

/-- The entire curvature entry in the actual first row, after clearing
its Laurent pole. -/
theorem chartSeven_curvatureFirstRow73_cleared :
    T 1*circularLinearFrequencyRows (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 1 0 0=
      chartSevenCurvatureFirstRowPolynomial73.toLaurent := by
  let points : Finset (ZMod 73) := {1,2,3,4}
  have hn : ∀ d ∈ points, d ≠ 0 := by
    intro d hd
    simp only [points,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel
  have h1 : chartSevenClearedFirstRowAt (1 : (ZMod 73)ˣ) 1 0 = 31 := by
    simpa only [chartSevenClearedFirstRowAt,chartSevenFirstRowAtOne,Units.val_one,one_mul] using
      (chartSeven_actualFirstLinearRow_at_one73).1
  refine circularFirstLinearRow_eq_of_four_evaluations _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) _ curvatureFirstRowPolynomial73_degree points (by decide +kernel) hn ?_
  intro d hd
  change chartSevenClearedFirstRowAt (Units.mk0 d (hn d hd)) 1 0 = _
  have hp := hd
  simp only [points,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [show Units.mk0 (1:ZMod 73) (hn 1 hd)=1 from Units.ext rfl,h1]
    simp only [chartSevenCurvatureFirstRowPolynomial73,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [chartSeven_actualCurvatureFirstRow_at_two73]
    simp only [chartSevenCurvatureFirstRowPolynomial73,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [chartSeven_actualCurvatureFirstRow_at_three73]
    simp only [chartSevenCurvatureFirstRowPolynomial73,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [chartSeven_actualCurvatureFirstRow_at_four73]
    simp only [chartSevenCurvatureFirstRowPolynomial73,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel

end GarrenBoozer.Generic
