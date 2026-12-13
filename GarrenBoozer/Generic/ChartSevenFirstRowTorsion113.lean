import GarrenBoozer.Generic.ChartSevenFirstRowCurvature113

/-! Exact evaluations of the pole-cleared torsion column at the
seven-dimensional rational witness in characteristic 113. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_actualTorsionFirstRow_at_two113 :
    chartSevenClearedFirstRowAt (Units.mk0 (2:ZMod 113) (by decide +kernel)) 0 1 = 41 := by
  rw [chartSevenClearedFirstRowAt,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_actualTorsionFirstRow_at_three113 :
    chartSevenClearedFirstRowAt (Units.mk0 (3:ZMod 113) (by decide +kernel)) 0 1 = 56 := by
  rw [chartSevenClearedFirstRowAt,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_actualTorsionFirstRow_at_four113 :
    chartSevenClearedFirstRowAt (Units.mk0 (4:ZMod 113) (by decide +kernel)) 0 1 = 36 := by
  rw [chartSevenClearedFirstRowAt,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

/-- The pole-cleared torsion entry as a polynomial in the frequency. -/
noncomputable def chartSevenTorsionFirstRowPolynomial113 : Polynomial (ZMod 113) :=
  Polynomial.C 28 + Polynomial.C 8 * X + Polynomial.C 42 * X^3

private theorem torsionFirstRowPolynomial113_degree : chartSevenTorsionFirstRowPolynomial113.natDegree≤3 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h1 : 1 ≠ n := by omega
  have h3 : n ≠ 3 := by omega
  simp [chartSevenTorsionFirstRowPolynomial113,coeff_C,coeff_X,h0,h1,h3]

/-- The entire torsion entry in the actual first row, after clearing
its Laurent pole. -/
theorem chartSeven_torsionFirstRow113_cleared :
    T 1*circularLinearFrequencyRows (chartSevenParameters (ZMod 113)) (chartSevenCompletionCandidate _) 1 0 1 0=
      chartSevenTorsionFirstRowPolynomial113.toLaurent := by
  let points : Finset (ZMod 113) := {1,2,3,4}
  have hn : ∀ d ∈ points, d ≠ 0 := by
    intro d hd
    simp only [points,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel
  have h1 : chartSevenClearedFirstRowAt (1 : (ZMod 113)ˣ) 0 1 = 78 := by
    simpa only [chartSevenClearedFirstRowAt,chartSevenFirstRowAtOne,Units.val_one,one_mul] using
      (chartSeven_actualFirstLinearRow_at_one113).2
  refine circularFirstLinearRow_eq_of_four_evaluations _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) _ torsionFirstRowPolynomial113_degree points (by decide +kernel) hn ?_
  intro d hd
  change chartSevenClearedFirstRowAt (Units.mk0 d (hn d hd)) 0 1 = _
  have hp := hd
  simp only [points,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [show Units.mk0 (1:ZMod 113) (hn 1 hd)=1 from Units.ext rfl,h1]
    simp only [chartSevenTorsionFirstRowPolynomial113,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [chartSeven_actualTorsionFirstRow_at_two113]
    simp only [chartSevenTorsionFirstRowPolynomial113,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [chartSeven_actualTorsionFirstRow_at_three113]
    simp only [chartSevenTorsionFirstRowPolynomial113,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [chartSeven_actualTorsionFirstRow_at_four113]
    simp only [chartSevenTorsionFirstRowPolynomial113,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel

end GarrenBoozer.Generic
