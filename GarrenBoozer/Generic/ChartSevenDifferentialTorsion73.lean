import GarrenBoozer.Generic.ChartSevenDifferentialCurvature73

/-! The differential torsion entry at the seven-dimensional witness over `ZMod 73`. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private instance : NeZero (2 : ZMod 73) := ⟨by decide +kernel⟩
private instance : NeZero (3 : ZMod 73) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedDifferentialTorsion_at_one73 :
    chartSevenClearedDifferentialRowAt (1 : (ZMod 73)ˣ) 0 1 = 18 := by
  rw [chartSevenClearedDifferentialRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedDifferentialTorsion_at_two73 :
    chartSevenClearedDifferentialRowAt (Units.mk0 (2 : ZMod 73) (by decide +kernel)) 0 1 = 47 := by
  rw [chartSevenClearedDifferentialRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedDifferentialTorsion_at_three73 :
    chartSevenClearedDifferentialRowAt (Units.mk0 (3 : ZMod 73) (by decide +kernel)) 0 1 = 28 := by
  rw [chartSevenClearedDifferentialRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedDifferentialTorsion_at_four73 :
    chartSevenClearedDifferentialRowAt (Units.mk0 (4 : ZMod 73) (by decide +kernel)) 0 1 = 3 := by
  rw [chartSevenClearedDifferentialRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedDifferentialTorsion_at_five73 :
    chartSevenClearedDifferentialRowAt (Units.mk0 (5 : ZMod 73) (by decide +kernel)) 0 1 = 30 := by
  rw [chartSevenClearedDifferentialRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedDifferentialTorsion_at_six73 :
    chartSevenClearedDifferentialRowAt (Units.mk0 (6 : ZMod 73) (by decide +kernel)) 0 1 = 38 := by
  rw [chartSevenClearedDifferentialRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

/-- The differential torsion entry after clearing its simple Laurent pole. -/
noncomputable def chartSevenDifferentialTorsionPolynomial73 : Polynomial (ZMod 73) :=
  Polynomial.C 60 + Polynomial.C 63 * X + Polynomial.C 68 * X^2 + Polynomial.C 71 * X^3 +
    Polynomial.C 34 * X^4 + Polynomial.C 14 * X^5

private theorem chartSevenDifferentialTorsionPolynomial73_degree :
    chartSevenDifferentialTorsionPolynomial73.natDegree ≤ 5 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h1 : 1 ≠ n := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  have h5 : n ≠ 5 := by omega
  simp [chartSevenDifferentialTorsionPolynomial73, coeff_C, coeff_X, h0, h1, h2, h3, h4, h5]

/-- The entire differential torsion entry at the characteristic 73 witness. -/
theorem chartSeven_differentialTorsion73_cleared :
    T 1 * circularLinearFrequencyRows (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 0 1 1 =
      chartSevenDifferentialTorsionPolynomial73.toLaurent := by
  let points : Finset (ZMod 73) := {1, 2, 3, 4, 5, 6}
  have hcard : 4+1 < points.card := by decide +kernel
  have hn : ∀ d ∈ points, d ≠ 0 := by
    intro d hd
    simp only [points, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hG : LaurentRange (-1) (4 : ℕ)
      (circularLinearFrequencyRows (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 0 1 1) :=
    circularLinearFrequencyDifferentialRow_range _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  refine hG.eq_poleCleared_of_evaluations _ chartSevenDifferentialTorsionPolynomial73_degree points hcard hn ?_
  intro d hd
  change chartSevenClearedDifferentialRowAt (Units.mk0 d (hn d hd)) 0 1 = _
  have hp := hd
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show Units.mk0 (1 : ZMod 73) (hn 1 hd) = 1 from Units.ext rfl,
      chartSeven_clearedDifferentialTorsion_at_one73]
    simp only [chartSevenDifferentialTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel
  · rw [chartSeven_clearedDifferentialTorsion_at_two73]
    simp only [chartSevenDifferentialTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel
  · rw [chartSeven_clearedDifferentialTorsion_at_three73]
    simp only [chartSevenDifferentialTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel
  · rw [chartSeven_clearedDifferentialTorsion_at_four73]
    simp only [chartSevenDifferentialTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel
  · rw [chartSeven_clearedDifferentialTorsion_at_five73]
    simp only [chartSevenDifferentialTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel
  · rw [chartSeven_clearedDifferentialTorsion_at_six73]
    simp only [chartSevenDifferentialTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel

end GarrenBoozer.Generic
