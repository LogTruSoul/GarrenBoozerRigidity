import GarrenBoozer.Generic.ChartSevenAlgebraicCurvature73

/-! The algebraic torsion entry at the seven-dimensional witness over `ZMod 73`. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private instance : NeZero (2 : ZMod 73) := ⟨by decide +kernel⟩
private instance : NeZero (3 : ZMod 73) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedAlgebraicTorsion_at_one73 :
    chartSevenClearedAlgebraicRowAt (1 : (ZMod 73)ˣ) 0 1 = 7 := by
  rw [chartSevenClearedAlgebraicRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedAlgebraicTorsion_at_two73 :
    chartSevenClearedAlgebraicRowAt (Units.mk0 (2 : ZMod 73) (by decide +kernel)) 0 1 = 64 := by
  rw [chartSevenClearedAlgebraicRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedAlgebraicTorsion_at_three73 :
    chartSevenClearedAlgebraicRowAt (Units.mk0 (3 : ZMod 73) (by decide +kernel)) 0 1 = 21 := by
  rw [chartSevenClearedAlgebraicRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedAlgebraicTorsion_at_four73 :
    chartSevenClearedAlgebraicRowAt (Units.mk0 (4 : ZMod 73) (by decide +kernel)) 0 1 = 55 := by
  rw [chartSevenClearedAlgebraicRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedAlgebraicTorsion_at_five73 :
    chartSevenClearedAlgebraicRowAt (Units.mk0 (5 : ZMod 73) (by decide +kernel)) 0 1 = 44 := by
  rw [chartSevenClearedAlgebraicRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem chartSeven_clearedAlgebraicTorsion_at_six73 :
    chartSevenClearedAlgebraicRowAt (Units.mk0 (6 : ZMod 73) (by decide +kernel)) 0 1 = 27 := by
  rw [chartSevenClearedAlgebraicRowAt, circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

/-- The algebraic torsion entry after clearing its simple Laurent pole. -/
noncomputable def chartSevenAlgebraicTorsionPolynomial73 : Polynomial (ZMod 73) :=
  Polynomial.C 9 + Polynomial.C 33 * X + Polynomial.C 47 * X^2 + Polynomial.C 48 * X^3 +
    Polynomial.C 16 * X^5

private theorem chartSevenAlgebraicTorsionPolynomial73_degree :
    chartSevenAlgebraicTorsionPolynomial73.natDegree ≤ 5 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h1 : 1 ≠ n := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h5 : n ≠ 5 := by omega
  simp [chartSevenAlgebraicTorsionPolynomial73, coeff_C, coeff_X, h0, h1, h2, h3, h5]

/-- The entire algebraic torsion entry at the characteristic 73 witness. -/
theorem chartSeven_algebraicTorsion73_cleared :
    T 1 * circularLinearFrequencyRows (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 0 1 2 =
      chartSevenAlgebraicTorsionPolynomial73.toLaurent := by
  let points : Finset (ZMod 73) := {1, 2, 3, 4, 5, 6}
  have hcard : 4+1 < points.card := by decide +kernel
  have hn : ∀ d ∈ points, d ≠ 0 := by
    intro d hd
    simp only [points, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hG : LaurentRange (-1) (4 : ℕ)
      (circularLinearFrequencyRows (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 0 1 2) :=
    circularLinearFrequencyAlgebraicRow_range _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  refine hG.eq_poleCleared_of_evaluations _ chartSevenAlgebraicTorsionPolynomial73_degree points hcard hn ?_
  intro d hd
  change chartSevenClearedAlgebraicRowAt (Units.mk0 d (hn d hd)) 0 1 = _
  have hp := hd
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show Units.mk0 (1 : ZMod 73) (hn 1 hd) = 1 from Units.ext rfl,
      chartSeven_clearedAlgebraicTorsion_at_one73]
    simp only [chartSevenAlgebraicTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel
  · rw [chartSeven_clearedAlgebraicTorsion_at_two73]
    simp only [chartSevenAlgebraicTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel
  · rw [chartSeven_clearedAlgebraicTorsion_at_three73]
    simp only [chartSevenAlgebraicTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel
  · rw [chartSeven_clearedAlgebraicTorsion_at_four73]
    simp only [chartSevenAlgebraicTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel
  · rw [chartSeven_clearedAlgebraicTorsion_at_five73]
    simp only [chartSevenAlgebraicTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel
  · rw [chartSeven_clearedAlgebraicTorsion_at_six73]
    simp only [chartSevenAlgebraicTorsionPolynomial73, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide +kernel

end GarrenBoozer.Generic
