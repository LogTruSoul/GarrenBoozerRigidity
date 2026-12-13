import GarrenBoozer.Generic.LinearCoefficientSpecialization
import GarrenBoozer.Generic.LinearCubicSubprincipal
import GarrenBoozer.Generic.FrequencyInterpolation
import GarrenBoozer.Generic.FrequencyQuotientEvaluation
import GarrenBoozer.Generic.RationalWitnessParameters

namespace GarrenBoozer.Generic.Chart7LinearS1F113

open Polynomial LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private instance : NeZero (2 : ZMod 113) := ⟨by decide +kernel⟩
private instance : NeZero (3 : ZMod 113) := ⟨by decide +kernel⟩
private abbrev F := ZMod 113
def x : CircularParameters F := chartSevenParameters F
def y : CircularCompletion F := chartSevenCompletionCandidate F
private def response := circularLinearFrequencyRows x y 1 0 1 1
private def scalarValue (d : Fˣ) : F := d.val * LaurentPolynomial.eval₂ (RingHom.id F) d response

def clearedPolynomial : Polynomial F := lowPolynomial ![39, 84, 22, 61, 99, 68]

private theorem clearedPolynomial_degree : clearedPolynomial.natDegree ≤ 5 := by
  classical
  by_cases h : clearedPolynomial = 0
  · simp [h]
  · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).mpr (degree_lowPolynomial_lt _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem at_1 : scalarValue (Units.mk0 (1 : F) (by decide)) = 34 := by
  rw [scalarValue,response,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem at_2 : scalarValue (Units.mk0 (2 : F) (by decide)) = 23 := by
  rw [scalarValue,response,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem at_3 : scalarValue (Units.mk0 (3 : F) (by decide)) = 11 := by
  rw [scalarValue,response,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem at_4 : scalarValue (Units.mk0 (4 : F) (by decide)) = 54 := by
  rw [scalarValue,response,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem at_5 : scalarValue (Units.mk0 (5 : F) (by decide)) = 57 := by
  rw [scalarValue,response,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem at_6 : scalarValue (Units.mk0 (6 : F) (by decide)) = 24 := by
  rw [scalarValue,response,circularLinearFrequencyRows_eval₂_coefficients]
  decide +kernel

theorem cleared_identity : LaurentPolynomial.T 1*circularLinearFrequencyRows x y 1 0 1 1 =
    clearedPolynomial.toLaurent := by
  let points : Finset F := {1, 2, 3, 4, 5, 6}
  have hG : LaurentRange (-1) (4 : ℕ) response :=
    circularLinearFrequencyDifferentialRow_range _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have hcard : 4+1 < points.card := by decide +kernel
  have hd : ∀ d ∈ points, d ≠ 0 := by
    intro d hm
    simp only [points,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine hG.eq_poleCleared_of_evaluations _ clearedPolynomial_degree points hcard hd ?_
  intro d hm
  change scalarValue (Units.mk0 d (hd d hm)) = _
  have hm' := hm
  simp only [points,Finset.mem_insert,Finset.mem_singleton] at hm'
  rcases hm' with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [at_1]
    simp only [clearedPolynomial,lowPolynomial,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [at_2]
    simp only [clearedPolynomial,lowPolynomial,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [at_3]
    simp only [clearedPolynomial,lowPolynomial,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [at_4]
    simp only [clearedPolynomial,lowPolynomial,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [at_5]
    simp only [clearedPolynomial,lowPolynomial,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel
  · rw [at_6]
    simp only [clearedPolynomial,lowPolynomial,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
    decide +kernel

end

end GarrenBoozer.Generic.Chart7LinearS1F113
