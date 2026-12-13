import GarrenBoozer.Generic.SplitQuotientEvaluation
import GarrenBoozer.Generic.FiniteFieldWitnesses
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree

namespace GarrenBoozer.Generic

open Polynomial

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev F₁₁₃ := ZMod 113

def chartSixTail113 : Fin 6 → F₁₁₃ := ![25,0,100,0,91,0]
def chartSixQuadraticTail113 : Fin 2 → F₁₁₃ := ![4,0]
def chartSixPlusTail113 : Fin 2 → F₁₁₃ := ![59,12]
def chartSixMinusTail113 : Fin 2 → F₁₁₃ := ![59,101]
private def quarticTail : Fin 4 → F₁₁₃ := ![91,0,87,0]
private def representative : Fin 6 → F₁₁₃ := ![109,0,2,0,35,0]

theorem chartSixTail113_regular : chartSixTail113 0 ≠ 0 := by decide +kernel
theorem chartSixQuadraticTail113_regular : chartSixQuadraticTail113 0 ≠ 0 := by decide +kernel
theorem chartSixPlusTail113_regular : chartSixPlusTail113 0 ≠ 0 := by decide +kernel
theorem chartSixMinusTail113_regular : chartSixMinusTail113 0 ≠ 0 := by decide +kernel
private theorem quarticRegular : quarticTail 0 ≠ 0 := by decide +kernel

private def samples113 : Finset F₁₁₃ := {0,1,2,3,4,5,6}

private theorem eq_of_small_evaluations {p q : F₁₁₃[X]} (hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 6)
    (h : ∀ d ∈ samples113, p.eval d = q.eval d) : p = q :=
  eq_of_natDegree_lt_card_of_eval_eq' p q _ h ((max_le hp hq).trans_lt (by decide +kernel))

set_option hygiene false in
local macro "check_fixed_evaluations" : tactic => `(tactic|
  (intro d hd
   simp only [samples113,Finset.mem_insert,Finset.mem_singleton] at hd
   rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
     simp only [monicModulus,lowPolynomial,eval_finsetSum,eval_mul,eval_add,eval_C,eval_pow,eval_X,eval_one] <;>
     decide +kernel))

private theorem quarticFactors : monicModulus quarticTail =
    monicModulus chartSixPlusTail113*monicModulus chartSixMinusTail113 := by
  refine eq_of_small_evaluations ?_ ?_ ?_
  · rw [monicModulus_natDegree]
    decide
  · exact (natDegree_mul_le_of_le (le_of_eq (monicModulus_natDegree _))
      (le_of_eq (monicModulus_natDegree _))).trans (by decide)
  · check_fixed_evaluations

private theorem tailFactors : monicModulus chartSixTail113 =
    monicModulus chartSixQuadraticTail113*monicModulus quarticTail := by
  refine eq_of_small_evaluations (le_of_eq (monicModulus_natDegree _)) ?_ ?_
  · exact natDegree_mul_le_of_le (le_of_eq (monicModulus_natDegree _)) (le_of_eq (monicModulus_natDegree _))
  · check_fixed_evaluations

private theorem quarticCoprime :
    IsCoprime (monicModulus chartSixPlusTail113) (monicModulus chartSixMinusTail113) := by
  refine ⟨C 68+C 32*X,C 68+C 81*X,?_⟩
  have h₁ : (C 68+C 32*X : F₁₁₃[X]).natDegree ≤ 1 := by compute_degree
  have h₂ : (C 68+C 81*X : F₁₁₃[X]).natDegree ≤ 1 := by compute_degree
  refine eq_of_small_evaluations ?_ (by simp [natDegree_one]) ?_
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le_of_le h₁ (le_of_eq (monicModulus_natDegree _))).trans (by decide)
    · exact (natDegree_mul_le_of_le h₂ (le_of_eq (monicModulus_natDegree _))).trans (by decide)
  · check_fixed_evaluations

private theorem tailCoprime : IsCoprime (monicModulus chartSixQuadraticTail113) (monicModulus quarticTail) := by
  refine ⟨C 111+C 98*X^2,C 15,?_⟩
  have h₁ : (C 111+C 98*X^2 : F₁₁₃[X]).natDegree ≤ 2 := by compute_degree
  have h₂ : (C (15 : F₁₁₃)).natDegree ≤ 0 := by simp
  refine eq_of_small_evaluations ?_ (by simp [natDegree_one]) ?_
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le_of_le h₁ (le_of_eq (monicModulus_natDegree _))).trans (by decide)
    · exact (natDegree_mul_le_of_le h₂ (le_of_eq (monicModulus_natDegree _))).trans (by decide)
  · check_fixed_evaluations

local macro "check_factor_remainder" : tactic => `(tactic|
  (unfold coordinateLaurentEvaluation
   rw [LaurentPolynomial.eval₂_toLaurent]
   simp only [lowPolynomial,eval₂_finsetSum,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
   ext i
   fin_cases i <;> decide +kernel))

set_option maxRecDepth 8192 in
theorem chartSix_norm113_of_factor_evaluations (f : LaurentPolynomial F₁₁₃)
    (h₂ : coordinateLaurentEvaluation chartSixQuadraticTail113 chartSixQuadraticTail113_regular f = ⟨![96,0]⟩)
    (hp : coordinateLaurentEvaluation chartSixPlusTail113 chartSixPlusTail113_regular f = ⟨![68,17]⟩)
    (hm : coordinateLaurentEvaluation chartSixMinusTail113 chartSixMinusTail113_regular f = ⟨![68,96]⟩) :
    (quotientMulMatrix chartSixTail113 (coordinateLaurentEvaluation chartSixTail113 chartSixTail113_regular f).coeff).det = 8 := by
  let g := (lowPolynomial representative).toLaurent
  have hg₂ : coordinateLaurentEvaluation chartSixQuadraticTail113 chartSixQuadraticTail113_regular g = ⟨![96,0]⟩ := by
    unfold g
    check_factor_remainder
  have hgp : coordinateLaurentEvaluation chartSixPlusTail113 chartSixPlusTail113_regular g = ⟨![68,17]⟩ := by
    unfold g
    check_factor_remainder
  have hgm : coordinateLaurentEvaluation chartSixMinusTail113 chartSixMinusTail113_regular g = ⟨![68,96]⟩ := by
    unfold g
    check_factor_remainder
  have h₄ := coordinateLaurentEvaluation_eq_of_coprime_factors quarticTail _ _ quarticRegular
    chartSixPlusTail113_regular chartSixMinusTail113_regular quarticFactors quarticCoprime
    f g (hp.trans hgp.symm) (hm.trans hgm.symm)
  have h := coordinateLaurentEvaluation_eq_of_coprime_factors chartSixTail113 _ _ chartSixTail113_regular
    chartSixQuadraticTail113_regular quarticRegular tailFactors tailCoprime f g (h₂.trans hg₂.symm) h₄
  rw [h,show g = _ from rfl,coordinateLaurentEvaluation_lowPolynomial]
  exact quotient_norm_6_113

end GarrenBoozer.Generic
