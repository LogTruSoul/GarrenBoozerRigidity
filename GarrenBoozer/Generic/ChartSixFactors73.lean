import GarrenBoozer.Generic.SplitQuotientEvaluation
import GarrenBoozer.Generic.FiniteFieldWitnesses
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree

namespace GarrenBoozer.Generic

open Polynomial

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private abbrev F₇₃ := ZMod 73

def chartSixTail73 : Fin 6 → F₇₃ := ![30,0,36,0,2,0]
def chartSixQuadraticTail73 : Fin 2 → F₇₃ := ![4,0]
def chartSixQuarticTail73 : Fin 4 → F₇₃ := ![44,0,71,0]
private def chartSixRepresentative73 : Fin 6 → F₇₃ := ![27,0,43,0,58,0]

theorem chartSixTail73_regular : chartSixTail73 0 ≠ 0 := by decide +kernel
theorem chartSixQuadraticTail73_regular : chartSixQuadraticTail73 0 ≠ 0 := by decide +kernel
theorem chartSixQuarticTail73_regular : chartSixQuarticTail73 0 ≠ 0 := by decide +kernel

private def samples : Finset F₇₃ := {0,1,2,3,4,5,6}

private theorem eq_of_samples {p q : F₇₃[X]} (hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 6)
    (h : ∀ d ∈ samples, p.eval d = q.eval d) : p = q :=
  eq_of_natDegree_lt_card_of_eval_eq' p q _ h ((max_le hp hq).trans_lt (by decide +kernel))

theorem chartSix_factors73 : monicModulus chartSixTail73 =
    monicModulus chartSixQuadraticTail73*monicModulus chartSixQuarticTail73 := by
  refine eq_of_samples (le_of_eq (monicModulus_natDegree _)) ?_ ?_
  · exact natDegree_mul_le_of_le (le_of_eq (monicModulus_natDegree _)) (le_of_eq (monicModulus_natDegree _))
  · intro d hd
    simp only [samples,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [monicModulus,lowPolynomial,eval_finsetSum,eval_mul,eval_add,eval_C,eval_pow,eval_X] <;>
      decide +kernel

theorem chartSix_factors73_coprime :
    IsCoprime (monicModulus chartSixQuadraticTail73) (monicModulus chartSixQuarticTail73) := by
  refine ⟨C 28+C 44*X^2,C 29,?_⟩
  have h : (C 28+C 44*X^2 : F₇₃[X]).natDegree ≤ 2 := by compute_degree
  have hC : (C (29 : F₇₃)).natDegree ≤ 0 := by simp
  refine eq_of_samples ?_ (by simp [natDegree_one]) ?_
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le_of_le h (le_of_eq (monicModulus_natDegree _))).trans (by decide)
    · exact (natDegree_mul_le_of_le hC (le_of_eq (monicModulus_natDegree _))).trans (by decide)
  · intro d hd
    simp only [samples,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [monicModulus,lowPolynomial,eval_finsetSum,eval_mul,eval_add,eval_C,eval_pow,eval_X,eval_one] <;>
      decide +kernel

set_option maxRecDepth 8192 in
theorem chartSix_norm73_of_factor_evaluations (f : LaurentPolynomial F₇₃)
    (h₂ : coordinateLaurentEvaluation chartSixQuadraticTail73 chartSixQuadraticTail73_regular f = ⟨![53,0]⟩)
    (h₄ : coordinateLaurentEvaluation chartSixQuarticTail73 chartSixQuarticTail73_regular f = ⟨![30,0,13,0]⟩) :
    (quotientMulMatrix chartSixTail73 (coordinateLaurentEvaluation chartSixTail73 chartSixTail73_regular f).coeff).det = 61 := by
  let g := (lowPolynomial chartSixRepresentative73).toLaurent
  have hg₂ : coordinateLaurentEvaluation chartSixQuadraticTail73 chartSixQuadraticTail73_regular g = ⟨![53,0]⟩ := by
    unfold g coordinateLaurentEvaluation
    rw [LaurentPolynomial.eval₂_toLaurent]
    simp only [lowPolynomial,eval₂_finsetSum,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
    ext i
    fin_cases i <;> decide +kernel
  have hg₄ : coordinateLaurentEvaluation chartSixQuarticTail73 chartSixQuarticTail73_regular g = ⟨![30,0,13,0]⟩ := by
    unfold g coordinateLaurentEvaluation
    rw [LaurentPolynomial.eval₂_toLaurent]
    simp only [lowPolynomial,eval₂_finsetSum,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
    ext i
    fin_cases i <;> decide +kernel
  have h := coordinateLaurentEvaluation_eq_of_coprime_factors
    _ _ _ chartSixTail73_regular chartSixQuadraticTail73_regular chartSixQuarticTail73_regular
    chartSix_factors73 chartSix_factors73_coprime f g (h₂.trans hg₂.symm) (h₄.trans hg₄.symm)
  rw [h,show g = _ from rfl,coordinateLaurentEvaluation_lowPolynomial]
  exact quotient_norm_6_73

end GarrenBoozer.Generic
