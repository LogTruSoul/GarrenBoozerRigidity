import GarrenBoozer.Generic.SplitQuotientEvaluation
import GarrenBoozer.Generic.FiniteFieldWitnesses
import Mathlib.Algebra.Field.ZMod

namespace GarrenBoozer.Generic

open Polynomial

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev F := ZMod 113

def chartFourSplitRoots113 : Finset F := {20,30,83,93}
def chartFourModulusTail113 : Fin 4 → F := ![95,0,56,0]
def chartFourRepresentative113 : Fin 4 → F := ![57,0,103,0]

theorem chartFourModulus_split113 :
    monicModulus chartFourModulusTail113 = ∏ d ∈ chartFourSplitRoots113, (X-C d) := by
  refine monic_eq_prod_of_distinct_roots (monicModulus_monic _) chartFourSplitRoots113 ?_ ?_
  · rw [monicModulus_natDegree]
    decide +kernel
  · intro d hd
    simp only [chartFourSplitRoots113,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl <;>
      simp only [monicModulus,lowPolynomial,eval_add,eval_mul,eval_X,eval_C,eval_pow,eval_finsetSum] <;>
      decide +kernel

theorem chartFourSplitRoots113_nonzero (d : F) (hd : d ∈ chartFourSplitRoots113) : d ≠ 0 := by
  simp only [chartFourSplitRoots113,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide

theorem chartFourModulusTail113_regular : chartFourModulusTail113 0 ≠ 0 := by decide +kernel

theorem chartFour_norm113_of_scalar_values (f : LaurentPolynomial F)
    (hf : ∀ d (hd : d ∈ chartFourSplitRoots113),
      LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 d (chartFourSplitRoots113_nonzero d hd)) f =
        if d = 20 ∨ d = 93 then 12 else 97) :
    (quotientMulMatrix chartFourModulusTail113
      (coordinateLaurentEvaluation chartFourModulusTail113 chartFourModulusTail113_regular f).coeff).det = 26 := by
  have h := coordinateLaurentEvaluation_eq_of_split_roots chartFourModulusTail113
    chartFourModulusTail113_regular chartFourSplitRoots113 chartFourSplitRoots113_nonzero chartFourModulus_split113
    f (lowPolynomial chartFourRepresentative113).toLaurent (by
      intro d hd
      rw [hf d hd,LaurentPolynomial.eval₂_toLaurent,eval₂_id,Units.val_mk0]
      simp only [chartFourSplitRoots113,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl <;>
        simp only [lowPolynomial,eval_mul,eval_X,eval_C,eval_pow,eval_finsetSum] <;>
        decide +kernel)
  rw [h,coordinateLaurentEvaluation_lowPolynomial]
  exact quotient_norm_4_113

end GarrenBoozer.Generic
