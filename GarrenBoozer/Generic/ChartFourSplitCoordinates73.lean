import GarrenBoozer.Generic.SplitQuotientEvaluation
import GarrenBoozer.Generic.FiniteFieldWitnesses
import Mathlib.Algebra.Field.ZMod

namespace GarrenBoozer.Generic

open Polynomial

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private abbrev F₇₃ := ZMod 73

def chartFourSplitRoots73 : Finset F₇₃ := {4,19,54,69}
def chartFourModulusTail73 : Fin 4 → F₇₃ := ![9,0,61,0]
def chartFourRepresentative73 : Fin 4 → F₇₃ := ![30,0,27,0]

theorem chartFourModulus_split73 :
    monicModulus chartFourModulusTail73 = ∏ d ∈ chartFourSplitRoots73, (X-C d) := by
  refine monic_eq_prod_of_distinct_roots (monicModulus_monic _) chartFourSplitRoots73 ?_ ?_
  · rw [monicModulus_natDegree]
    decide +kernel
  · intro d hd
    simp only [chartFourSplitRoots73,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl <;>
      simp only [monicModulus,lowPolynomial,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_finsetSum] <;>
      decide +kernel

theorem chartFourSplitRoots73_nonzero (d : F₇₃) (hd : d ∈ chartFourSplitRoots73) : d ≠ 0 := by
  simp only [chartFourSplitRoots73,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide

theorem chartFourModulusTail73_regular : chartFourModulusTail73 0 ≠ 0 := by decide +kernel

theorem chartFour_norm73_of_scalar_values (f : LaurentPolynomial F₇₃)
    (hf : ∀ d (hd : d ∈ chartFourSplitRoots73),
      LaurentPolynomial.eval₂ (RingHom.id F₇₃) (Units.mk0 d (chartFourSplitRoots73_nonzero d hd)) f =
        if d = 4 ∨ d = 69 then 24 else 68) :
    (quotientMulMatrix chartFourModulusTail73
      (coordinateLaurentEvaluation chartFourModulusTail73 chartFourModulusTail73_regular f).coeff).det = 19 := by
  have h := coordinateLaurentEvaluation_eq_of_split_roots chartFourModulusTail73
    chartFourModulusTail73_regular chartFourSplitRoots73 chartFourSplitRoots73_nonzero chartFourModulus_split73
    f (lowPolynomial chartFourRepresentative73).toLaurent (by
      intro d hd
      rw [hf d hd,LaurentPolynomial.eval₂_toLaurent,Polynomial.eval₂_id,Units.val_mk0]
      simp only [chartFourSplitRoots73,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl <;>
        simp only [lowPolynomial,Polynomial.eval_add,Polynomial.eval_mul,
          Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_finsetSum] <;>
        decide +kernel)
  rw [h,coordinateLaurentEvaluation_lowPolynomial]
  exact quotient_norm_4_73

end GarrenBoozer.Generic
