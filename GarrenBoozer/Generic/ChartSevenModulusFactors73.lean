import GarrenBoozer.Generic.ChartSevenDifferentialMinor73
import Mathlib.Tactic.ComputeDegree

/-! A factor and Bézout certificate for the actual characteristic 73 chart modulus. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial Matrix FrequencyQuotientCoordinates

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

/-- Tail of the cubic factor, in ascending power coordinates. -/
def chartSevenCubicTail73 : Fin 3 → ZMod 73 := ![25, 7, 49]

/-- Tail of the quartic factor, in ascending power coordinates. -/
def chartSevenQuarticTail73 : Fin 4 → ZMod 73 := ![58, 6, 3, 15]

theorem chartSevenCubicTail73_regular : chartSevenCubicTail73 0 ≠ 0 := by decide +kernel

theorem chartSevenQuarticTail73_regular : chartSevenQuarticTail73 0 ≠ 0 := by decide +kernel

private def factorSamples73 : Finset (ZMod 73) := {0, 1, 2, 3, 4, 5, 6, 7}

private theorem eq_of_factorSamples73 {p q : Polynomial (ZMod 73)}
    (hp : p.natDegree ≤ 7) (hq : q.natDegree ≤ 7)
    (h : ∀ d ∈ factorSamples73, p.eval d = q.eval d) : p = q :=
  eq_of_natDegree_lt_card_of_eval_eq' p q _ h
    ((max_le hp hq).trans_lt (by decide +kernel))

/-- The actual monic chart modulus has the stated cubic and quartic factors. -/
theorem chartSeven_modulus73_factorization :
    monicModulus chartSevenCandidateModulusTail73 =
      monicModulus chartSevenCubicTail73 * monicModulus chartSevenQuarticTail73 := by
  refine eq_of_factorSamples73 (le_of_eq (monicModulus_natDegree _)) ?_ ?_
  · calc
      _ ≤ (monicModulus chartSevenCubicTail73).natDegree + (monicModulus chartSevenQuarticTail73).natDegree :=
        natDegree_mul_le
      _ = 7 := by rw [monicModulus_natDegree, monicModulus_natDegree]
  · intro d hd
    simp only [factorSamples73, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [monicModulus, lowPolynomial, eval_finsetSum, eval_mul, eval_add, eval_C, eval_pow, eval_X] <;>
      decide +kernel

private noncomputable def chartSevenCubicBezout73 : Polynomial (ZMod 73) :=
  Polynomial.C 29 + Polynomial.C 25 * X + Polynomial.C 27 * X^2 + Polynomial.C 48 * X^3

private noncomputable def chartSevenQuarticBezout73 : Polynomial (ZMod 73) :=
  Polynomial.C 58 + Polynomial.C 20 * X + Polynomial.C 25 * X^2

/-- A checked Bézout identity establishes coprimality of the two factors. -/
theorem chartSeven_modulus73_factors_isCoprime :
    IsCoprime (monicModulus chartSevenCubicTail73) (monicModulus chartSevenQuarticTail73) := by
  refine ⟨chartSevenCubicBezout73, chartSevenQuarticBezout73, ?_⟩
  have h₃ : chartSevenCubicBezout73.natDegree ≤ 3 := by
    unfold chartSevenCubicBezout73
    compute_degree
  have h₄ : chartSevenQuarticBezout73.natDegree ≤ 2 := by
    unfold chartSevenQuarticBezout73
    compute_degree
  refine eq_of_factorSamples73 ?_ (by simp [natDegree_one]) ?_
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le_of_le h₃ (le_of_eq (monicModulus_natDegree _))).trans (by decide)
    · exact (natDegree_mul_le_of_le h₄ (le_of_eq (monicModulus_natDegree _))).trans (by decide)
  · intro d hd
    simp only [factorSamples73, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [chartSevenCubicBezout73, chartSevenQuarticBezout73, monicModulus, lowPolynomial,
        eval_finsetSum, eval_mul, eval_add, eval_C, eval_pow, eval_X, eval_one] <;>
      decide +kernel

/-- In any extension field the actual chart vanishes precisely at the roots of its factors. -/
theorem chartSeven_modulus73_eval₂_eq_zero_iff {K : Type*} [Field K] (ι : ZMod 73 →+* K) (d : K) :
    (circularFrequencyChartSeven (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1).eval₂ ι d = 0 ↔
      (monicModulus chartSevenCubicTail73).eval₂ ι d = 0 ∨
        (monicModulus chartSevenQuarticTail73).eval₂ ι d = 0 := by
  have h26 : ι 26 ≠ 0 := (_root_.map_ne_zero ι).mpr (by decide +kernel)
  rw [chartSeven_actualModulus73, chartSeven_modulus73_factorization, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_mul]
  simp only [mul_eq_zero, h26, false_or]

/-- The factors have no common root in any extension field of characteristic 73. -/
theorem chartSeven_modulus73_factors_no_common_root {K : Type*} [Field K] (ι : ZMod 73 →+* K) (d : K)
    (hc : (monicModulus chartSevenCubicTail73).eval₂ ι d = 0)
    (hq : (monicModulus chartSevenQuarticTail73).eval₂ ι d = 0) : False := by
  obtain ⟨a, b, h⟩ := chartSeven_modulus73_factors_isCoprime
  have h' := congrArg (Polynomial.eval₂ ι d) h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hc, hq,
    mul_zero, add_zero] at h'
  exact zero_ne_one h'

private theorem dvd_shifted_laurent_of_vanishing {p q : Polynomial (ZMod 73)} {f : LaurentPolynomial (ZMod 73)}
    (h₀ : p.coeff 0 ≠ 0) (n : ℕ) (hq : q.toLaurent = f * T n)
    (hf : quotientLaurentEvaluation p h₀ f = 0) : p ∣ q := by
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← quotientLaurentEvaluation_polynomial p q h₀, hq, map_mul, hf, zero_mul]

private theorem laureval_sub_eq_zero_of_factor_evaluations (f : LaurentPolynomial (ZMod 73))
    (hc : quotientLaurentEvaluation (monicModulus chartSevenCubicTail73)
      (by simpa using chartSevenCubicTail73_regular) f = 0)
    (hq : quotientLaurentEvaluation (monicModulus chartSevenQuarticTail73)
      (by simpa using chartSevenQuarticTail73_regular) f = 0) :
    quotientLaurentEvaluation (monicModulus chartSevenCandidateModulusTail73)
      (by simpa using chartSevenCandidateModulusTail73_regular) f = 0 := by
  obtain ⟨n, g, hg⟩ := f.exists_T_pow
  have h : monicModulus chartSevenCandidateModulusTail73 ∣ g := by
    rw [chartSeven_modulus73_factorization]
    exact chartSeven_modulus73_factors_isCoprime.mul_dvd
      (dvd_shifted_laurent_of_vanishing _ n hg hc) (dvd_shifted_laurent_of_vanishing _ n hg hq)
  let E := quotientLaurentEvaluation (monicModulus chartSevenCandidateModulusTail73)
    (by simpa using chartSevenCandidateModulusTail73_regular)
  have hzero : E g.toLaurent = 0 := by
    change quotientLaurentEvaluation _ _ g.toLaurent = 0
    rw [quotientLaurentEvaluation_polynomial]
    exact AdjoinRoot.mk_eq_zero.mpr h
  rw [hg, map_mul] at hzero
  exact ((isUnit_T (R := ZMod 73) (n : ℤ)).map E).mul_right_cancel (hzero.trans (zero_mul _).symm)

/-- Equality of the two small remainder vectors proves equality in the actual seven-dimensional quotient. -/
theorem chartSeven73_coordinates_eq_of_factor_coordinates (f g : LaurentPolynomial (ZMod 73))
    (hc : coordinateLaurentEvaluation chartSevenCubicTail73 chartSevenCubicTail73_regular f =
      coordinateLaurentEvaluation chartSevenCubicTail73 chartSevenCubicTail73_regular g)
    (hq : coordinateLaurentEvaluation chartSevenQuarticTail73 chartSevenQuarticTail73_regular f =
      coordinateLaurentEvaluation chartSevenQuarticTail73 chartSevenQuarticTail73_regular g) :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular f =
      coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular g := by
  apply FrequencyQuotientCoordinates.ext
  apply quotientCoordinates_injective chartSevenCandidateModulusTail73
  change representHom chartSevenCandidateModulusTail73 _ = representHom chartSevenCandidateModulusTail73 _
  simp only [coordinateLaurentEvaluation_represents]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply laureval_sub_eq_zero_of_factor_evaluations
  · rw [map_sub, sub_eq_zero]
    simpa only [coordinateLaurentEvaluation_represents] using congrArg (representHom chartSevenCubicTail73) hc
  · rw [map_sub, sub_eq_zero]
    simpa only [coordinateLaurentEvaluation_represents] using congrArg (representHom chartSevenQuarticTail73) hq

end GarrenBoozer.Generic
