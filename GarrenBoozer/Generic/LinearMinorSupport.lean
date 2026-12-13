import GarrenBoozer.Generic.LinearCubicSubprincipal
import GarrenBoozer.Generic.LinearMinorPole

/-! Uniform Laurent support of the signed linear minors. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

theorem circularLinearFrequencyRows_range (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (j : Fin 3) :
    LaurentRange (-1) (![2,4,4] j) (circularLinearFrequencyRows x y s k t j) := by
  fin_cases j
  · exact circularLinearFrequencyFirstRow_range x y s k t hs ha (by norm_num)
  · exact circularLinearFrequencyDifferentialRow_range x y s k t hs ha
  · exact circularLinearFrequencyAlgebraicRow_range x y s k t hs ha

/-- Both signed minors have no frequency degree above six. The
rank-one residue identity bounds the negative support by minus one. -/
theorem circularSignedLinearMinor_range (x : CircularParameters K) (y : CircularCompletion K)
    (s : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (j : Fin 3) :
    LaurentRange (-1) 6 (circularSignedLinearMinor x y s j) := by
  intro e he
  refine ⟨circularSignedLinearMinor_simplePole x y s j e he,?_⟩
  by_contra hf
  have he₆ : 6 < e := by omega
  apply Finsupp.mem_support_iff.mp he
  have hJ₁ : LaurentRange (-1) 4 (circularLinearFrequencyRows x y s 1 0 j) := by
    fin_cases j
    · exact (circularLinearFrequencyFirstRow_range x y s 1 0 hs ha (by norm_num)).mono le_rfl (by decide)
    · exact circularLinearFrequencyDifferentialRow_range x y s 1 0 hs ha
    · exact circularLinearFrequencyAlgebraicRow_range x y s 1 0 hs ha
  have hJ₂ : LaurentRange (-1) 4 (circularLinearFrequencyRows x y s 0 1 j) := by
    fin_cases j
    · exact (circularLinearFrequencyFirstRow_range x y s 0 1 hs ha (by norm_num)).mono le_rfl (by decide)
    · exact circularLinearFrequencyDifferentialRow_range x y s 0 1 hs ha
    · exact circularLinearFrequencyAlgebraicRow_range x y s 0 1 hs ha
  have hQ₁ := (circularLinearFrequencyFirstRow_range x y s 1 0 hs ha (by norm_num)).mul hJ₂
  have hQ₂ := (circularLinearFrequencyFirstRow_range x y s 0 1 hs ha (by norm_num)).mul hJ₁
  rw [circularSignedLinearMinor,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    hQ₁.coeff_zero e (Or.inr he₆),hQ₂.coeff_zero e (Or.inr he₆),sub_self]

end

end GarrenBoozer.Generic
