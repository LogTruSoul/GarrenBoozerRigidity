import GarrenBoozer.Generic.ChartSevenAlgebraicMinor73

namespace GarrenBoozer.Generic

open Polynomial LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private def differentialMultiplier : Polynomial (ZMod 73) := lowPolynomial ![67,19,66,41,33,46,13]
private def algebraicMultiplier : Polynomial (ZMod 73) := lowPolynomial ![9,25,3,45,42,46,7]

private theorem linearMinorsBezout :
    differentialMultiplier*monicModulus chartSevenCandidateModulusTail73 +
      algebraicMultiplier*chartSevenAlgebraicMinorPolynomial73 = 1 := by
  let points : Finset (ZMod 73) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13}
  have hpts : 13 < points.card := by decide +kernel
  have hLow (a : Fin 7 → ZMod 73) : (lowPolynomial a).natDegree ≤ 6 := by
    by_cases hz : lowPolynomial a = 0
    · simp [hz]
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hz).mpr (degree_lowPolynomial_lt a))
  have hDiff : differentialMultiplier.natDegree ≤ 6 := hLow _
  have hAlg : algebraicMultiplier.natDegree ≤ 6 := hLow _
  have hB : chartSevenAlgebraicMinorPolynomial73.natDegree ≤ 7 := by
    unfold chartSevenAlgebraicMinorPolynomial73
    compute_degree
  have hLeft : (differentialMultiplier*monicModulus chartSevenCandidateModulusTail73 +
      algebraicMultiplier*chartSevenAlgebraicMinorPolynomial73).natDegree ≤ 13 :=
    natDegree_add_le_of_degree_le
      (natDegree_mul_le.trans (by rw [monicModulus_natDegree]; omega))
      (natDegree_mul_le.trans (by omega))
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ points ?_ ((max_le hLeft (by simp)).trans_lt hpts)
  intro d hd
  simp only [points,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [differentialMultiplier,algebraicMultiplier,monicModulus,lowPolynomial,
      chartSevenAlgebraicMinorPolynomial73,eval_finsetSum,eval_mul,eval_add,eval_C,eval_pow,eval_X,eval_one] <;>
    decide +kernel

/-- The two actual pole-cleared minors at the rational witness are
coprime after reduction modulo 73. -/
theorem chartSeven_linearMinors_coprime73 :
    IsCoprime (circularFrequencyChartSeven (chartSevenParameters (ZMod 73))
      (chartSevenCompletionCandidate _) 1)
      (clearFrequencyPole (circularSignedLinearMinor (chartSevenParameters (ZMod 73))
        (chartSevenCompletionCandidate _) 1 2)) := by
  rw [chartSeven_actualModulus73,clearFrequencyPole,chartSeven_algebraicMinor73_cleared,
    trunc_toLaurent]
  refine ⟨Polynomial.C (26⁻¹ : ZMod 73)*differentialMultiplier,algebraicMultiplier,?_⟩
  have h : Polynomial.C (26⁻¹ : ZMod 73)*Polynomial.C 26 = 1 := by
    rw [← map_mul,inv_mul_cancel₀ (by decide : (26 : ZMod 73) ≠ 0),map_one]
  rw [mul_mul_mul_comm,h,one_mul,linearMinorsBezout]

end

end GarrenBoozer.Generic
