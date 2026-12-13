import GarrenBoozer.Generic.Chart6LinearK0F113
import GarrenBoozer.Generic.Chart6LinearS0F113
import GarrenBoozer.Generic.Chart6LinearK1F113
import GarrenBoozer.Generic.Chart6LinearS1F113
import GarrenBoozer.Generic.Chart6LinearK2F113
import GarrenBoozer.Generic.Chart6LinearS2F113
import GarrenBoozer.Generic.ChartSixFactors113
import GarrenBoozer.Generic.ClearedFrequencyMinor

namespace GarrenBoozer.Generic

open Polynomial LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev F := ZMod 113
private abbrev x := Chart6LinearK0F113.x
private abbrev y := Chart6LinearK0F113.y

def chartSixEvenBaseTail113 : Fin 7 → F := ![12,0,88,0,10,0,89]
def chartSixEvenBase113 : F[X] := lowPolynomial chartSixEvenBaseTail113
private def phi : F[X] := Polynomial.C 41*monicModulus chartSixTail113
private def samples : Finset F := {0,1,2,3,4,5,6,7,8}

private theorem lowDegree {n : ℕ} (a : Fin (n+1) → F) : (lowPolynomial a).natDegree ≤ n := by
  classical
  by_cases h : lowPolynomial a = 0
  · simp [h]
  · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).mpr (degree_lowPolynomial_lt a))

private abbrev k₀ := Chart6LinearK0F113.clearedPolynomial
private abbrev t₀ := Chart6LinearS0F113.clearedPolynomial

private theorem factorIdentity {p k t : F[X]} (hp : p.natDegree ≤ 6) (hk : k.natDegree ≤ 5) (ht : t.natDegree ≤ 5)
    (he : ∀ d ∈ samples, (t₀*k-k₀*t).eval d = (X*(X*p)).eval d) : t₀*k-k₀*t = X*(X*p) := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ samples he
  have hX : (X : F[X]).natDegree ≤ 1 := by simp
  refine (max_le ?_ ?_).trans_lt (by decide +kernel : 8 < samples.card)
  · exact (natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le_of_le (lowDegree _) hk) (natDegree_mul_le_of_le (lowDegree _) ht))
  · exact natDegree_mul_le_of_le hX (natDegree_mul_le_of_le hX hp)

theorem chartSix_actualModulus113 : CircularFrequencyChart.six.modulus x y 1 = phi := by
  have hp : phi.natDegree ≤ 6 := by
    rw [phi,natDegree_C_mul (by decide : (41 : F) ≠ 0),monicModulus_natDegree]
  have h := factorIdentity (k := Chart6LinearK1F113.clearedPolynomial)
    (t := Chart6LinearS1F113.clearedPolynomial) hp (lowDegree _) (lowDegree _) (by
      intro d hd
      simp only [samples,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [Chart6LinearK0F113.clearedPolynomial,Chart6LinearS0F113.clearedPolynomial,
          Chart6LinearK1F113.clearedPolynomial,Chart6LinearS1F113.clearedPolynomial,phi,monicModulus,lowPolynomial,
          eval_finsetSum,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X] <;> decide +kernel)
  have hClear := signedLinearMinor_cleared_of_polynomial_columns x y 1 1 _ _ _ _ _
    Chart6LinearK0F113.cleared_identity Chart6LinearS0F113.cleared_identity
    Chart6LinearK1F113.cleared_identity Chart6LinearS1F113.cleared_identity h
  apply evenFrequencyPolynomial_of_cleared_even (by decide : (2 : F) ≠ 0) hClear
  rw [phi,mul_comp,C_comp,monicModulus_comp_neg_X chartSixTail113 (by decide)]
  intro i
  fin_cases i <;> decide +kernel

theorem chartSix_actualSecondMember113 : CircularFrequencyChart.six.secondMember x y 1 = chartSixEvenBase113.toLaurent := by
  have h := factorIdentity (k := Chart6LinearK2F113.clearedPolynomial)
    (t := Chart6LinearS2F113.clearedPolynomial) (p := chartSixEvenBase113) (lowDegree _) (lowDegree _) (lowDegree _) (by
      intro d hd
      simp only [samples,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [Chart6LinearK0F113.clearedPolynomial,Chart6LinearS0F113.clearedPolynomial,
          Chart6LinearK2F113.clearedPolynomial,Chart6LinearS2F113.clearedPolynomial,chartSixEvenBase113,lowPolynomial,
          eval_finsetSum,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X] <;> decide +kernel)
  have hClear := signedLinearMinor_cleared_of_polynomial_columns x y 1 2 _ _ _ _ _
    Chart6LinearK0F113.cleared_identity Chart6LinearS0F113.cleared_identity
    Chart6LinearK2F113.cleared_identity Chart6LinearS2F113.cleared_identity h
  change (evenFrequencyPolynomial _).toLaurent = _
  rw [evenFrequencyPolynomial_of_cleared_even (by decide : (2 : F) ≠ 0) hClear]
  refine lowPolynomial_comp_neg_X chartSixEvenBaseTail113 ?_
  intro i
  fin_cases i <;> decide +kernel

end

end GarrenBoozer.Generic
