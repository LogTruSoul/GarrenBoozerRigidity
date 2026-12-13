import GarrenBoozer.Generic.ClearedFrequencyMinor
import GarrenBoozer.Generic.ChartSevenFirstRowCoordinates113
import GarrenBoozer.Generic.Chart7LinearK1F113
import GarrenBoozer.Generic.Chart7LinearS1F113
import GarrenBoozer.Generic.Chart7LinearK2F113
import GarrenBoozer.Generic.Chart7LinearS2F113
import Mathlib.Tactic.ComputeDegree

namespace GarrenBoozer.Generic

open Polynomial LaurentPolynomial FrequencyQuotientCoordinates

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev F := ZMod 113
private abbrev x := chartSevenParameters F
private abbrev y := chartSevenCompletionCandidate F

private def basePolynomial : F[X] := lowPolynomial ![37,47,11,44,16,67,0,89]
private def points : Finset F := {0,1,2,3,4,5,6,7,8}

private theorem degree_of_lowPolynomial {n : ℕ} (a : Fin (n+1) → F) : (lowPolynomial a).natDegree ≤ n := by
  classical
  by_cases h : lowPolynomial a = 0
  · simp [h]
  · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).mpr (degree_lowPolynomial_lt a))

private theorem degree_firstK : chartSevenCurvatureFirstRowPolynomial113.natDegree ≤ 3 := by
  unfold chartSevenCurvatureFirstRowPolynomial113
  compute_degree

private theorem degree_firstS : chartSevenTorsionFirstRowPolynomial113.natDegree ≤ 3 := by
  unfold chartSevenTorsionFirstRowPolynomial113
  compute_degree

private theorem model_identity {p k t : F[X]} (hp : p.natDegree ≤ 7) (hk : k.natDegree ≤ 5) (ht : t.natDegree ≤ 5)
    (he : ∀ d ∈ points,
      (chartSevenTorsionFirstRowPolynomial113*k-chartSevenCurvatureFirstRowPolynomial113*t).eval d = (X*p).eval d) :
    chartSevenTorsionFirstRowPolynomial113*k-chartSevenCurvatureFirstRowPolynomial113*t = X*p := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ points he
  refine (max_le ?_ ?_).trans_lt (by decide +kernel : 8 < points.card)
  · exact (natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le_of_le degree_firstS hk) (natDegree_mul_le_of_le degree_firstK ht))
  · exact natDegree_mul_le_of_le (by simp : (X : F[X]).natDegree ≤ 1) hp

theorem chartSeven_actualModulus113 :
    circularFrequencyChartSeven x y 1 = Polynomial.C 41*monicModulus chartSevenCandidateModulusTail113 := by
  have hDegree : (Polynomial.C (41 : F)*monicModulus chartSevenCandidateModulusTail113).natDegree ≤ 7 := by
    rw [natDegree_C_mul (by decide : (41 : F) ≠ 0),monicModulus_natDegree]
  have h := model_identity (k := Chart7LinearK1F113.clearedPolynomial) (t := Chart7LinearS1F113.clearedPolynomial) hDegree
    (degree_of_lowPolynomial _) (degree_of_lowPolynomial _) (by
      intro d hd
      simp only [points,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [chartSevenCurvatureFirstRowPolynomial113,chartSevenTorsionFirstRowPolynomial113,
          Chart7LinearK1F113.clearedPolynomial,Chart7LinearS1F113.clearedPolynomial,monicModulus,lowPolynomial,
          eval_finsetSum,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X] <;> decide +kernel)
  have hc := signedLinearMinor_cleared_of_polynomial_columns x y 1 1
    _ _ _ _ _ chartSeven_curvatureFirstRow113_cleared chartSeven_torsionFirstRow113_cleared
    Chart7LinearK1F113.cleared_identity Chart7LinearS1F113.cleared_identity h
  unfold circularFrequencyChartSeven clearFrequencyPole
  rw [hc,trunc_toLaurent]

theorem chartSeven_algebraicMinor113_cleared :
    T 1*circularSignedLinearMinor x y 1 2 = basePolynomial.toLaurent := by
  have h := model_identity (p := basePolynomial)
    (k := Chart7LinearK2F113.clearedPolynomial) (t := Chart7LinearS2F113.clearedPolynomial) (degree_of_lowPolynomial _)
    (degree_of_lowPolynomial _) (degree_of_lowPolynomial _) (by
      intro d hd
      simp only [points,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [chartSevenCurvatureFirstRowPolynomial113,chartSevenTorsionFirstRowPolynomial113,
          Chart7LinearK2F113.clearedPolynomial,Chart7LinearS2F113.clearedPolynomial,basePolynomial,lowPolynomial,
          eval_finsetSum,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X] <;> decide +kernel)
  exact signedLinearMinor_cleared_of_polynomial_columns x y 1 2
    _ _ _ _ _ chartSeven_curvatureFirstRow113_cleared chartSeven_torsionFirstRow113_cleared
    Chart7LinearK2F113.cleared_identity Chart7LinearS2F113.cleared_identity h

set_option maxRecDepth 8192 in
theorem chartSeven_algebraicMinor113_coordinates :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail113 chartSevenCandidateModulusTail113_regular
      (circularSignedLinearMinor x y 1 2) = ⟨![35,48,98,108,86,83,12]⟩ := by
  apply coordinateLaurentEvaluation_eq_of_poleCleared _ _ chartSeven_algebraicMinor113_cleared
  simp only [basePolynomial,lowPolynomial,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,
    Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

end

end GarrenBoozer.Generic
