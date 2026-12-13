import GarrenBoozer.Generic.ChartFourLinear73
import GarrenBoozer.Generic.ChartFourLinear113
import GarrenBoozer.Generic.ChartSixLinear73
import GarrenBoozer.Generic.ChartSixLinear113
import GarrenBoozer.Generic.ChartSevenModulus113
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.ComputeDegree

namespace GarrenBoozer.Generic

open Polynomial

noncomputable section

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

private def modeTwoFactor {F : Type*} [Field F] : F[X] := X^2 + C 4

private theorem modeTwoFactor_monic {F : Type*} [Field F] : (modeTwoFactor (F := F)).Monic :=
  monic_X_pow_add_C _ (by decide : (2 : ℕ) ≠ 0)

private theorem modeTwoFactor_degree {F : Type*} [Field F] : (modeTwoFactor (F := F)).natDegree ≤ 2 := by
  unfold modeTwoFactor
  compute_degree

private theorem lowDegree {F : Type*} [Field F] {n : ℕ} (a : Fin (n+1) → F) :
    (lowPolynomial a).natDegree ≤ n := by
  by_cases h : lowPolynomial a = 0
  · simp [h]
  · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).mpr (degree_lowPolynomial_lt a))

private def checkPoints (F : Type*) [Field F] [DecidableEq F] : Finset F := {0,1,2,3,4,5,6,7,8,9,10,11,12,13}

private theorem eq_of_checkPoints {F : Type*} [Field F] [DecidableEq F] {p q : F[X]}
    (hc : 13 < (checkPoints F).card) (hp : p.natDegree ≤ 13) (hq : q.natDegree ≤ 13)
    (he : ∀ d ∈ checkPoints F, p.eval d = q.eval d) : p = q :=
  eq_of_natDegree_lt_card_of_eval_eq' p q _ he ((max_le hp hq).trans_lt hc)

private theorem gcd_of_multiple_and_bezout {F : Type*} [Field F] [DecidableEq F]
    (p q a b : F[X]) (hp : modeTwoFactor ∣ p) (hq : modeTwoFactor ∣ q)
    (h : a*p + b*q = modeTwoFactor) : gcd p q = modeTwoFactor := by
  have hd : gcd p q ∣ a*p+b*q :=
    dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)
  exact (gcd_eq_normalize (h ▸ hd) (dvd_gcd hp hq)).trans modeTwoFactor_monic.normalize_eq_self

private theorem associated_const_mul {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (p : F[X]) :
    Associated (C c * p) p :=
  associated_unit_mul_left _ _ (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))

private theorem dvd_sub_of_split_evaluations {F : Type*} [Field F] {n : ℕ}
    (a : Fin (n+1) → F) (roots : Finset F)
    (hSplit : monicModulus a = ∏ d ∈ roots, (X - C d)) {p q : F[X]}
    (he : ∀ d ∈ roots, p.eval d = q.eval d) : monicModulus a ∣ p - q := by
  rw [hSplit]
  apply Finset.prod_dvd_of_coprime
  · intro d _ e _ hde
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hde))
  · intro d hd
    exact dvd_iff_isRoot.2 (by simp [IsRoot,he d hd])

private theorem four_gcd_of_split_evaluations {F : Type*} [Field F] [DecidableEq F]
    (a : Fin 4 → F) (roots : Finset F) (b : F[X]) (c sl : F)
    (hc : c ≠ 0) (hsl : sl ≠ 0) (hFactor : modeTwoFactor ∣ monicModulus a)
    (hSplit : monicModulus a = ∏ d ∈ roots, (X - C d))
    (he : ∀ d ∈ roots, b.eval d = (C sl * modeTwoFactor).eval d) :
    gcd (C c * monicModulus a) b = modeTwoFactor := by
  rw [(associated_const_mul hc _).gcd_eq_left, gcd_eq_of_dvd_sub_right
    (dvd_sub_of_split_evaluations a roots hSplit he), (associated_const_mul hsl _).gcd_eq_right]
  exact (gcd_eq_normalize (gcd_dvd_right _ _) (dvd_gcd hFactor dvd_rfl)).trans
    modeTwoFactor_monic.normalize_eq_self

private theorem four_factorization {F : Type*} [Field F] [DecidableEq F] (a : Fin 4 → F) (q : F)
    (hc : 13 < (checkPoints F).card)
    (he : ∀ d ∈ checkPoints F,
      (monicModulus a).eval d = (modeTwoFactor*(X^2+C q)).eval d) :
    modeTwoFactor ∣ monicModulus a := by
  refine ⟨X^2+C q,eq_of_checkPoints hc ?_ ?_ he⟩
  · rw [monicModulus_natDegree]
    decide
  · have hd : (X^2+C q).natDegree ≤ 2 := by compute_degree
    exact (natDegree_mul_le_of_le modeTwoFactor_degree hd).trans (by decide)

/- The finite checks only evaluate exact small scalar polynomials. -/
set_option hygiene false in
local macro "check_points" : tactic => `(tactic|
  (simp only [checkPoints,Finset.mem_insert,Finset.mem_singleton] at hd
   rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl))

theorem chartFour_actualLinearGcd73 :
    let x := PressureWitness.coefficients (14 : ZMod 73) 2
    let y : CircularCompletion (ZMod 73) := ⟨51,35,9⟩
    gcd (CircularFrequencyChart.four.modulus x y 1) (circularFrequencyChartEvenBase x y 1) = X^2+C 4 := by
  intro x y
  rw [chartFour_actual_modulus73]
  change gcd _ _ = modeTwoFactor
  refine four_gcd_of_split_evaluations chartFourModulusTail73 chartFourSplitRoots73 _ 19 5
    (by decide) (by decide) ?_ chartFourModulus_split73 ?_
  · apply four_factorization _ 57 (by decide +kernel)
    intro d hd
    check_points <;> simp only [chartFourModulusTail73,monicModulus,lowPolynomial,modeTwoFactor,
      eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_finsetSum] <;> decide +kernel
  · intro d hd
    have h := chartFour_actual_secondMember73 d hd
    simp only [CircularFrequencyChart.secondMember, LaurentPolynomial.eval₂_toLaurent,eval₂_id,Units.val_mk0] at h
    rw [h]
    simp only [chartFourSplitRoots73,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> simp only [modeTwoFactor,eval_mul,eval_add,eval_C,eval_X,eval_pow] <;>
      decide +kernel

theorem chartFour_actualLinearGcd113 :
    let x := PressureWitness.coefficients (59 : ZMod 113) 87
    let y : CircularCompletion (ZMod 113) := ⟨108,7,51⟩
    gcd (CircularFrequencyChart.four.modulus x y 1) (circularFrequencyChartEvenBase x y 1) = X^2+C 4 := by
  intro x y
  rw [chartFour_actual_modulus113]
  change gcd _ _ = modeTwoFactor
  refine four_gcd_of_split_evaluations chartFourModulusTail113 chartFourSplitRoots113 _ 88 50
    (by decide) (by decide) ?_ chartFourModulus_split113 ?_
  · apply four_factorization _ 52 (by decide +kernel)
    intro d hd
    check_points <;> simp only [chartFourModulusTail113,monicModulus,lowPolynomial,modeTwoFactor,
      eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_finsetSum] <;> decide +kernel
  · intro d hd
    have h := chartFour_actual_secondMember113 d hd
    simp only [CircularFrequencyChart.secondMember, LaurentPolynomial.eval₂_toLaurent,eval₂_id,Units.val_mk0] at h
    rw [h]
    simp only [chartFourSplitRoots113,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> simp only [modeTwoFactor,eval_mul,eval_add,eval_C,eval_X,eval_pow] <;>
      decide +kernel

private theorem six_gcd_of_certificate {F : Type*} [Field F] [DecidableEq F] (a : Fin 6 → F) (b : Fin 7 → F)
    (aq bq : Fin 5 → F) (u v : Fin 3 → F) (hc : 13 < (checkPoints F).card)
    (he : ∀ d ∈ checkPoints F,
      (monicModulus a).eval d = (modeTwoFactor*lowPolynomial aq).eval d ∧
      (lowPolynomial b).eval d = (modeTwoFactor*lowPolynomial bq).eval d ∧
      (lowPolynomial u*monicModulus a+lowPolynomial v*lowPolynomial b).eval d = modeTwoFactor.eval d) :
    gcd (monicModulus a) (lowPolynomial b) = modeTwoFactor := by
  have hM : (monicModulus a).natDegree ≤ 6 := le_of_eq (monicModulus_natDegree a)
  have hB : (lowPolynomial b).natDegree ≤ 6 := lowDegree b
  have hFactor (p : Fin 5 → F) : (modeTwoFactor*lowPolynomial p).natDegree ≤ 13 :=
    (natDegree_mul_le_of_le modeTwoFactor_degree (lowDegree p)).trans (by decide)
  have hBez : (lowPolynomial u*monicModulus a+lowPolynomial v*lowPolynomial b).natDegree ≤ 13 :=
    (natDegree_add_le_of_degree_le (natDegree_mul_le_of_le (lowDegree u) hM)
      (natDegree_mul_le_of_le (lowDegree v) hB)).trans (by decide)
  refine gcd_of_multiple_and_bezout _ _ (lowPolynomial u) (lowPolynomial v) ?_ ?_ ?_
  · exact ⟨lowPolynomial aq,eq_of_checkPoints hc (hM.trans (by decide)) (hFactor aq) (fun d hd => (he d hd).1)⟩
  · exact ⟨lowPolynomial bq,eq_of_checkPoints hc (hB.trans (by decide)) (hFactor bq) (fun d hd => (he d hd).2.1)⟩
  · exact eq_of_checkPoints hc hBez (modeTwoFactor_degree.trans (by decide)) (fun d hd => (he d hd).2.2)

theorem chartSix_actualLinearGcd73 :
    let x := SixWitness.coefficients (8 : ZMod 73) 26
    let y : CircularCompletion (ZMod 73) := ⟨64,14,42⟩
    gcd (CircularFrequencyChart.six.modulus x y 1) (circularFrequencyChartEvenBase x y 1) = X^2+C 4 := by
  intro x y
  have hb : circularFrequencyChartEvenBase x y 1 = chartSixEvenBase73 :=
    Polynomial.toLaurent_injective chartSix_actualSecondMember73
  rw [show CircularFrequencyChart.six.modulus x y 1 = C 26 * monicModulus chartSixTail73
    from chartSix_actualModulus73,hb]
  change gcd (C (26 : ZMod 73)*monicModulus chartSixTail73) (lowPolynomial chartSixEvenBaseTail73) = modeTwoFactor
  rw [(associated_const_mul (by decide : (26 : ZMod 73) ≠ 0) _).gcd_eq_left]
  apply six_gcd_of_certificate _ _ ![44,0,71,0,1] ![2,0,29,0,19] ![32,0,38] ![63,0,71] (by decide +kernel)
  intro d hd
  check_points <;> simp only [chartSixTail73,chartSixEvenBaseTail73,monicModulus,lowPolynomial,modeTwoFactor,
    eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_finsetSum] <;> decide +kernel

theorem chartSix_actualLinearGcd113 :
    let x := SixWitness.coefficients (42 : ZMod 113) 60
    let y : CircularCompletion (ZMod 113) := ⟨22,74,112⟩
    gcd (CircularFrequencyChart.six.modulus x y 1) (circularFrequencyChartEvenBase x y 1) = X^2+C 4 := by
  intro x y
  have hb : circularFrequencyChartEvenBase x y 1 = chartSixEvenBase113 :=
    Polynomial.toLaurent_injective chartSix_actualSecondMember113
  rw [show CircularFrequencyChart.six.modulus x y 1 = C 41 * monicModulus chartSixTail113
    from chartSix_actualModulus113,hb]
  change gcd (C (41 : ZMod 113)*monicModulus chartSixTail113) (lowPolynomial chartSixEvenBaseTail113) = modeTwoFactor
  rw [(associated_const_mul (by decide : (41 : ZMod 113) ≠ 0) _).gcd_eq_left]
  apply six_gcd_of_certificate _ _ ![91,0,87,0,1] ![3,0,106,0,89] ![7,0,55] ![14,0,7] (by decide +kernel)
  intro d hd
  check_points <;> simp only [chartSixTail113,chartSixEvenBaseTail113,monicModulus,lowPolynomial,modeTwoFactor,
    eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_finsetSum] <;> decide +kernel

theorem chartSeven_linearMinors_coprime113 :
    let x := chartSevenParameters (ZMod 113)
    let y := chartSevenCompletionCandidate (ZMod 113)
    IsCoprime (circularFrequencyChartSeven x y 1) (clearFrequencyPole (circularSignedLinearMinor x y 1 2)) := by
  intro x y
  let p := C (41 : ZMod 113) * monicModulus chartSevenCandidateModulusTail113
  let b : (ZMod 113)[X] := lowPolynomial ![37,47,11,44,16,67,0,89]
  have hb : clearFrequencyPole (circularSignedLinearMinor x y 1 2) = b := by
    unfold clearFrequencyPole
    rw [show LaurentPolynomial.T 1 * circularSignedLinearMinor x y 1 2 = b.toLaurent from
      chartSeven_algebraicMinor113_cleared,trunc_toLaurent]
  rw [show circularFrequencyChartSeven x y 1 = p from chartSeven_actualModulus113,hb]
  let u : (ZMod 113)[X] := lowPolynomial ![105,80,69,85,21,70,49]
  let v : (ZMod 113)[X] := lowPolynomial ![71,94,72,54,109,82,79]
  have hp : p.natDegree ≤ 7 := by
    change (C (41 : ZMod 113) * monicModulus chartSevenCandidateModulusTail113).natDegree ≤ 7
    rw [natDegree_C_mul (by decide : (41 : ZMod 113) ≠ 0),monicModulus_natDegree]
  have hB : b.natDegree ≤ 7 := lowDegree _
  have hu : u.natDegree ≤ 6 := lowDegree _
  have hv : v.natDegree ≤ 6 := lowDegree _
  refine ⟨u,v,eq_of_checkPoints (by decide +kernel) (natDegree_add_le_of_degree_le
    (natDegree_mul_le_of_le hu hp) (natDegree_mul_le_of_le hv hB)) (by simp) ?_⟩
  intro d hd
  check_points <;> simp only [p,b,u,v,chartSevenCandidateModulusTail113,monicModulus,lowPolynomial,
    eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_finsetSum,eval_one] <;> decide +kernel

end

end GarrenBoozer.Generic

#print axioms GarrenBoozer.Generic.chartFour_actualLinearGcd73
#print axioms GarrenBoozer.Generic.chartFour_actualLinearGcd113
#print axioms GarrenBoozer.Generic.chartSix_actualLinearGcd73
#print axioms GarrenBoozer.Generic.chartSix_actualLinearGcd113
#print axioms GarrenBoozer.Generic.chartSeven_linearMinors_coprime113
