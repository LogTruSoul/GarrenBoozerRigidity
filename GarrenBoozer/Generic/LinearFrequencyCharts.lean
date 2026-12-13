import GarrenBoozer.Generic.LinearCubicMixedTrace
import GarrenBoozer.Generic.FrequencyAlgebra
import Mathlib.Algebra.Polynomial.Inductions

/-! The three modulus polynomials built directly from the Laurent response. -/

namespace GarrenBoozer.Generic

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Shift the frequencies by one before restricting to nonnegative powers. -/
def clearFrequencyPole (p : LaurentPolynomial K) : Polynomial K :=
  LaurentPolynomial.trunc (LaurentPolynomial.T 1*p)

theorem coeff_clearFrequencyPole (p : LaurentPolynomial K) (n : ℕ) :
    (clearFrequencyPole p).coeff n=p.coeff ((n : ℤ)-1) := by
  change (LaurentPolynomial.T 1*p).coeff (n : ℤ) = _
  simpa only [map_one,one_mul] using laurentCoeff_monomial_mul p 1 1 (n : ℤ)

theorem toLaurent_clearFrequencyPole (p : LaurentPolynomial K) (hp : LaurentOrderAtLeast (-1) p) :
    (clearFrequencyPole p).toLaurent=LaurentPolynomial.T 1*p := by
  exact toLaurent_trunc_of_regular (by simpa using (laurentOrderAtLeast_T (R:=K) 1).mul hp)

theorem clearFrequencyPole_eval (p : LaurentPolynomial K) (hp : LaurentOrderAtLeast (-1) p)
    (d : K) (hd : d ≠ 0) : (clearFrequencyPole p).eval d =
      d*LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd) p := by
  have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd)) (toLaurent_clearFrequencyPole p hp)
  simpa only [LaurentPolynomial.eval₂_toLaurent,eval₂_id,map_mul,LaurentPolynomial.eval₂_T,zpow_one,Units.val_mk0] using h

/-- Average the evaluations at `d` and `-d` after a possible simple pole is
cleared. The difference in the numerator has zero constant coefficient. -/
def evenFrequencyPolynomial (p : LaurentPolynomial K) : Polynomial K :=
  let P := clearFrequencyPole p
  C (2⁻¹:K)*(P-P.comp (C (-1)*X)).divX

theorem coeff_evenFrequencyPolynomial (p : LaurentPolynomial K) (n : ℕ) :
    (evenFrequencyPolynomial p).coeff n=(2⁻¹:K)*(p.coeff n-p.coeff n*(-1)^(n+1)) := by
  rw [evenFrequencyPolynomial,coeff_C_mul,coeff_divX,coeff_sub,comp_C_mul_X_coeff,coeff_clearFrequencyPole]
  push_cast
  rw [add_sub_cancel_right]

theorem evenFrequencyPolynomial_eval (p : LaurentPolynomial K) (hp : LaurentOrderAtLeast (-1) p)
    (d : K) (hd : d ≠ 0) :
    (evenFrequencyPolynomial p).eval d =
      (LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd) p+
        LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 (-d) (neg_ne_zero.mpr hd)) p)/2 := by
  let P := clearFrequencyPole p
  let A := P-P.comp (C (-1)*X)
  have hP (v : K) (hv : v ≠ 0) : P.eval v =
      v*LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 v hv) p := clearFrequencyPole_eval p hp v hv
  have hA₀ : A.coeff 0 = 0 := by
    rw [show A=P-P.comp (C (-1)*X) from rfl,coeff_sub,comp_C_mul_X_coeff,pow_zero,mul_one,sub_self]
  have he := congrArg (Polynomial.eval d) (divX_mul_X_add A)
  rw [hA₀,map_zero,add_zero,eval_mul,eval_X] at he
  change A.divX.eval d*d = (P-P.comp (C (-1)*X)).eval d at he
  rw [eval_sub,eval_comp,eval_mul,eval_C,eval_X,neg_one_mul,hP d hd,hP (-d) (neg_ne_zero.mpr hd)] at he
  have he' : A.divX.eval d =
      LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd) p+
      LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 (-d) (neg_ne_zero.mpr hd)) p := by
    apply mul_right_cancel₀ hd
    linear_combination he
  change (C (2⁻¹:K)*A.divX).eval d = _
  rw [eval_mul,eval_C,he']
  ring

theorem clearFrequencyPole_natDegree_le (p : LaurentPolynomial K) (hp : LaurentRange (-1) 6 p) :
    (clearFrequencyPole p).natDegree≤7 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_clearFrequencyPole]
  exact hp.coeff_zero _ (Or.inr (by omega))

theorem evenFrequencyPolynomial_natDegree_le (p : LaurentPolynomial K) (hp : LaurentRange (-1) 6 p) :
    (evenFrequencyPolynomial p).natDegree≤6 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_evenFrequencyPolynomial,hp.coeff_zero (n:ℤ) (Or.inr (by omega))]
  ring

theorem evenFrequencyPolynomial_coeff_five (p : LaurentPolynomial K) :
    (evenFrequencyPolynomial p).coeff 5=0 := by rw [coeff_evenFrequencyPolynomial]; norm_num

theorem evenFrequencyPolynomial_coeff_six (p : LaurentPolynomial K) :
    (evenFrequencyPolynomial p).coeff 6=p.coeff 6 := by
  rw [coeff_evenFrequencyPolynomial]
  norm_num
  ring

def circularFrequencyChartSix (x : CircularParameters K) (y : CircularCompletion K) (s : K) : Polynomial K :=
  evenFrequencyPolynomial (circularSignedLinearMinor x y s 1)

def circularFrequencyChartEvenBase (x : CircularParameters K) (y : CircularCompletion K) (s : K) : Polynomial K :=
  evenFrequencyPolynomial (circularSignedLinearMinor x y s 2)

def circularFrequencyChartFour (x : CircularParameters K) (y : CircularCompletion K) (s : K) : Polynomial K :=
  circularFrequencyChartSix x y s-C (2*(1+x.eta^4))*circularFrequencyChartEvenBase x y s

def circularFrequencyChartSeven (x : CircularParameters K) (y : CircularCompletion K) (s : K) : Polynomial K :=
  clearFrequencyPole (circularSignedLinearMinor x y s 1)

theorem circularFrequencyChartFour_natDegree_le (x : CircularParameters K) (y : CircularCompletion K)
    (s : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    (circularFrequencyChartFour x y s).natDegree≤4 := by
  unfold circularFrequencyChartFour circularFrequencyChartSix circularFrequencyChartEvenBase
  refine degree_four_after_leading_cancellation _ _ _
    (evenFrequencyPolynomial_natDegree_le _ (circularSignedLinearMinor_range x y s hs ha 1))
    (evenFrequencyPolynomial_natDegree_le _ (circularSignedLinearMinor_range x y s hs ha 2))
    (evenFrequencyPolynomial_coeff_five _) (evenFrequencyPolynomial_coeff_five _) ?_
  rw [evenFrequencyPolynomial_coeff_six,evenFrequencyPolynomial_coeff_six,
    circularSignedLinearMinor_differential_top_exact x y s hs ha hw,
    circularSignedLinearMinor_algebraic_top_exact x y s hs ha hw]
  ring

theorem circularFrequencyChartSix_natDegree (x : CircularParameters K) (y : CircularCompletion K)
    (s : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0)
    (hν : x.eta^4 ≠ 1) (hν' : 1+x.eta^4 ≠ 0) : (circularFrequencyChartSix x y s).natDegree=6 := by
  have hRange := circularSignedLinearMinor_range x y s hs ha 1
  have h := evenFrequencyPolynomial_natDegree_le _ hRange
  refine le_antisymm h (le_natDegree_of_ne_zero ?_)
  rw [circularFrequencyChartSix,evenFrequencyPolynomial_coeff_six,circularSignedLinearMinor_differential_top_exact x y s hs ha hw]
  exact mul_ne_zero (pow_ne_zero _ hs) (div_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) hw) (pow_ne_zero _ (sub_ne_zero.mpr hν))) hν') (pow_ne_zero _ ha))

theorem circularFrequencyChartSeven_natDegree (x : CircularParameters K) (y : CircularCompletion K)
    (s : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0)
    (hν : x.eta^4 ≠ 1) (hν' : 1+x.eta^4 ≠ 0) : (circularFrequencyChartSeven x y s).natDegree=7 := by
  have hRange := circularSignedLinearMinor_range x y s hs ha 1
  have h := clearFrequencyPole_natDegree_le _ hRange
  refine le_antisymm h (le_natDegree_of_ne_zero ?_)
  rw [circularFrequencyChartSeven,coeff_clearFrequencyPole]
  norm_num only [Nat.cast_ofNat,show (7:ℤ)-1=6 by decide]
  rw [circularSignedLinearMinor_differential_top_exact x y s hs ha hw]
  exact mul_ne_zero (pow_ne_zero _ hs) (div_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) hw) (pow_ne_zero _ (sub_ne_zero.mpr hν))) hν') (pow_ne_zero _ ha))

/-- Choices of modulus in the manuscript frequency charts. -/
inductive CircularFrequencyChart where
  | six
  | four
  | seven

def CircularFrequencyChart.modulus (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (s : K) : Polynomial K :=
  match chart with
  | .six => circularFrequencyChartSix x y s
  | .four => circularFrequencyChartFour x y s
  | .seven => circularFrequencyChartSeven x y s

def CircularFrequencyChart.secondMember (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (s : K) : LaurentPolynomial K :=
  match chart with
  | .six | .four => (circularFrequencyChartEvenBase x y s).toLaurent
  | .seven => circularSignedLinearMinor x y s 2

/-- Both evaluations of the linear minors at a nonzero frequency suffice
for all three charts. At a physical frequency the second evaluation comes
from complex conjugating the first. -/
theorem CircularFrequencyChart.linear_vanishes (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (s d : K) (hd : d ≠ 0)
    (hpos : ∀ j : Fin 3, LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd) (circularSignedLinearMinor x y s j)=0)
    (hneg : ∀ j : Fin 3, LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 (-d) (neg_ne_zero.mpr hd)) (circularSignedLinearMinor x y s j)=0) :
    (chart.modulus x y s).eval d=0 ∧
      LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd) (chart.secondMember x y s)=0 := by
  have hEven (j : Fin 3) : (evenFrequencyPolynomial (circularSignedLinearMinor x y s j)).eval d=0 := by
    rw [evenFrequencyPolynomial_eval _ (circularSignedLinearMinor_simplePole x y s j) d hd,hpos,hneg,add_zero,zero_div]
  have h₆ : (circularFrequencyChartSix x y s).eval d=0 := hEven 1
  have h₂ : (circularFrequencyChartEvenBase x y s).eval d=0 := hEven 2
  cases chart
  · exact ⟨h₆, by change LaurentPolynomial.eval₂ _ _ (circularFrequencyChartEvenBase x y s).toLaurent=0
                  rwa [LaurentPolynomial.eval₂_toLaurent,eval₂_id]⟩
  · constructor
    · change (circularFrequencyChartFour x y s).eval d=0
      rw [circularFrequencyChartFour,eval_sub,eval_mul,h₆,h₂,mul_zero,sub_zero]
    · change LaurentPolynomial.eval₂ _ _ (circularFrequencyChartEvenBase x y s).toLaurent=0
      rwa [LaurentPolynomial.eval₂_toLaurent,eval₂_id]
  · constructor
    · change (circularFrequencyChartSeven x y s).eval d=0
      rw [circularFrequencyChartSeven,clearFrequencyPole_eval _ (circularSignedLinearMinor_simplePole x y s 1) d hd,
        hpos,mul_zero]
    · exact hpos 2

end

end GarrenBoozer.Generic
