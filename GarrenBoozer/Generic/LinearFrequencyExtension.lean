import GarrenBoozer.Generic.LinearChartCoordinateNorm
import Mathlib.Basic.Complex.Basic

/-! Evaluation of the actual frequency charts after extending scalars. -/

namespace GarrenBoozer.Generic

open Polynomial
open scoped ComplexConjugate

noncomputable section

variable {K S : Type*} [Field K] [Field S] [CharZero K] [CharZero S]

theorem clearFrequencyPole_map (ι : K →+* S) (p : LaurentPolynomial K) :
    (clearFrequencyPole p).map ι=clearFrequencyPole (AddMonoidAlgebra.mapRingHom ℤ ι p) := by
  ext n
  rw [coeff_map,coeff_clearFrequencyPole,coeff_clearFrequencyPole,AddMonoidAlgebra.coeff_mapRingHom]

theorem evenFrequencyPolynomial_map (ι : K →+* S) (p : LaurentPolynomial K) :
    (evenFrequencyPolynomial p).map ι=evenFrequencyPolynomial (AddMonoidAlgebra.mapRingHom ℤ ι p) := by
  ext n
  rw [coeff_map,coeff_evenFrequencyPolynomial,coeff_evenFrequencyPolynomial]
  simp only [AddMonoidAlgebra.coeff_mapRingHom,map_mul,map_inv₀,map_ofNat,map_sub,map_pow,map_neg,map_one]

theorem LaurentOrderAtLeast.map {q : LaurentPolynomial K} {k : ℤ} (hq : LaurentOrderAtLeast k q)
    (ι : K →+* S) : LaurentOrderAtLeast k (AddMonoidAlgebra.mapRingHom ℤ ι q) := by
  intro j hj
  apply hq j
  rw [Finsupp.mem_support_iff] at hj ⊢
  intro hz
  exact hj (by rw [AddMonoidAlgebra.coeff_mapRingHom,hz,map_zero])

theorem clearFrequencyPole_eval₂ (ι : K →+* S) (p : LaurentPolynomial K)
    (hp : LaurentOrderAtLeast (-1) p) (d : S) (hd : d ≠ 0) :
    (clearFrequencyPole p).eval₂ ι d=d*LaurentPolynomial.eval₂ ι (Units.mk0 d hd) p := by
  rw [eval₂_eq_eval_map,clearFrequencyPole_map,clearFrequencyPole_eval _ (hp.map ι) d hd,
    LaurentPolynomial.eval₂_mapRingHom,RingHom.id_comp]

theorem evenFrequencyPolynomial_eval₂ (ι : K →+* S) (p : LaurentPolynomial K)
    (hp : LaurentOrderAtLeast (-1) p) (d : S) (hd : d ≠ 0) :
    (evenFrequencyPolynomial p).eval₂ ι d =
      (LaurentPolynomial.eval₂ ι (Units.mk0 d hd) p+
        LaurentPolynomial.eval₂ ι (Units.mk0 (-d) (neg_ne_zero.mpr hd)) p)/2 := by
  rw [eval₂_eq_eval_map,evenFrequencyPolynomial_map,evenFrequencyPolynomial_eval _ (hp.map ι) d hd,
    LaurentPolynomial.eval₂_mapRingHom,LaurentPolynomial.eval₂_mapRingHom,RingHom.id_comp]

theorem CircularFrequencyChart.linear_vanishes_eval₂ (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (s : K) (ι : K →+* S) (d : S) (hd : d ≠ 0)
    (hpos : ∀ j : Fin 3, LaurentPolynomial.eval₂ ι (Units.mk0 d hd) (circularSignedLinearMinor x y s j)=0)
    (hneg : ∀ j : Fin 3, LaurentPolynomial.eval₂ ι (Units.mk0 (-d) (neg_ne_zero.mpr hd)) (circularSignedLinearMinor x y s j)=0) :
    (chart.modulus x y s).eval₂ ι d=0 ∧
      LaurentPolynomial.eval₂ ι (Units.mk0 d hd) (chart.secondMember x y s)=0 := by
  have hEven (j : Fin 3) : (evenFrequencyPolynomial (circularSignedLinearMinor x y s j)).eval₂ ι d=0 := by
    rw [evenFrequencyPolynomial_eval₂ ι _ (circularSignedLinearMinor_simplePole x y s j) d hd,hpos,hneg,add_zero,zero_div]
  have h₆ : (circularFrequencyChartSix x y s).eval₂ ι d=0 := hEven 1
  have h₂ : (circularFrequencyChartEvenBase x y s).eval₂ ι d=0 := hEven 2
  cases chart
  · exact ⟨h₆, by change LaurentPolynomial.eval₂ _ _ (circularFrequencyChartEvenBase x y s).toLaurent=0
                  rwa [LaurentPolynomial.eval₂_toLaurent]⟩
  · constructor
    · change (circularFrequencyChartFour x y s).eval₂ ι d=0
      rw [circularFrequencyChartFour,eval₂_sub,eval₂_mul,h₆,h₂,mul_zero,sub_zero]
    · change LaurentPolynomial.eval₂ _ _ (circularFrequencyChartEvenBase x y s).toLaurent=0
      rwa [LaurentPolynomial.eval₂_toLaurent]
  · constructor
    · change (circularFrequencyChartSeven x y s).eval₂ ι d=0
      rw [circularFrequencyChartSeven,clearFrequencyPole_eval₂ ι _ (circularSignedLinearMinor_simplePole x y s 1) d hd,
        hpos,mul_zero]
    · exact hpos 2

theorem CircularFrequencyChart.canonicalCoordinateDet_excludes_eval₂ (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (hx : x.Regular) (n : ℕ)
    (hDegree : (chart.modulus x y 1).natDegree=n+1) (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0)
    (hn : chart.canonicalCoordinateDet x y hx n h₀ ≠ 0) (ι : K →+* S) (d : S) (hd : d ≠ 0)
    (hpos : ∀ j : Fin 3, LaurentPolynomial.eval₂ ι (Units.mk0 d hd) (circularSignedLinearMinor x y 1 j)=0)
    (hneg : ∀ j : Fin 3, LaurentPolynomial.eval₂ ι (Units.mk0 (-d) (neg_ne_zero.mpr hd)) (circularSignedLinearMinor x y 1 j)=0) :
    LaurentPolynomial.eval₂ ι (Units.mk0 d hd) (circularCanonicalObstruction x y hx) ≠ 0 := by
  let a := normalizedFrequencyCoefficients (chart.modulus x y 1) n
  let p := monicModulus a
  let f := chart.secondMember x y 1
  let q := circularCanonicalObstruction x y hx
  have ha₀ : a 0 ≠ 0 := normalizedFrequencyCoefficients_zero_ne _ h₀
  have hp₀ : p.coeff 0 ≠ 0 := by rwa [show p=monicModulus a from rfl,monicModulus_coeff_zero]
  let V := quotientLaurentEvaluation p hp₀
  have hNorm : (mulEnd (K:=K) (V f+V q)).det ≠ 0 := by
    change (quotientMulMatrix a (coordinateLaurentEvaluation a ha₀ (f+q)).coeff).det ≠ 0 at hn
    rw [quotientCoordinateEvaluation_det a ha₀] at hn
    simpa only [map_add] using hn
  let : Module.Finite K (AdjoinRoot p) := Module.Finite.of_basis (quotientPowerBasis a)
  obtain ⟨hpm,hfm⟩ := chart.linear_vanishes_eval₂ x y 1 ι d hd hpos hneg
  have hp : p.eval₂ ι d=0 := by
    rw [show p=monicModulus a from rfl,monicModulus_normalizedFrequencyCoefficients _ hDegree,eval₂_mul,hpm,mul_zero]
  have hf : AdjoinRoot.lift ι d hp (V f)=0 := by
    change AdjoinRoot.lift ι d hp (quotientLaurentEvaluation p hp₀ f)=0
    rwa [quotientLaurentEvaluation_lift p hp₀ _ d hd hp]
  have hq := quotient_norm_excludes_common_zero p (V f) (V q) hNorm ι d hp hf
  change AdjoinRoot.lift ι d hp (quotientLaurentEvaluation p hp₀ q) ≠ 0 at hq
  rwa [quotientLaurentEvaluation_lift p hp₀ _ d hd hp] at hq

theorem realLaurent_eval_conj (p : LaurentPolynomial ℝ) (u : ℂˣ) :
    conj (LaurentPolynomial.eval₂ Complex.ofRealHom u p) =
      LaurentPolynomial.eval₂ Complex.ofRealHom (Units.map (starRingEnd ℂ).toMonoidHom u) p := by
  let c : ℂ →+* ℂ := starRingEnd ℂ
  let v := Units.map c.toMonoidHom u
  have hpow (j : ℤ) : c (u^j).val=(v^j).val := by
    change (Units.map c.toMonoidHom (u^j)).val=(v^j).val
    rw [map_zpow]
  change c (LaurentPolynomial.eval₂ Complex.ofRealHom u p) = LaurentPolynomial.eval₂ Complex.ofRealHom v p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | C_mul_T j a =>
    rw [map_mul,map_mul,map_mul,LaurentPolynomial.eval₂_C,LaurentPolynomial.eval₂_T,
      LaurentPolynomial.eval₂_C,LaurentPolynomial.eval₂_T,hpow]
    rw [show c (Complex.ofRealHom a)=Complex.ofRealHom a from Complex.conj_ofReal a]

theorem realLaurent_toroidal_neg_eq_zero (p : LaurentPolynomial ℝ) (m : ℤ) (hm : m ≠ 0) :
    let d := (m : ℂ)*Complex.I
    let hd : d ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    LaurentPolynomial.eval₂ Complex.ofRealHom (Units.mk0 d hd) p = 0 →
    LaurentPolynomial.eval₂ Complex.ofRealHom (Units.mk0 (-d) (neg_ne_zero.mpr hd)) p = 0 := by
  intro d hd h
  have hu : Units.map (starRingEnd ℂ).toMonoidHom (Units.mk0 d hd)=Units.mk0 (-d) (neg_ne_zero.mpr hd) := by
    apply Units.ext
    change conj ((m:ℂ)*Complex.I) = -((m:ℂ)*Complex.I)
    rw [map_mul,map_intCast,Complex.conj_I,mul_neg]
  simpa only [h,map_zero,hu,eq_comm] using realLaurent_eval_conj p (Units.mk0 d hd)

/-- Real chart coefficients and the integer toroidal frequency supply the
opposite-frequency vanishing condition by conjugation. -/
theorem CircularFrequencyChart.canonicalCoordinateDet_excludes_toroidalMode (chart : CircularFrequencyChart)
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular) (n : ℕ)
    (hDegree : (chart.modulus x y 1).natDegree=n+1) (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0)
    (hn : chart.canonicalCoordinateDet x y hx n h₀ ≠ 0) (m : ℤ) (hm : m ≠ 0) :
    let d := (m:ℂ)*Complex.I
    let hd : d ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    (∀ j : Fin 3, LaurentPolynomial.eval₂ Complex.ofRealHom (Units.mk0 d hd) (circularSignedLinearMinor x y 1 j)=0) →
    LaurentPolynomial.eval₂ Complex.ofRealHom (Units.mk0 d hd) (circularCanonicalObstruction x y hx) ≠ 0 := by
  intro d hd hpos
  apply chart.canonicalCoordinateDet_excludes_eval₂ x y hx n hDegree h₀ hn Complex.ofRealHom d hd hpos
  intro j
  exact realLaurent_toroidal_neg_eq_zero _ m hm (hpos j)

end

end GarrenBoozer.Generic
