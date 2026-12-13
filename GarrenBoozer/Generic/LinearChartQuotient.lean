import GarrenBoozer.Generic.LinearFrequencyCharts
import GarrenBoozer.Generic.LinearCanonicalForcing
import GarrenBoozer.Generic.FrequencyQuotientEvaluation
import GarrenBoozer.Generic.NormCriterion

/-! Quotient evaluation of the actual frequency-chart polynomials. -/

namespace GarrenBoozer.Generic

open Polynomial LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K]

theorem quotientLaurentEvaluation_lift {S : Type*} [Field S] (p : Polynomial K)
    (h₀ : p.coeff 0 ≠ 0) (ι : K →+* S) (d : S) (hd : d ≠ 0) (hp : p.eval₂ ι d=0)
    (q : LaurentPolynomial K) :
    AdjoinRoot.lift ι d hp (quotientLaurentEvaluation p h₀ q) =
      LaurentPolynomial.eval₂ ι (Units.mk0 d hd) q := by
  let L := AdjoinRoot.lift ι d hp
  let u := frequencyQuotientUnit p h₀
  let v := Units.mk0 d hd
  have hu : Units.map L.toMonoidHom u=v := by
    apply Units.ext
    change L u.val = d
    rw [show u.val=AdjoinRoot.root p from frequencyQuotientUnit_value p h₀]
    exact AdjoinRoot.lift_root hp
  have he (j : ℤ) : L (u^j).val = (v^j).val := by
    change (Units.map L.toMonoidHom (u^j)).val = _
    rw [map_zpow,hu]
  change L (LaurentPolynomial.eval₂ (AdjoinRoot.of p) u q) = LaurentPolynomial.eval₂ ι v q
  induction q using LaurentPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | C_mul_T j c =>
    rw [map_mul,map_mul,map_mul,LaurentPolynomial.eval₂_C,LaurentPolynomial.eval₂_T,
      LaurentPolynomial.eval₂_C,LaurentPolynomial.eval₂_T,he]
    rw [show L (AdjoinRoot.of p c)=ι c from AdjoinRoot.lift_of hp]

variable [CharZero K]

def CircularFrequencyChart.obstructionNorm (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (s : K)
    (h₀ : (chart.modulus x y s).coeff 0 ≠ 0) (q : LaurentPolynomial K) : K :=
  let p := chart.modulus x y s
  let V := quotientLaurentEvaluation p h₀
  (mulEnd (K:=K) (V (chart.secondMember x y s)+V q)).det

/-- The computation of the norm and the simultaneous zero condition
refer to the same Laurent response and obstruction in the quotient. -/
theorem CircularFrequencyChart.obstruction_ne_zero (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (s d : K) (hd : d ≠ 0)
    (h₀ : (chart.modulus x y s).coeff 0 ≠ 0) (q : LaurentPolynomial K)
    (hn : chart.obstructionNorm x y s h₀ q ≠ 0)
    (hpos : ∀ j : Fin 3, LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd)
      (circularSignedLinearMinor x y s j)=0)
    (hneg : ∀ j : Fin 3, LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 (-d) (neg_ne_zero.mpr hd))
      (circularSignedLinearMinor x y s j)=0) :
    LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd) q ≠ 0 := by
  let p := chart.modulus x y s
  let f := chart.secondMember x y s
  have hpnz : p ≠ 0 := by intro hz; exact h₀ (by rw [show chart.modulus x y s=p from rfl,hz,Polynomial.coeff_zero])
  let : Module.Finite K (AdjoinRoot p) := (AdjoinRoot.powerBasis hpnz).finite
  obtain ⟨hp,hf⟩ := chart.linear_vanishes x y s d hd hpos hneg
  have hp' : p.eval₂ (RingHom.id K) d=0 := by rwa [eval₂_id]
  have hf' : AdjoinRoot.lift (RingHom.id K) d hp' (quotientLaurentEvaluation p h₀ f)=0 := by
    rw [quotientLaurentEvaluation_lift p h₀ _ d hd hp']
    exact hf
  have hq' := quotient_norm_excludes_common_zero p (quotientLaurentEvaluation p h₀ f)
    (quotientLaurentEvaluation p h₀ q) hn (RingHom.id K) d hp' hf'
  rwa [quotientLaurentEvaluation_lift p h₀ _ d hd hp'] at hq'

def CircularFrequencyChart.canonicalNorm (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (hx : x.Regular)
    (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0) : K :=
  chart.obstructionNorm x y 1 h₀ (circularCanonicalObstruction x y hx)

theorem CircularFrequencyChart.canonicalObstruction_ne_zero (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (hx : x.Regular) (d : K) (hd : d ≠ 0)
    (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0) (hn : chart.canonicalNorm x y hx h₀ ≠ 0)
    (hpos : ∀ j : Fin 3, LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd)
      (circularSignedLinearMinor x y 1 j)=0)
    (hneg : ∀ j : Fin 3, LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 (-d) (neg_ne_zero.mpr hd))
      (circularSignedLinearMinor x y 1 j)=0) :
    LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd) (circularCanonicalObstruction x y hx) ≠ 0 :=
  chart.obstruction_ne_zero x y 1 d hd h₀ (circularCanonicalObstruction x y hx) hn hpos hneg

end

end GarrenBoozer.Generic
