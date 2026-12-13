import GarrenBoozer.Generic.CircularParameterCompletion
import GarrenBoozer.Generic.CircularQuadraticReduction

namespace GarrenBoozer.Generic

open Polynomial NearAxis

noncomputable section

local notation "R" => RegularCircularCoordinateRing
private abbrev P := regularCircularRecurrence

private theorem regularCircularLinear_eval {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.Regular) (s k t : K) (j : Fin 3) :
    let f := regularCircularParameterEval x hx
    (P.map f).linearRows s s⁻¹ k t j = circularLinearFrequencyRows x (solveCircularCompletion x) s k t j := by
  intro f
  apply CircularRecurrenceScalars.linearRows_eq
  · exact regularCircularPitch_eval x hx
  · exact congrArg CircularParameters.eta (regularCircularParameters_eval x hx)
  · dsimp only
    intro a b c d
    rw [CircularRecurrenceScalars.map_comp]
    exact congrFun (regularCircularRecurrence_eval x hx _ _ _ a b c d) j

theorem regularCircularObstruction_eval {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.Regular) :
    AddMonoidAlgebra.mapRingHom ℤ (regularCircularParameterEval x hx) P.canonicalDet =
      circularCanonicalObstructionRaw x (solveCircularCompletion x) := by
  rw [CircularRecurrenceScalars.map_canonicalDet]
  let f := regularCircularParameterEval x hx
  let Q := P.map f
  have hHalf : Q.half = (2 : K)⁻¹ := regularCircularRecurrence_half_eval x hx
  change Q.canonicalDet = _
  apply Q.canonicalDet_eq x _
  · intro k t j
    simpa only [inv_one] using regularCircularLinear_eval x hx 1 k t j
  · intro k t j
    rw [hHalf]
    exact regularCircularLinear_eval x hx 2 k t j
  · intro j
    apply Q.canonicalRows_eq x _ (regularCircularPitch_eval x hx)
      (congrArg CircularParameters.eta (regularCircularParameters_eval x hx)) hHalf
    dsimp only
    intro a b c d
    dsimp only [Q]
    rw [CircularRecurrenceScalars.map_comp]
    exact congrFun (regularCircularRecurrence_eval x hx _ _ _ a b c d) j

def regularCircularMinor (j : Fin 3) : LaurentPolynomial R :=
  P.linearRows 1 1 0 1 0*P.linearRows 1 1 1 0 j-P.linearRows 1 1 1 0 0*P.linearRows 1 1 0 1 j

theorem regularCircularMinor_eval {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.Regular) (j : Fin 3) :
    AddMonoidAlgebra.mapRingHom ℤ (regularCircularParameterEval x hx) (regularCircularMinor j) =
      circularSignedLinearMinor x (solveCircularCompletion x) 1 j := by
  simp only [regularCircularMinor,circularSignedLinearMinor,map_sub,map_mul,
    CircularRecurrenceScalars.map_linearRows,map_one,map_zero]
  have h (k t : K) (i : Fin 3) :=
    regularCircularLinear_eval x hx 1 k t i
  simp only [inv_one] at h
  rw [h,h,h,h]

private def clearPole (p : LaurentPolynomial R) : Polynomial R := (LaurentPolynomial.T 1*p).trunc

private def evenPoly (p : LaurentPolynomial R) : Polynomial R :=
  let q := clearPole p
  C P.half*(q-q.comp (C (-1)*X)).divX

private theorem clearPole_map {K : Type*} [Field K] (f : R →+* K) (p : LaurentPolynomial R) :
    (clearPole p).map f = clearFrequencyPole (AddMonoidAlgebra.mapRingHom ℤ f p) := by
  ext i
  rw [coeff_map,clearFrequencyPole]
  change f ((LaurentPolynomial.T 1*p).coeff i) =
    (LaurentPolynomial.T 1*AddMonoidAlgebra.mapRingHom ℤ f p).coeff i
  rw [← AddMonoidAlgebra.coeff_mapRingHom,map_mul]
  simp only [LaurentPolynomial.T,AddMonoidAlgebra.mapRingHom_single,map_one]

private theorem evenPoly_eval {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.Regular) (p : LaurentPolynomial R) :
    (evenPoly p).map (regularCircularParameterEval x hx) =
      evenFrequencyPolynomial (AddMonoidAlgebra.mapRingHom ℤ (regularCircularParameterEval x hx) p) := by
  let f := regularCircularParameterEval x hx
  have hh : f P.half = (2 : K)⁻¹ := regularCircularRecurrence_half_eval x hx
  have hDivX (q : Polynomial R) : q.divX.map f = (q.map f).divX := by
    ext i
    simp only [coeff_map,coeff_divX]
  change (evenPoly p).map f = _
  simp only [evenPoly,evenFrequencyPolynomial,Polynomial.map_mul,map_C,hh,hDivX,
    Polynomial.map_sub,map_comp,map_X,Polynomial.map_neg,Polynomial.map_one,map_neg,map_one,clearPole_map]
  rfl

/-- The three actual chart polynomials in the regular coordinate ring.
Only the regular background denominator has been inverted at this stage. -/
def CircularFrequencyChart.localizedModulus (chart : CircularFrequencyChart) : Polynomial R :=
  match chart with
  | .six => evenPoly (regularCircularMinor 1)
  | .four => evenPoly (regularCircularMinor 1)-C (2*(1+P.eta^4))*evenPoly (regularCircularMinor 2)
  | .seven => clearPole (regularCircularMinor 1)

def CircularFrequencyChart.localizedSecondMember (chart : CircularFrequencyChart) : LaurentPolynomial R :=
  match chart with
  | .six | .four => (evenPoly (regularCircularMinor 2)).toLaurent
  | .seven => regularCircularMinor 2

theorem CircularFrequencyChart.localizedModulus_eval {K : Type*} [Field K] [CharZero K]
    (chart : CircularFrequencyChart) (x : CircularParameters K) (hx : x.Regular) :
    chart.localizedModulus.map (regularCircularParameterEval x hx) =
      chart.modulus x (solveCircularCompletion x) 1 := by
  have hEta : regularCircularParameterEval x hx P.eta = x.eta :=
    congrArg CircularParameters.eta (regularCircularParameters_eval x hx)
  cases chart <;>
    simp [localizedModulus,modulus,circularFrequencyChartSix,circularFrequencyChartFour,
      circularFrequencyChartSeven,circularFrequencyChartEvenBase,evenPoly_eval,clearPole_map,
      regularCircularMinor_eval,hEta,map_ofNat]

theorem CircularFrequencyChart.localizedSecondMember_eval {K : Type*} [Field K] [CharZero K]
    (chart : CircularFrequencyChart) (x : CircularParameters K) (hx : x.Regular) :
    AddMonoidAlgebra.mapRingHom ℤ (regularCircularParameterEval x hx) chart.localizedSecondMember =
      chart.secondMember x (solveCircularCompletion x) 1 := by
  have hToLaurent (q : Polynomial R) :
      AddMonoidAlgebra.mapRingHom ℤ (regularCircularParameterEval x hx) q.toLaurent =
        (q.map (regularCircularParameterEval x hx)).toLaurent := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.map_add,map_add,hp,hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
        Polynomial.toLaurent_C_mul_X_pow,Polynomial.toLaurent_C_mul_X_pow,
        ← LaurentPolynomial.single_eq_C_mul_T,← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.mapRingHom_single]
  cases chart <;>
    simp [localizedSecondMember,secondMember,circularFrequencyChartEvenBase,
      evenPoly_eval,regularCircularMinor_eval,hToLaurent]

end

end GarrenBoozer.Generic
