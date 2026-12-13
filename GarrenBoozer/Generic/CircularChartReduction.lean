import GarrenBoozer.Generic.CircularQuadraticReduction
import GarrenBoozer.Generic.LinearFrequencyCharts

namespace GarrenBoozer.Generic

open Polynomial NearAxis

noncomputable section

namespace CircularRecurrenceScalars

universe u v

variable {R : Type u} {K : Type v} [CommRing R] [Field K]

def signedMinor (P : CircularRecurrenceScalars R) (j : Fin 3) : LaurentPolynomial R :=
  P.linearRows 1 1 0 1 0*P.linearRows 1 1 1 0 j-
    P.linearRows 1 1 1 0 0*P.linearRows 1 1 0 1 j

private def polePolynomial (p : LaurentPolynomial R) : R[X] :=
  (LaurentPolynomial.T 1*p).trunc

private theorem polePolynomial_map (f : R →+* K) (p : LaurentPolynomial R) :
    (polePolynomial p).map f = clearFrequencyPole (AddMonoidAlgebra.mapRingHom ℤ f p) := by
  ext i
  rw [coeff_map,clearFrequencyPole]
  change f ((LaurentPolynomial.T 1*p).coeff i) =
    (LaurentPolynomial.T 1*AddMonoidAlgebra.mapRingHom ℤ f p).coeff i
  rw [← AddMonoidAlgebra.coeff_mapRingHom,map_mul]
  simp only [LaurentPolynomial.T,AddMonoidAlgebra.mapRingHom_single,map_one]

private def evenPolynomial (h : R) (p : LaurentPolynomial R) : R[X] :=
  let q := polePolynomial p
  C h*(q-q.comp (C (-1)*X)).divX

private theorem evenPolynomial_map (f : R →+* K) (h : R) (hh : f h = (2 : K)⁻¹)
    (p : LaurentPolynomial R) :
    (evenPolynomial h p).map f = evenFrequencyPolynomial (AddMonoidAlgebra.mapRingHom ℤ f p) := by
  have hDivX (q : Polynomial R) : q.divX.map f = (q.map f).divX := by
    ext i
    simp only [coeff_map,coeff_divX]
  simp only [evenPolynomial,evenFrequencyPolynomial,Polynomial.map_mul,map_C,hh,hDivX,
    Polynomial.map_sub,Polynomial.map_comp,map_X,Polynomial.map_neg,Polynomial.map_one,map_neg,map_one,
    polePolynomial_map]

private theorem map_toLaurent (f : R →+* K) (q : Polynomial R) :
    AddMonoidAlgebra.mapRingHom ℤ f q.toLaurent = (q.map f).toLaurent := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      Polynomial.toLaurent_C_mul_X_pow,Polynomial.toLaurent_C_mul_X_pow,
      ← LaurentPolynomial.single_eq_C_mul_T,← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.mapRingHom_single]

def chartPolynomial (P : CircularRecurrenceScalars R) : CircularFrequencyChart → R[X]
  | .six => evenPolynomial P.half (P.signedMinor 1)
  | .four => evenPolynomial P.half (P.signedMinor 1)-
      C (2*(1+P.eta^4))*evenPolynomial P.half (P.signedMinor 2)
  | .seven => polePolynomial (P.signedMinor 1)

def chartRepresentative (P : CircularRecurrenceScalars R) : CircularFrequencyChart → LaurentPolynomial R
  | .six | .four => (evenPolynomial P.half (P.signedMinor 2)).toLaurent+P.canonicalDet
  | .seven => P.signedMinor 2+P.canonicalDet

theorem chartPolynomial_map (P : CircularRecurrenceScalars R) (f : R →+* K)
    (x : CircularParameters K) (y : CircularCompletion K) (hh : f P.half = (2 : K)⁻¹)
    (ha : f P.eta = x.eta)
    (hm : ∀ j, AddMonoidAlgebra.mapRingHom ℤ f (P.signedMinor j) = circularSignedLinearMinor x y 1 j)
    (chart : CircularFrequencyChart) : (P.chartPolynomial chart).map f = chart.modulus x y 1 := by
  cases chart <;>
    simp [chartPolynomial,CircularFrequencyChart.modulus,circularFrequencyChartSix,
      circularFrequencyChartFour,circularFrequencyChartSeven,circularFrequencyChartEvenBase,
      evenPolynomial_map f _ hh,polePolynomial_map,hm,ha,map_ofNat]

theorem chartRepresentative_map (P : CircularRecurrenceScalars R) (f : R →+* K)
    (x : CircularParameters K) (y : CircularCompletion K) (hh : f P.half = (2 : K)⁻¹)
    (hm : ∀ j, AddMonoidAlgebra.mapRingHom ℤ f (P.signedMinor j) = circularSignedLinearMinor x y 1 j)
    (hq : AddMonoidAlgebra.mapRingHom ℤ f P.canonicalDet = circularCanonicalObstructionRaw x y)
    (chart : CircularFrequencyChart) :
    AddMonoidAlgebra.mapRingHom ℤ f (P.chartRepresentative chart) =
      chart.secondMember x y 1+circularCanonicalObstructionRaw x y := by
  cases chart <;>
    simp [chartRepresentative,CircularFrequencyChart.secondMember,circularFrequencyChartEvenBase,
      evenPolynomial_map f _ hh,map_toLaurent,hm,hq]

theorem fromRing_map_chart_pair
    (x : CircularParameters R) (y : CircularCompletion R) (f : R →+* K)
    (w wInv etaInv half third : R) (hw : f w = (x.map f).w)
    (hW : f wInv = (f w)⁻¹) (hEta : f etaInv = (f x.eta)⁻¹)
    (hHalf : f half = (2 : K)⁻¹) (hThird : f third = (3 : K)⁻¹)
    (chart : CircularFrequencyChart) :
    let P := fromRing x y w wInv etaInv half third
    (P.chartPolynomial chart).map f = chart.modulus (x.map f) (y.map f) 1 ∧
      AddMonoidAlgebra.mapRingHom ℤ f (P.chartRepresentative chart) =
        chart.secondMember (x.map f) (y.map f) 1+circularCanonicalObstructionRaw (x.map f) (y.map f) := by
  intro P
  let Q := P.map f
  let a := x.map f
  let b := y.map f
  have hr {S : Type v} [CommRing S] (ι : K →+* S) (D : S → S)
      (angle : DiskPolynomial S → DiskPolynomial S) (κ τ κInv σ : S) (j : Fin 3) :
      (Q.map ι).rows D angle κ τ κInv σ j = circularCompatibilityRows a b ι D angle κ τ κInv σ j := by
    change ((P.map f).map ι).rows D angle κ τ κInv σ j = _
    rw [CircularRecurrenceScalars.map_comp]
    exact congrFun (fromRing_specializes x y f ι w wInv etaInv half third hw hW hEta hHalf hThird
      D angle κ τ κInv σ) j
  have hLin (s k t : K) (j : Fin 3) :
      Q.linearRows s s⁻¹ k t j = circularLinearFrequencyRows a b s k t j := by
    apply Q.linearRows_eq a b hw rfl
    dsimp only
    intro κ τ κInv σ
    exact hr _ _ _ κ τ κInv σ j
  have hMinor (j : Fin 3) : AddMonoidAlgebra.mapRingHom ℤ f (P.signedMinor j) =
      circularSignedLinearMinor a b 1 j := by
    simp only [signedMinor,circularSignedLinearMinor,map_sub,map_mul,map_linearRows,map_one,map_zero]
    exact congrArg₂ (· - ·)
      (congrArg₂ (· * ·) (by simpa only [inv_one] using hLin 1 0 1 0)
        (by simpa only [inv_one] using hLin 1 1 0 j))
      (congrArg₂ (· * ·) (by simpa only [inv_one] using hLin 1 1 0 0)
        (by simpa only [inv_one] using hLin 1 0 1 j))
  have hDet : AddMonoidAlgebra.mapRingHom ℤ f P.canonicalDet = circularCanonicalObstructionRaw a b := by
    rw [map_canonicalDet]
    change Q.canonicalDet = _
    apply Q.canonicalDet_eq a b
    · intro k t j
      simpa only [inv_one] using hLin 1 k t j
    · intro k t j
      rw [show Q.half = (2 : K)⁻¹ from hHalf]
      exact hLin 2 k t j
    · intro j
      apply Q.canonicalRows_eq a b hw rfl hHalf
      dsimp only
      intro κ τ κInv σ
      exact hr _ _ _ κ τ κInv σ j
  exact ⟨P.chartPolynomial_map f a b hHalf rfl hMinor chart,
    P.chartRepresentative_map f a b hHalf hMinor hDet chart⟩

end CircularRecurrenceScalars

end

end GarrenBoozer.Generic
