import GarrenBoozer.Generic.LinearFrequencyCharts
import Mathlib.Algebra.Polynomial.Roots

/-! A finite exact evaluation certificate for each pole-cleared minor. -/

namespace GarrenBoozer.Generic

open Polynomial LaurentPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The degree bound on the actual Laurent minor makes eight distinct
nonzero evaluations sufficient to certify the full cleared polynomial. -/
theorem circularSignedLinearMinor_eq_of_evaluations (x : CircularParameters K) (y : CircularCompletion K)
    (s : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (j : Fin 3) (p : Polynomial K) (hp : p.natDegree ≤ 7)
    (points : Finset K) (hc : 7 < points.card) (hn : ∀ d ∈ points, d ≠ 0)
    (he : ∀ (d : K) (hd : d ∈ points),
      d*LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d (hn d hd)) (circularSignedLinearMinor x y s j)=p.eval d) :
    LaurentPolynomial.T 1*circularSignedLinearMinor x y s j=p.toLaurent := by
  let G := circularSignedLinearMinor x y s j
  let P := clearFrequencyPole G
  have hPole := circularSignedLinearMinor_simplePole x y s j
  have hP : P.natDegree ≤ 7 := clearFrequencyPole_natDegree_le G (circularSignedLinearMinor_range x y s hs ha j)
  have hEq : P=p := eq_of_natDegree_lt_card_of_eval_eq' P p points (fun d hd =>
    (clearFrequencyPole_eval G hPole d (hn d hd)).trans (he d hd)) ((max_le hP hp).trans_lt hc)
  rw [← hEq]
  exact (toLaurent_clearFrequencyPole G hPole).symm

end GarrenBoozer.Generic
