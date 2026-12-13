import GarrenBoozer.Generic.LinearWitnessInterpolation

/-! Low-degree finite-field specialization of the actual first Laurent row. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial

variable {K : Type*} [Field K]

/-- Four distinct nonzero evaluations certify the whole first response row.
Unlike the cubic-row bound, the first-row bound holds in characteristic
different from two. -/
theorem circularFirstLinearRow_eq_of_four_evaluations (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2:K) ≠ 0)
    (p : Polynomial K) (hp : p.natDegree≤3) (points : Finset K) (hc : 3<points.card)
    (hn : ∀ d ∈ points, d ≠ 0) (he : ∀ (d : K) (hd : d ∈ points),
      d*LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d (hn d hd)) (circularLinearFrequencyRows x y s k t 0)=p.eval d) :
    T 1*circularLinearFrequencyRows x y s k t 0=p.toLaurent := by
  let G := circularLinearFrequencyRows x y s k t 0
  let P := LaurentPolynomial.trunc (T 1*G)
  have hr := circularLinearFrequencyFirstRow_range x y s k t hs ha h2
  have hPole := hr.orderAtLeast
  have hReg : LaurentOrderAtLeast 0 (T 1*G) := by
    simpa only [show (1:ℤ)+(-1)=0 by decide] using (laurentOrderAtLeast_T (R:=K) 1).mul hPole
  have hLaurent : P.toLaurent=T 1*G := toLaurent_trunc_of_regular hReg
  have hP : P.natDegree≤3 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    change (T 1*G).coeff (n:ℤ)=0
    simpa only [map_one,one_mul] using
      (laurentCoeff_monomial_mul G 1 1 (n:ℤ)).trans (by rw [hr.coeff_zero _ (Or.inr (by omega)),mul_zero])
  have hEq : P=p := by
    refine eq_of_natDegree_lt_card_of_eval_eq' P p points ?_ ((max_le hP hp).trans_lt hc)
    intro d hd
    have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d (hn d hd))) hLaurent
    refine (show P.eval d = _ from ?_).trans (he d hd)
    simpa only [LaurentPolynomial.eval₂_toLaurent,eval₂_id,map_mul,LaurentPolynomial.eval₂_T,zpow_one,Units.val_mk0] using h
  rw [← hEq]
  exact hLaurent.symm

/-- Evaluate a Laurent polynomial from an exact pole-cleared certificate.
This supplies the first row in any of the power-coordinate quotient rings
without repeating the transverse recurrence. -/
theorem eval₂_eq_of_cleared_frequency {S : Type*} [CommRing S] (ι : K →+* S) (d : Sˣ)
    (G : LaurentPolynomial K) (p : Polynomial K) (hp : T 1*G=p.toLaurent) :
    LaurentPolynomial.eval₂ ι d G=d⁻¹.val*p.eval₂ ι d.val := by
  have h := congrArg (LaurentPolynomial.eval₂ ι d) hp
  rw [map_mul,LaurentPolynomial.eval₂_toLaurent,
    show LaurentPolynomial.eval₂ ι d (T 1)=d.val from by
      simpa only [Nat.cast_one,pow_one] using LaurentPolynomial.eval₂_T_n ι d 1] at h
  rw [← h,← mul_assoc,show d⁻¹.val*d.val=1 from d.inv_val,one_mul]

end GarrenBoozer.Generic
