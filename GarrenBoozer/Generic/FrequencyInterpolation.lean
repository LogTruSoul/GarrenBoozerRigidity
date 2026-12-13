import GarrenBoozer.Generic.DeterminantPoles
import Mathlib.Algebra.Polynomial.Roots

/-! Exact interpolation for a Laurent frequency symbol with at most a simple pole. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial Polynomial

/-- Clearing a simple Laurent pole raises the degree by one. Strictly more
sample points than the resulting degree certify the whole cleared polynomial. -/
theorem LaurentRange.eq_poleCleared_of_evaluations {K : Type*} [Field K] {G : LaurentPolynomial K}
    {n : ℕ} (hG : LaurentRange (-1) n G) (p : Polynomial K) (hp : p.natDegree ≤ n+1)
    (points : Finset K) (hc : n+1 < points.card) (hn : ∀ d ∈ points, d ≠ 0)
    (he : ∀ (d : K) (hd : d ∈ points),
      d * LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d (hn d hd)) G = p.eval d) :
    T 1 * G = p.toLaurent := by
  let P := LaurentPolynomial.trunc (T 1 * G)
  have hr : LaurentRange 0 ((n : ℤ)+1) (T 1 * G) := by
    simpa only [map_one, one_mul, show (1 : ℤ)+(-1) = 0 by decide, add_comm (1 : ℤ) n] using
      (laurentRange_monomial (1 : K) 1).mul hG
  have hLaurent : P.toLaurent = T 1 * G := toLaurent_trunc_of_regular hr.orderAtLeast
  have hP : P.natDegree ≤ n+1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    change (T 1 * G).coeff (j : ℤ) = 0
    exact hr.coeff_zero _ (Or.inr (by omega))
  have hEq : P = p := by
    refine eq_of_natDegree_lt_card_of_eval_eq' P p points ?_ ((max_le hP hp).trans_lt hc)
    intro d hd
    have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d (hn d hd))) hLaurent
    refine (show P.eval d = _ from ?_).trans (he d hd)
    simpa only [LaurentPolynomial.eval₂_toLaurent, eval₂_id, map_mul, LaurentPolynomial.eval₂_T,
      zpow_one, Units.val_mk0] using h
  rw [← hEq]
  exact hLaurent.symm

end GarrenBoozer.Generic
