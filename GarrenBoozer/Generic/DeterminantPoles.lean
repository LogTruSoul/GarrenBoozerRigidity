import GarrenBoozer.Generic.LaurentOrders
import GarrenBoozer.Pressure.ObstructionCertificate

/-! Clearing the pole of the doubled-frequency determinant as an exact
identity in Mathlib's Laurent polynomial ring. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial

noncomputable section

variable {R : Type*} [CommRing R]

theorem toLaurent_trunc_of_regular {p : LaurentPolynomial R} (h : LaurentOrderAtLeast 0 p) :
    (trunc p).toLaurent = p := by
  have hr : (↑p.coeff.support : Set ℤ) ⊆ Set.range (fun n : ℕ => (n : ℤ)) := by
    intro j hj
    exact ⟨j.toNat, Int.toNat_of_nonneg (h j (Finset.mem_coe.mp hj))⟩
  have he : (trunc p).toLaurent.coeff = p.coeff := by
    rw [LaurentPolynomial.coeff_toLaurent]
    change Finsupp.mapDomain (fun n : ℕ => (n : ℤ))
      (Finsupp.comapDomain (fun n : ℕ => (n : ℤ)) p.coeff Int.ofNat_injective.injOn) = p.coeff
    exact Finsupp.mapDomain_comapDomain Int.ofNat Int.ofNat_injective p.coeff hr
  exact LaurentPolynomial.ext (fun j => congrFun (congrArg DFunLike.coe he) j)

theorem clearLaurentPole (n : ℕ) (p : LaurentPolynomial R) (h : LaurentOrderAtLeast (-(n : ℤ)) p) :
    ∃ P : Polynomial R, P.toLaurent = T n*p := by
  have h' : LaurentOrderAtLeast 0 (T n*p) := by
    simpa using (laurentOrderAtLeast_T (n : ℤ)).mul h
  exact ⟨trunc (T n*p), toLaurent_trunc_of_regular h'⟩

theorem doubledDeterminant_atMostThirdPole (P : Fin 3 → Fin 3 → LaurentPolynomial R)
    (h : ∀ i j, LaurentOrderAtLeast (-1) (P i j)) :
    LaurentOrderAtLeast (-3) (Pressure.detThree P) := by
  unfold Pressure.detThree
  exact (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).sub
    ((h 1 0).mul (((h 0 1).mul (h 2 2)).sub ((h 0 2).mul (h 2 1))))).add
      ((h 2 0).mul (((h 0 1).mul (h 1 2)).sub ((h 0 2).mul (h 1 1))))

theorem doubledDeterminant_clearPole (P : Fin 3 → Fin 3 → LaurentPolynomial R)
    (h : ∀ i j, LaurentOrderAtLeast (-1) (P i j)) :
    ∃ Q : Polynomial R, Q.toLaurent = T 3*Pressure.detThree P :=
  clearLaurentPole 3 _ (doubledDeterminant_atMostThirdPole P h)

end

end GarrenBoozer.Generic
