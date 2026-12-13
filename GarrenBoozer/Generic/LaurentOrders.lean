import GarrenBoozer.NearAxis.AmplitudeTruncation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.LinearCombination

/-! Orders for finite Laurent frequency symbols and inverses of the
second-order amplitude series used in the circular recurrence. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial NearAxis

section Support

variable {R : Type*} [CommSemiring R]

/-- Support interval in the integer frequency exponent. -/
def LaurentRange (lo hi : ℤ) (p : LaurentPolynomial R) : Prop :=
  ∀ j ∈ p.coeff.support, lo ≤ j ∧ j ≤ hi

theorem LaurentRange.coeff_zero {lo hi : ℤ} {p : LaurentPolynomial R}
    (h : LaurentRange lo hi p) (j : ℤ) (hj : j < lo ∨ hi < j) : p.coeff j = 0 := by
  by_contra hp
  obtain ⟨hl, hh⟩ := h j (Finsupp.mem_support_iff.mpr hp)
  omega

theorem LaurentRange.mono {lo hi lo' hi' : ℤ} {p : LaurentPolynomial R}
    (h : LaurentRange lo hi p) (hl : lo' ≤ lo) (hh : hi ≤ hi') : LaurentRange lo' hi' p := by
  intro j hj
  exact ⟨hl.trans (h j hj).1, (h j hj).2.trans hh⟩

theorem laurentRange_monomial (a : R) (j : ℤ) : LaurentRange j j (C a * T j) := by
  intro i hi
  have h : i = j := Finset.mem_singleton.mp ((support_C_mul_T a j) hi)
  exact ⟨h.ge, h.le⟩

theorem LaurentRange.add {lo hi : ℤ} {p q : LaurentPolynomial R}
    (hp : LaurentRange lo hi p) (hq : LaurentRange lo hi q) : LaurentRange lo hi (p+q) := by
  intro j hj
  by_contra h
  have hj' : j < lo ∨ hi < j := by omega
  exact Finsupp.mem_support_iff.mp hj (by simp [hp.coeff_zero j hj', hq.coeff_zero j hj'])

theorem LaurentRange.mul {l₁ h₁ l₂ h₂ : ℤ} {p q : LaurentPolynomial R}
    (hp : LaurentRange l₁ h₁ p) (hq : LaurentRange l₂ h₂ q) : LaurentRange (l₁+l₂) (h₁+h₂) (p*q) := by
  intro k hk
  by_contra h
  apply Finsupp.mem_support_iff.mp hk
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨hil, hih⟩ := hp i hi
  obtain ⟨hjl, hjh⟩ := hq j hj
  exact if_neg (by omega)

theorem LaurentRange.top_mul {l₁ h₁ l₂ h₂ : ℤ} {p q : LaurentPolynomial R}
    (hp : LaurentRange l₁ h₁ p) (hq : LaurentRange l₂ h₂ q) :
    (p*q).coeff (h₁+h₂) = p.coeff h₁*q.coeff h₂ := by
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single h₁]
  · dsimp only []
    rw [Finset.sum_eq_single h₂, if_pos rfl]
    · intro j hj hne
      have hh := (hq j hj).2
      exact if_neg (by omega)
    · intro hno
      rw [Finsupp.notMem_support_iff.mp hno, mul_zero, if_pos rfl]
  · intro i hi hine
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := (hp i hi).2
    have hj' := (hq j hj).2
    exact if_neg (by omega)
  · intro hno
    simp [Finsupp.notMem_support_iff.mp hno]

/-- A lower bound on the frequency exponents, independent of the number
of nonnegative powers present. -/
def LaurentOrderAtLeast (lo : ℤ) (p : LaurentPolynomial R) : Prop :=
  ∀ j ∈ p.coeff.support, lo ≤ j

theorem LaurentRange.orderAtLeast {lo hi : ℤ} {p : LaurentPolynomial R}
    (h : LaurentRange lo hi p) : LaurentOrderAtLeast lo p := fun j hj => (h j hj).1

theorem LaurentOrderAtLeast.exists_range {lo : ℤ} {p : LaurentPolynomial R}
    (h : LaurentOrderAtLeast lo p) : ∃ hi, LaurentRange lo hi p := by
  by_cases hp : p.coeff.support.Nonempty
  · exact ⟨p.coeff.support.max' hp, fun j hj => ⟨h j hj, Finset.le_max' _ _ hj⟩⟩
  · exact ⟨lo, fun j hj => (hp ⟨j, hj⟩).elim⟩

theorem LaurentOrderAtLeast.mono {lo lo' : ℤ} {p : LaurentPolynomial R}
    (h : LaurentOrderAtLeast lo p) (hle : lo' ≤ lo) : LaurentOrderAtLeast lo' p :=
  fun j hj => hle.trans (h j hj)

theorem LaurentOrderAtLeast.zero (lo : ℤ) : LaurentOrderAtLeast lo (0 : LaurentPolynomial R) := by
  intro j hj
  simp at hj

theorem LaurentOrderAtLeast.add {lo : ℤ} {p q : LaurentPolynomial R}
    (hp : LaurentOrderAtLeast lo p) (hq : LaurentOrderAtLeast lo q) : LaurentOrderAtLeast lo (p+q) := by
  obtain ⟨ph, hp'⟩ := hp.exists_range
  obtain ⟨qh, hq'⟩ := hq.exists_range
  exact ((hp'.mono le_rfl (le_max_left ph qh)).add (hq'.mono le_rfl (le_max_right ph qh))).orderAtLeast

theorem LaurentOrderAtLeast.mul {l₁ l₂ : ℤ} {p q : LaurentPolynomial R}
    (hp : LaurentOrderAtLeast l₁ p) (hq : LaurentOrderAtLeast l₂ q) : LaurentOrderAtLeast (l₁+l₂) (p*q) := by
  obtain ⟨_, hp'⟩ := hp.exists_range
  obtain ⟨_, hq'⟩ := hq.exists_range
  exact (hp'.mul hq').orderAtLeast

theorem laurentOrderAtLeast_T (j : ℤ) : LaurentOrderAtLeast j (T j : LaurentPolynomial R) := by
  simpa only [map_one, one_mul] using (laurentRange_monomial (1 : R) j).orderAtLeast

theorem laurentOrderAtLeast_C (a : R) : LaurentOrderAtLeast 0 (C a) := by
  simpa only [T_zero, mul_one] using (laurentRange_monomial a 0).orderAtLeast

end Support

section Amplitude

variable {R : Type*} [CommRing R]

theorem LaurentOrderAtLeast.neg {lo : ℤ} {p : LaurentPolynomial R} (hp : LaurentOrderAtLeast lo p) :
    LaurentOrderAtLeast lo (-p) := by
  intro j hj
  exact hp j (by simpa using hj)

theorem LaurentOrderAtLeast.sub {lo : ℤ} {p q : LaurentPolynomial R}
    (hp : LaurentOrderAtLeast lo p) (hq : LaurentOrderAtLeast lo q) : LaurentOrderAtLeast lo (p-q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- The pole bounds propagated by the quadratic recurrence. Constant
and linear amplitudes are regular in frequency, while a quadratic
coefficient may have a simple pole at frequency zero. -/
def QuadraticPoleBound (p : AmplitudeTwo (LaurentPolynomial R)) : Prop :=
  LaurentOrderAtLeast 0 p.constant ∧ LaurentOrderAtLeast 0 p.linear ∧ LaurentOrderAtLeast (-1) p.quadratic

theorem QuadraticPoleBound.mul {p q : AmplitudeTwo (LaurentPolynomial R)}
    (hp : QuadraticPoleBound p) (hq : QuadraticPoleBound q) : QuadraticPoleBound (p*q) := by
  refine ⟨by simpa using hp.1.mul hq.1, ?_, ?_⟩
  · exact (hp.1.mul hq.2.1).add (hp.2.1.mul hq.1)
  · exact ((hp.1.mul hq.2.2).add ((hp.2.1.mul hq.2.1).mono (by decide))).add (hp.2.2.mul hq.1)

theorem QuadraticPoleBound.add {p q : AmplitudeTwo (LaurentPolynomial R)}
    (hp : QuadraticPoleBound p) (hq : QuadraticPoleBound q) : QuadraticPoleBound (p+q) :=
  ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, hp.2.2.add hq.2.2⟩

theorem QuadraticPoleBound.angle {p : AmplitudeTwo (LaurentPolynomial R)}
    (hp : QuadraticPoleBound p) : QuadraticPoleBound (AmplitudeTwo.angle (T 1) p) := by
  refine ⟨LaurentOrderAtLeast.zero 0, ?_, ?_⟩
  · exact ((laurentOrderAtLeast_T (R := R) 1).mul hp.2.1).mono (by decide)
  · have h₂ : LaurentOrderAtLeast 0 (2 : LaurentPolynomial R) := by
      simpa only [map_ofNat] using laurentOrderAtLeast_C (2 : R)
    exact ((h₂.mul (laurentOrderAtLeast_T (R := R) 1)).mul hp.2.2).mono (by decide)

/-- Second-order inverse in the truncated amplitude ring, expressed using
the inverse of the constant coefficient. -/
def amplitudeInverse (p : AmplitudeTwo R) (aInv : R) : AmplitudeTwo R :=
  ⟨aInv, -p.linear*aInv^2, p.linear^2*aInv^3-p.quadratic*aInv^2⟩

theorem amplitudeInverse_correct (p : AmplitudeTwo R) (aInv : R)
    (h : p.constant*aInv = 1) : p * amplitudeInverse p aInv = 1 := by
  ext
  · exact h
  · change p.constant*(-p.linear*aInv^2)+p.linear*aInv = 0
    linear_combination -p.linear*aInv*h
  · change p.constant*(p.linear^2*aInv^3-p.quadratic*aInv^2)+
      p.linear*(-p.linear*aInv^2)+p.quadratic*aInv = 0
    linear_combination (p.linear^2*aInv^2-p.quadratic*aInv)*h

theorem QuadraticPoleBound.inverse {p : AmplitudeTwo (LaurentPolynomial R)}
    (hp : QuadraticPoleBound p) {aInv : LaurentPolynomial R} (ha : LaurentOrderAtLeast 0 aInv) :
    QuadraticPoleBound (amplitudeInverse p aInv) := by
  have hSquare : LaurentOrderAtLeast 0 (aInv^2) := by simpa [pow_two] using ha.mul ha
  have hCube : LaurentOrderAtLeast 0 (aInv^3) := by simpa [pow_succ] using hSquare.mul ha
  have hLinearSquare : LaurentOrderAtLeast 0 (p.linear^2) := by
    simpa [pow_two] using hp.2.1.mul hp.2.1
  exact ⟨ha, hp.2.1.neg.mul hSquare, ((hLinearSquare.mul hCube).mono (by decide)).sub (hp.2.2.mul hSquare)⟩

end Amplitude

end GarrenBoozer.Generic
