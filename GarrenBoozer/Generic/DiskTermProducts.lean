import GarrenBoozer.Generic.DiskCoefficientEvaluation

/-! Exact transverse coefficient shifts for monomial products. -/

namespace GarrenBoozer.Generic.DiskCoefficientEvaluation

variable {R : Type*} [CommRing R]

/-- A monomial shifts the two transverse indices of the other factor. -/
theorem coeff_term_mul (c : R) (r s : ℕ) (p : Coefficients R) (i j : ℕ) :
    (term c r s*p).coeff i j = if r ≤ i ∧ s ≤ j then c*p.coeff (i-r) (j-s) else 0 := by
  change (∑ d ∈ Finset.range (i+1) ×ˢ Finset.range (j+1),
    (term c r s).coeff d.1 d.2*p.coeff (i-d.1) (j-d.2)) = _
  by_cases h : r ≤ i ∧ s ≤ j
  · rw [if_pos h, Finset.sum_eq_single (r,s)]
    · simp [term]
    · intro d _ hne
      have hd : ¬(d.1=r ∧ d.2=s) := fun ⟨hr,hs⟩ => hne (Prod.ext hr hs)
      simp [term, hd]
    · intro hn
      exact (hn (by simpa only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] using h)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro d hd
    have hle : d.1 ≤ i ∧ d.2 ≤ j := by
      simpa only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] using hd
    have hzero : ¬(d.1=r ∧ d.2=s) := by
      rintro ⟨hr,hs⟩
      exact h (hr ▸ hs ▸ hle)
    simp [term, hzero]

/-- Multiplication by a field scalar preserves the transverse indices. -/
theorem coeff_mul_scalar (p : Coefficients R) (c : R) (i j : ℕ) :
    (p*scalar c).coeff i j = p.coeff i j*c := by
  change (∑ d ∈ Finset.range (i+1) ×ˢ Finset.range (j+1),
    p.coeff d.1 d.2*(term c 0 0).coeff (i-d.1) (j-d.2)) = _
  rw [Finset.sum_eq_single (i,j)]
  · simp [term]
  · intro d hd hne
    have hle : d.1 ≤ i ∧ d.2 ≤ j := by
      simpa only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] using hd
    have hzero : ¬(i-d.1=0 ∧ j-d.2=0) := by
      intro ⟨hi,hj⟩
      exact hne (Prod.ext (by omega) (by omega))
    simp [term, hzero]
  · simp [Finset.mem_product, Finset.mem_range]

end GarrenBoozer.Generic.DiskCoefficientEvaluation
