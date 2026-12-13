import GarrenBoozer.NearAxis.TriangularEvaluator

/-! Homogeneous binormal integration uses inverses only up to the output degree. -/

namespace GarrenBoozer.NearAxis

open Finsupp MvPolynomial

/-- In degree `n`, the kernel of the binormal derivative is the pure
normal monomial if the integers from `1` to `n` are units. -/
theorem homogeneous_kernel_pderivV_of_bounded_units {R : Type*} [CommRing R]
    {p : DiskPolynomial R} {n : ℕ} (hu : ∀ k : ℕ, k < n → IsUnit ((k : R) + 1))
    (h : p.IsHomogeneous n) (hk : pderiv 1 p = 0) :
    p = monomial (single 0 n) (p.coeff (single 0 n)) := by
  ext d
  by_cases hd : d = single 0 n
  · subst d
    simp [coeff_monomial]
  · have hnz : p.coeff d = 0 := by
      by_contra hc
      have hdeg : d.degree = n := by rw [degree_eq_weight_one]; exact h hc
      have hsum : d 0 + d 1 = n := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hdeg
      have hv : d 1 = 0 := by
        by_contra hd₁
        have hle : single (1 : Fin 2) (1 : ℕ) ≤ d := by
          intro i
          by_cases hi : i = 1
          · simp [hi]
            omega
          · simp [Ne.symm hi]
        let a := d - single 1 1
        have ha : a + single 1 1 = d := tsub_add_cancel_of_le hle
        have ha₁ : a 1 + 1 = d 1 := by
          simpa [Finsupp.add_apply] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) ha
        have hm := congrArg (fun q : DiskPolynomial R => q.coeff a) hk
        simp only [coeff_pderiv, ha] at hm
        exact hc ((hu (a 1) (by omega)).mul_right_cancel (hm.trans (zero_mul _).symm))
      apply hd
      ext i
      fin_cases i
      · simpa using show d 0 = n by omega
      · simpa using hv
    simp [coeff_monomial, hnz, Ne.symm hd]

/-- A homogeneous antiderivative is the explicitly integrated polynomial
plus the sole pure normal monomial, with only the required units as hypotheses. -/
theorem primitiveVWith_of_homogeneous_of_bounded_units {R : Type*} [CommRing R]
    {Y p : DiskPolynomial R} {n : ℕ} (invSucc : ℕ → R)
    (hN : ∀ k : ℕ, k < n+1 → IsUnit ((k : R)+1))
    (hInv : ∀ d ∈ p.support, ((d 1 : R)+1)*invSucc (d 1) = 1)
    (hY : Y.IsHomogeneous (n+1)) (hp : p.IsHomogeneous n) (h : pderiv 1 Y = p) :
    Y = primitiveVWith invSucc p+monomial (single 0 (n+1)) (Y.coeff (single 0 (n+1))) := by
  have he := homogeneous_kernel_pderivV_of_bounded_units hN
    (hY.sub (primitiveVWith_homogeneous invSucc hp)) (p := Y-primitiveVWith invSucc p)
    (by rw [map_sub, h, pderiv_primitiveVWith invSucc p hInv, sub_self])
  rw [coeff_sub, primitiveVWith_coeff_pure_u, sub_zero, sub_eq_iff_eq_add] at he
  simpa [add_comm] using he

end GarrenBoozer.NearAxis
