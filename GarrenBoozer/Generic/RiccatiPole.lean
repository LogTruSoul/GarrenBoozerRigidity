import GarrenBoozer.Generic.LaurentOrders
import GarrenBoozer.NearAxis.RiccatiVariation

/-! Pole bounds for the two Riccati variations in the canonical
frequency polarization used in the ten-parameter determinant. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial NearAxis

noncomputable section

variable {R : Type*} [Field R] [CharZero R]

omit [CharZero R] in
theorem canonicalPolarization_hasPositiveOrder {A B : LaurentPolynomial R}
    (hA : LaurentOrderAtLeast (-1) A) (hB : LaurentOrderAtLeast (-1) B) :
    LaurentOrderAtLeast 1 (T 2 * B) ∧ LaurentOrderAtLeast 1 (-(T 2 * A)) :=
  ⟨(laurentOrderAtLeast_T 2).mul hB, ((laurentOrderAtLeast_T 2).mul hA).neg⟩

theorem riccati_variations_poleBound (a w I₂ : R) (k t σ σ₂ : LaurentPolynomial R)
    (hBase : w*(1+a^4) = 2*a^2*I₂)
    (hk : LaurentOrderAtLeast 1 k) (ht : LaurentOrderAtLeast 1 t)
    (hLinear : (riccatiModeResidual (T 1) (C a) (C w) (C I₂) k 0 t 0 σ σ₂).coeff 1 = 0)
    (hQuadratic : (riccatiModeResidual (T 1) (C a) (C w) (C I₂) k 0 t 0 σ σ₂).coeff 2 = 0) :
    LaurentOrderAtLeast 0 σ ∧ LaurentOrderAtLeast (-1) σ₂ := by
  let d : LaurentPolynomial R := T 1
  let di : LaurentPolynomial R := T (-1)
  have hdi : di*d = 1 := by
    change T (-1) * T 1 = (1 : LaurentPolynomial R)
    rw [← T_add]
    exact T_zero
  have hBase' : C w*(1+(C a)^4) = 2*(C a)^2*C I₂ := by
    simpa only [map_mul, map_add, map_one, map_pow, map_ofNat] using congrArg (C (R := R)) hBase
  have hℓ := hLinear
  change (riccatiModeResidual d (C a) (C w) (C I₂) k 0 t 0 σ σ₂).coeff 1 = 0 at hℓ
  rw [riccatiMode_linear d (C a) (C w) (C I₂) k 0 t 0 σ σ₂ hBase'] at hℓ
  let u := C (2*w*(1-a^4))*k+C (2*a^2)*t
  have hLine : d*σ = -u := by
    dsimp [u]
    simp only [map_mul, map_sub, map_ofNat, map_one, map_pow]
    linear_combination hℓ
  have hU : LaurentOrderAtLeast 1 u :=
    ((laurentOrderAtLeast_C _).mul hk).add ((laurentOrderAtLeast_C _).mul ht)
  have hSigma : LaurentOrderAtLeast 0 σ := by
    have he : σ = di*(-u) := by rw [← hLine, ← mul_assoc, hdi, one_mul]
    rw [he]
    exact (laurentOrderAtLeast_T (-1)).mul hU.neg
  refine ⟨hSigma, ?_⟩
  let v := C w*(σ^2+C (7*a^4-3)*k^2)-C (4*a^2)*k*t
  have hq := hQuadratic
  change (riccatiModeResidual d (C a) (C w) (C I₂) k 0 t 0 σ σ₂).coeff 2 = 0 at hq
  rw [riccatiMode_quadratic d (C a) (C w) (C I₂) k 0 t 0 σ σ₂ hBase'] at hq
  have hQuad : (2*d)*σ₂ = -v := by
    dsimp [v]
    simp only [map_mul, map_sub, map_ofNat, map_pow]
    linear_combination hq
  let β : LaurentPolynomial R := C ((2 : R)⁻¹)
  have hβ : (β*di)*(2*d) = 1 := by
    have hβ₂ : β*2 = 1 := by
      change C ((2 : R)⁻¹)*2 = 1
      rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : R) ≠ 0), map_one]
    calc
      (β*di)*(2*d) = (β*2)*(di*d) := by ring
      _ = 1 := by rw [hβ₂, hdi, one_mul]
  have hk₀ := hk.mono (by decide : (0 : ℤ) ≤ 1)
  have ht₀ := ht.mono (by decide : (0 : ℤ) ≤ 1)
  have hσs : LaurentOrderAtLeast 0 (σ^2) := by simpa [pow_two] using hSigma.mul hSigma
  have hks : LaurentOrderAtLeast 0 (k^2) := by simpa [pow_two] using hk₀.mul hk₀
  have hv : LaurentOrderAtLeast 0 v :=
    ((laurentOrderAtLeast_C _).mul (hσs.add ((laurentOrderAtLeast_C _).mul hks))).sub
      (((laurentOrderAtLeast_C _).mul hk₀).mul ht₀)
  have he : σ₂ = (β*di)*(-v) := by rw [← hQuad, ← mul_assoc, hβ, one_mul]
  rw [he]
  exact ((laurentOrderAtLeast_C _).mul (laurentOrderAtLeast_T (-1))).mul hv.neg

end

end GarrenBoozer.Generic
