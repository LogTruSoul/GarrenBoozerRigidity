import GarrenBoozer.Pressure.FieldResponse
import GarrenBoozer.Pressure.SharpCubic
import GarrenBoozer.Pressure.LinearSymbol

/-! Solvability and the sharp poloidal norm for the staged cubic equation. -/

namespace GarrenBoozer.Pressure

open scoped Matrix

private def axisMinor [CommRing K] (u v : Fin 3 → K) (j : Fin 3) : K :=
  v 0 * u j - u 0 * v j

private theorem determinant_via_axis_pivot [CommRing K] (u v F : Fin 3 → K) :
    v 0 * detThree ![u, v, F] =
      axisMinor u v 2 * (v 0 * F 1 - v 1 * F 0) -
        axisMinor u v 1 * (v 0 * F 2 - v 2 * F 0) := by
  simp [axisMinor, detThree]
  ring

theorem axis_minors_nonzero_of_det [Field K] (u v F : Fin 3 → K) (hv : v 0 ≠ 0)
    (hdet : detThree ![u, v, F] ≠ 0) : axisMinor u v 1 ≠ 0 ∨ axisMinor u v 2 ≠ 0 := by
  by_contra! h
  have hd := determinant_via_axis_pivot u v F
  rw [h.1, h.2, zero_mul, zero_mul, sub_self] at hd
  exact (mul_ne_zero hv hdet) hd

theorem axis_compatible_iff_determinant_zero [Field K] (u v F : Fin 3 → K)
    (hv : v 0 ≠ 0) (hminor : axisMinor u v 1 ≠ 0 ∨ axisMinor u v 2 ≠ 0) :
    (∃ k τ : K, ∀ j, u j*k + v j*τ + F j = 0) ↔ detThree ![u, v, F] = 0 := by
  let A := axisMinor u v
  let B := fun j => v 0 * F j - v j * F 0
  have hdet : v 0 * detThree ![u, v, F] = A 2 * B 1 - A 1 * B 2 :=
    determinant_via_axis_pivot u v F
  constructor
  · rintro ⟨k, τ, h⟩
    have hrow (j : Fin 3) : A j*k + B j = 0 := by
      dsimp [A, B, axisMinor]
      linear_combination v 0 * h j - v j * h 0
    apply (mul_eq_zero.mp _).resolve_left hv
    linear_combination hdet + A 2 * hrow 1 - A 1 * hrow 2
  · intro hd
    have he : A 2 * B 1 - A 1 * B 2 = 0 := by rw [hd, mul_zero] at hdet; exact hdet.symm
    suffices ∃ k, A 1*k + B 1 = 0 ∧ A 2*k + B 2 = 0 by
      obtain ⟨k, h₁, h₂⟩ := this
      let τ := -(u 0*k + F 0)/v 0
      have h₀ : u 0*k + v 0*τ + F 0 = 0 := by
        dsimp [τ]
        field_simp
        ring
      refine ⟨k, τ, fun j => ?_⟩
      have hrow (i : Fin 3) (hi : A i*k + B i = 0) : u i*k + v i*τ + F i = 0 := by
        apply (mul_eq_zero.mp _).resolve_left hv
        dsimp [A, B, axisMinor] at hi
        linear_combination hi + v i * h₀
      fin_cases j
      · exact h₀
      · exact hrow 1 h₁
      · exact hrow 2 h₂
    rcases hminor with h₁ | h₂
    · change A 1 ≠ 0 at h₁
      refine ⟨-(B 1)/A 1, ?_, ?_⟩
      · field_simp
        ring
      · apply (mul_eq_zero.mp _).resolve_left h₁
        calc
          A 1 * (A 2 * (-(B 1) / A 1) + B 2) = -(A 2 * B 1 - A 1 * B 2) := by
            field_simp <;> ring
          _ = 0 := by rw [he, neg_zero]
    · change A 2 ≠ 0 at h₂
      refine ⟨-(B 2)/A 2, ?_, ?_⟩
      · apply (mul_eq_zero.mp _).resolve_left h₂
        calc
          A 2 * (A 1 * (-(B 2) / A 2) + B 1) = A 2 * B 1 - A 1 * B 2 := by
            field_simp <;> ring
          _ = 0 := he
      · field_simp
        ring

/-- Cofactor projection of the field-strength response. -/
noncomputable def pressureResponseCovector (u v : Fin 3 → ℂ) (d x : ℂ) : Coefficients :=
  fun j => axisMinor u v 2 * pressureCubicResponseMatrix d x 0 j -
    axisMinor u v 1 * pressureCubicResponseMatrix d x 1 j

theorem pressureResponseCovector_ne_zero (u v : Fin 3 → ℂ) (d x : ℂ)
    (hd : d ≠ 0) (hx : 36*x-4 ≠ 0) (hminor : axisMinor u v 1 ≠ 0 ∨ axisMinor u v 2 ≠ 0) :
    pressureResponseCovector u v d x ≠ 0 := by
  intro h
  have ht (j : Fin 4) := congrFun h j
  have h₀ := ht 0
  have h₁ := ht 1
  simp [pressureResponseCovector, pressureCubicResponseMatrix] at h₀ h₁
  have hminorEq : axisMinor u v 2 = axisMinor u v 1 := by
    apply mul_left_cancel₀ hd
    linear_combination -h₁
  rw [← hminorEq] at h₀
  have h₂ : (36*x-4) * axisMinor u v 2 = 0 := by linear_combination h₀
  have hz := (mul_eq_zero.mp h₂).resolve_left hx
  exact hminor.elim (fun h => h (hminorEq ▸ hz)) (fun h => h hz)

theorem determinant_with_cubic_response (u v F : Fin 3 → ℂ) (d x : ℂ)
    (hd : d^2 = -4*x) (z : Coefficients) :
    detThree ![u,v,F + stagedCubicStrengthResponse d z] =
      detThree ![u,v,F] + pairing (pressureResponseCovector u v d x) z := by
  rw [stagedCubicStrengthResponse_formula d x hd]
  simp [pressureResponseCovector, pressureCubicResponseMatrix, pairing, Fin.sum_univ_four,
    detThree, axisMinor, Matrix.vecHead, Matrix.vecTail]
  ring

theorem staged_cubic_compatible_iff (u v F : Fin 3 → ℂ) (d x : ℂ) (hd : d^2 = -4*x)
    (hv : v 0 ≠ 0) (hdet : detThree ![u,v,F] ≠ 0) (z : Coefficients) :
    (∃ k τ : ℂ, ∀ j, u j*k + v j*τ + F j + stagedCubicStrengthResponse d z j = 0) ↔
      pairing (pressureResponseCovector u v d x) z = -detThree ![u,v,F] := by
  have hminor := axis_minors_nonzero_of_det u v F hv hdet
  simpa only [Pi.add_apply, add_assoc] using
    (axis_compatible_iff_determinant_zero u v (F + stagedCubicStrengthResponse d z) hv hminor).trans
      (by rw [determinant_with_cubic_response u v F d x hd z, add_comm]; exact add_eq_zero_iff_eq_neg)

theorem staged_cubic_strength_minimum (u v F : Fin 3 → ℂ) (d x : ℂ) (hd : d^2 = -4*x)
    (hd₀ : d ≠ 0) (hx : 36*x-4 ≠ 0) (hv : v 0 ≠ 0) (hdet : detThree ![u,v,F] ≠ 0) :
    let q := pressureResponseCovector u v d x
    ∃ z : Coefficients,
      (∃ k τ : ℂ, ∀ j, u j*k + v j*τ + F j + stagedCubicStrengthResponse d z j = 0) ∧
      strengthSq z = Complex.normSq (detThree ![u,v,F]) / (16*‖cubicCovector q‖^2) ∧
      ∀ w : Coefficients, (∃ k τ : ℂ, ∀ j,
        u j*k + v j*τ + F j + stagedCubicStrengthResponse d w j = 0) → strengthSq z ≤ strengthSq w := by
  intro q
  have hminor := axis_minors_nonzero_of_det u v F hv hdet
  have hq : q ≠ 0 := pressureResponseCovector_ne_zero u v d x hd₀ hx hminor
  have h := sharp_cubic_constraint q hq (-detThree ![u,v,F])
  dsimp only at h
  obtain ⟨hp, hn, hm⟩ := h
  rw [Complex.normSq_neg] at hn
  refine ⟨_, (staged_cubic_compatible_iff u v F d x hd hv hdet _).2 hp, hn, ?_⟩
  intro w hw
  exact hm w ((staged_cubic_compatible_iff u v F d x hd hv hdet w).1 hw)

end GarrenBoozer.Pressure
