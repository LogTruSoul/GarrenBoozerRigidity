import GarrenBoozer.Pressure.LinearSymbol
import GarrenBoozer.NearAxis.DiskDerivativeTaylor
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace GarrenBoozer.Pressure

open Filter
open scoped Topology

/-- A coefficient supported at even multiples of m has a half-period shift.
If its first variation is supported at zero and the single pair ±m,
then that variation is independent of the angle. -/
theorem firstVariation_angleConstant_of_doubled_and_single_modes
    (f : ℝ → ℝ → ℝ) (m : ℤ) (hm : m ≠ 0)
    (hEven : ∀ φ : ℝ, (fun δ => f δ (φ+Real.pi/(m : ℝ))) =ᶠ[𝓝 0] (fun δ => f δ φ))
    (hSingle : ∃ a b c : ℝ, ∀ φ,
      deriv (fun δ => f δ φ) 0 = a+b*Real.cos ((m : ℝ)*φ)+c*Real.sin ((m : ℝ)*φ)) :
    ∀ φ, deriv (fun δ => f δ φ) 0 = deriv (fun δ => f δ 0) 0 := by
  obtain ⟨a,b,c,h⟩ := hSingle
  have h' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hf (φ : ℝ) : deriv (fun δ => f δ φ) 0 = a := by
    have he := (hEven φ).deriv_eq
    have hshift : (m : ℝ)*(φ+Real.pi/(m : ℝ)) = (m : ℝ)*φ+Real.pi := by
      field_simp
    rw [h, h, hshift, Real.cos_add_pi, Real.sin_add_pi] at he
    rw [h]
    linarith
  exact fun φ => (hf φ).trans (hf 0).symm

/-- The cubic QA tangent follows if the permitted cubic modes are 0 and ±2m,
and the first variation of each coefficient has only zero mode and ±m. -/
theorem firstVariation_angleConstant_of_prescribed_cubic_modes
    (f : ℝ → ℝ → ℝ) (m : ℤ) (hm : m ≠ 0)
    (hDouble : ∀ᶠ δ in 𝓝 0, ∃ a b c : ℝ, ∀ φ,
      f δ φ = a+b*Real.cos ((2*(m : ℝ))*φ)+c*Real.sin ((2*(m : ℝ))*φ))
    (hSingle : ∃ a b c : ℝ, ∀ φ,
      deriv (fun δ => f δ φ) 0 = a+b*Real.cos ((m : ℝ)*φ)+c*Real.sin ((m : ℝ)*φ)) :
    ∀ φ, deriv (fun δ => f δ φ) 0 = deriv (fun δ => f δ 0) 0 := by
  refine firstVariation_angleConstant_of_doubled_and_single_modes f m hm ?_ hSingle
  intro φ
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hshift : (2*(m : ℝ))*(φ+Real.pi/(m : ℝ)) = (2*(m : ℝ))*φ+2*Real.pi := by
    field_simp
  filter_upwards [hDouble] with δ h
  obtain ⟨a,b,c,h⟩ := h
  rw [h, h, hshift, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The exact first-variation premise of the physical cubic bound, derived
from the modal restrictions on the measured disk Taylor coefficients. -/
theorem cubicTaylorTangentQA_of_prescribed_modes
    (strength : ℝ → Geometry.Vec3 ℝ → ℝ) (m : ℤ) (hm : m ≠ 0) :
    let coef (e : Fin 2 →₀ ℕ) (δ φ : ℝ) :=
      (NearAxis.diskTaylor (strength δ ∘ NearAxis.transverseSlice φ) 3).coeff e
    (∀ e, ∀ᶠ δ in 𝓝 0, ∃ a b c : ℝ, ∀ φ,
      coef e δ φ = a+b*Real.cos ((2*(m : ℝ))*φ)+c*Real.sin ((2*(m : ℝ))*φ)) →
    (∀ e, ∃ a b c : ℝ, ∀ φ, deriv (fun δ => coef e δ φ) 0 =
      a+b*Real.cos ((m : ℝ)*φ)+c*Real.sin ((m : ℝ)*φ)) →
    ∀ e φ, deriv (fun δ => coef e δ φ) 0 = deriv (fun δ => coef e δ 0) 0 := by
  intro coef hDouble hSingle e
  exact firstVariation_angleConstant_of_prescribed_cubic_modes
    (coef e) m hm (hDouble e) (hSingle e)

/-- In the normalized outward-pressure branch every admissible resonance has
a torsion component. This rules out realizing its axis tangent with planar axes. -/
theorem pressure_radial_coefficient_ne_zero_on_resonance (c x : ℝ) (hx : 4 ≤ x)
    (hP : resonanceQuartic c x = 0) : stagedAxisA c x ≠ 0 := by
  intro ha
  unfold stagedAxisA at ha
  have hc : c = -(63*x+79)/84 := by linarith
  rw [hc, resonanceQuartic_formula] at hP
  have hfactor : 189*(7*x+4)^2*(10773*x^2+9252*x-232) = 0 := by
    linear_combination hP
  have h₁ : 0 < (7*x+4)^2 := by
    have h : 0 < 7*x+4 := by linarith
    positivity
  have h₂ : 0 < 10773*x^2+9252*x-232 := by nlinarith [sq_nonneg x]
  exact (mul_ne_zero (mul_ne_zero (by norm_num) h₁.ne') h₂.ne') hfactor

theorem pressure_resonant_tangent_torsion_ne_zero (c x t : ℝ) (hx : 4 ≤ x)
    (k τ : ℂ) (hkt : k ≠ 0 ∨ τ ≠ 0) (h : stagedPressureLinearCompatible c x t k τ) : τ ≠ 0 := by
  have hP := ((staged_pressure_linear_resonance_iff c x t hx).1 ⟨k,τ,hkt,h⟩).2
  obtain ⟨a, ha, _, hτ⟩ := staged_pressure_linear_polarization c x t hx k τ hkt h
  rw [hτ]
  exact mul_ne_zero ha (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (pressure_radial_coefficient_ne_zero_on_resonance c x hx hP)))

end GarrenBoozer.Pressure
