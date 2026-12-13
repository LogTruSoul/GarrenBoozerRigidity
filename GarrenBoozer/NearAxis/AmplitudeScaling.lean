import GarrenBoozer.NearAxis.AmplitudeJet

/-! Rescaling the single-harmonic amplitude preserves the jet operations. -/

namespace GarrenBoozer.NearAxis

open Polynomial

variable {R : Type*} [CommRing R]

/-- Replace the formal amplitude variable `e` by `a*e`. -/
noncomputable def scaleAmplitude (a : R) (p : R[X]) : R[X] := p.comp (C a*X)

theorem scaleAmplitude_add (a : R) (p q : R[X]) :
    scaleAmplitude a (p+q) = scaleAmplitude a p + scaleAmplitude a q := by
  unfold scaleAmplitude
  rw [add_comp]

theorem scaleAmplitude_mul (a : R) (p q : R[X]) :
    scaleAmplitude a (p*q) = scaleAmplitude a p * scaleAmplitude a q := by
  unfold scaleAmplitude
  rw [mul_comp]

theorem scaleAmplitude_constant (a b : R) : scaleAmplitude a (C b) = C b := C_comp

theorem coeff_scaleAmplitude (a : R) (p : R[X]) (n : ℕ) :
    (scaleAmplitude a p).coeff n = a^n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [scaleAmplitude_add, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial j b =>
    unfold scaleAmplitude
    rw [monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = j
    · subst n
      simp [mul_comm]
    · simp [h]

theorem scaleAmplitude_modeDerivative (a d : R) (p : R[X]) :
    scaleAmplitude a (modeDerivative d p) = modeDerivative d (scaleAmplitude a p) := by
  ext n
  simp only [coeff_scaleAmplitude, coeff_modeDerivative]
  ring

theorem scaleAmplitude_inverseAmplitudeTwo {K : Type*} [Field K] (a : K) (p : K[X]) :
    scaleAmplitude a (inverseAmplitudeTwo p) = inverseAmplitudeTwo (scaleAmplitude a p) := by
  ext n
  simp only [coeff_scaleAmplitude, inverseAmplitudeTwo, coeff_add, coeff_monomial]
  rcases n with _ | _ | _ | n <;> simp <;> ring

/-- Every equivariant jet evaluator has a homogeneous quadratic output coefficient. -/
theorem equivariant_quadratic_coefficient {α : Type*} (F : (α → R[X]) → R[X])
    (h : ∀ a p, F (fun i => scaleAmplitude a (p i)) = scaleAmplitude a (F p))
    (a : R) (p : α → R[X]) :
    (F (fun i => scaleAmplitude a (p i))).coeff 2 = a^2*(F p).coeff 2 := by
  rw [h, coeff_scaleAmplitude]

end GarrenBoozer.NearAxis
