import GarrenBoozer.Generic.NormCriterion
import GarrenBoozer.Pressure.LinearSymbol

/-! The uniform quotient-norm criterion at the three-row frequency
interface, including the case where both entries of the first row vanish. -/

namespace GarrenBoozer.Generic

open Polynomial Pressure
open scoped Matrix

section Field

variable {K : Type*} [Field K]

/-- A nonzero first-order kernel makes both signed cubic minors vanish. -/
theorem signed_minors_at_linear_kernel (U V : Fin 3 → K) (k t : K)
    (hn : k ≠ 0 ∨ t ≠ 0) (h : ∀ j, U j*k + V j*t = 0) :
    ∀ j, V 0*U j - U 0*V j = 0 := by
  intro j
  rcases hn with hk | ht
  · apply (mul_eq_zero.mp _).resolve_left hk
    linear_combination V 0*h j - V j*h 0
  · apply (mul_eq_zero.mp _).resolve_left ht
    linear_combination U j*h 0 - U 0*h j

/-- Solvability of the second-order correction forces the column
determinant to vanish. -/
theorem doubled_determinant_eq_zero (U V F : Fin 3 → K) (k t : K)
    (h : ∀ j, U j*k + V j*t + F j = 0) : detThree ![U,V,F] = 0 := by
  have hF (j : Fin 3) : F j = -(U j*k + V j*t) := by linear_combination h j
  simp [detThree, hF]
  ring

/-- The canonical polarization determines the obstruction for every
complex amplitude in the first-order kernel. -/
theorem twoOrder_obstruction_of_canonical_det (U V U₂ V₂ : Fin 3 → K)
    (forcing : K → K → Fin 3 → K) (d : K)
    (hhom : ∀ a k t j, forcing (a*k) (a*t) j = a^2*forcing k t j)
    (hn : detThree ![U₂,V₂,forcing (d^2*V 0) (d^2*(-U 0))] ≠ 0)
    (k t k₂ t₂ : K) (h₁ : ∀ j, U j*k + V j*t = 0)
    (h₂ : ∀ j, U₂ j*k₂ + V₂ j*t₂ + forcing k t j = 0) : k = 0 ∧ t = 0 := by
  by_contra! hne
  have hkt : k ≠ 0 ∨ t ≠ 0 := by
    by_cases hk : k = 0
    · exact Or.inr (hne hk)
    · exact Or.inl hk
  have huv : U 0 ≠ 0 ∨ V 0 ≠ 0 := by
    by_contra! hz
    have hzero (j : Fin 3) : forcing 0 0 j = 0 := by
      simpa using hhom 0 (0 : K) (0 : K) j
    apply hn
    simp [hz.1, hz.2, detThree, hzero]
  obtain ⟨amp, hamp, hk, ht⟩ := exists_nonzero_polarization_amplitude huv hkt (h₁ 0)
  let a := d^2/amp
  have hk' : a*k = d^2*V 0 := by rw [hk, ← mul_assoc, div_mul_cancel₀ _ hamp]
  have ht' : a*t = d^2*(-U 0) := by rw [ht, ← mul_assoc, div_mul_cancel₀ _ hamp]
  apply hn
  apply doubled_determinant_eq_zero U₂ V₂ _ (a^2*k₂) (a^2*t₂)
  intro j
  rw [← hk', ← ht', hhom]
  linear_combination a^2*h₂ j

end Field

/-- A chart whose quotient norm is nonzero excludes a second-order
extension at all nonzero frequencies governed by that chart. The maps
of its two residue classes are the second minor and canonical determinant. -/
theorem twoOrder_obstruction_in_frequencyChart {K S : Type*} [Field K] [Field S]
    (p : K[X]) [Module.Finite K (AdjoinRoot p)] (f q : AdjoinRoot p)
    (hnorm : (mulEnd (K := K) (f+q)).det ≠ 0) (ι : K →+* S)
    (d : S) (hp : p.eval₂ ι d = 0) (hf : AdjoinRoot.lift ι d hp f = 0)
    (U V U₂ V₂ : Fin 3 → S) (forcing : S → S → Fin 3 → S)
    (hQ : AdjoinRoot.lift ι d hp q = detThree ![U₂,V₂,forcing (d^2*V 0) (d^2*(-U 0))])
    (hhom : ∀ a k t j, forcing (a*k) (a*t) j = a^2*forcing k t j)
    (k t k₂ t₂ : S) (h₁ : ∀ j, U j*k + V j*t = 0)
    (h₂ : ∀ j, U₂ j*k₂ + V₂ j*t₂ + forcing k t j = 0) : k = 0 ∧ t = 0 := by
  have h := quotient_norm_excludes_common_zero p f q hnorm ι d hp hf
  rw [hQ] at h
  exact twoOrder_obstruction_of_canonical_det U V U₂ V₂ forcing d hhom h k t k₂ t₂ h₁ h₂

end GarrenBoozer.Generic
