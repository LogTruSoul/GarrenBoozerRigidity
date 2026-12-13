import GarrenBoozer.NearAxis.RiccatiVariation
import Mathlib.Tactic.NormNum

/-! Solve the checked Riccati variations in the normalization of the staged response. -/

namespace GarrenBoozer.NearAxis

open Polynomial

theorem riccatiMode_solves_linear {K : Type*} [Field K] (d a w I₂ k₁ k₂ t₁ t₂ s₁ s₂ : K)
    (hbase : w*(1+a^4) = 2*a^2*I₂) (hd : d ≠ 0) :
    (riccatiModeResidual d a w I₂ k₁ k₂ t₁ t₂ s₁ s₂).coeff 1 = 0 ↔
      s₁ = -(2*w*(1-a^4)*k₁+2*a^2*t₁)/d := by
  rw [riccatiMode_linear d a w I₂ k₁ k₂ t₁ t₂ s₁ s₂ hbase, eq_div_iff hd]
  constructor <;> intro h <;> linear_combination h

theorem riccatiMode_solves_quadratic {K : Type*} [Field K] [CharZero K]
    (d a w I₂ k₁ k₂ t₁ t₂ s₁ s₂ : K) (hbase : w*(1+a^4) = 2*a^2*I₂) (hd : d ≠ 0) :
    (riccatiModeResidual d a w I₂ k₁ k₂ t₁ t₂ s₁ s₂).coeff 2 = 0 ↔
      s₂ = -(w*s₁^2+(10*w*a^4-6*a^2*I₂)*k₁^2-4*a^2*k₁*t₁ +
        2*w*(1-a^4)*k₂+2*a^2*t₂)/(2*d) := by
  rw [riccatiMode_quadratic d a w I₂ k₁ k₂ t₁ t₂ s₁ s₂ hbase,
    eq_div_iff (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hd)]
  constructor
  · intro h
    linear_combination h + 3*k₁^2*hbase
  · intro h
    linear_combination h - 3*k₁^2*hbase

end GarrenBoozer.NearAxis
