import GarrenBoozer.NearAxis.AmplitudeJet
import Mathlib.Tactic.LinearCombination

namespace GarrenBoozer.NearAxis

open Polynomial

noncomputable section

variable {K : Type*} [CommRing K]

private def amplitudeOneTwo (v₁ v₂ : K) : K[X] :=
  monomial 1 v₁ + monomial 2 v₂

private def curvatureInverse (k₁ k₂ : K) : K[X] :=
  1+amplitudeOneTwo (-k₁) (k₁^2-k₂)

/-- The normalized Riccati residual before taking either parameter variation.
The curvature reciprocal has the checked constant, linear and quadratic coefficients. -/
def riccatiModeResidual (d a w I₂ k₁ k₂ t₁ t₂ σ₁ σ₂ : K) : K[X] :=
  let s := amplitudeOneTwo σ₁ σ₂
  let q := curvatureInverse k₁ k₂
  modeDerivative d s + C w*(1+s^2+C (a^4)*q^4) -
    C (2*a^2)*(q^2*(C I₂-amplitudeOneTwo t₁ t₂))

theorem curvatureInverse_jet (k₁ k₂ : K) :
    let p : K[X] := 1+amplitudeOneTwo k₁ k₂
    (p*curvatureInverse k₁ k₂).coeff 0 = 1 ∧
    (p*curvatureInverse k₁ k₂).coeff 1 = 0 ∧
    (p*curvatureInverse k₁ k₂).coeff 2 = 0 := by
  simp [curvatureInverse, amplitudeOneTwo, mul_coeff_zero, coeff_one_product, coeff_two_product, coeff_one]
  ring

theorem riccatiMode_constant (d a w I₂ k₁ k₂ t₁ t₂ σ₁ σ₂ : K) :
    (riccatiModeResidual d a w I₂ k₁ k₂ t₁ t₂ σ₁ σ₂).coeff 0 =
      w*(1+a^4)-2*a^2*I₂ := by
  simp [riccatiModeResidual, curvatureInverse, amplitudeOneTwo, coeff_modeDerivative,
    pow_succ, mul_coeff_zero]

theorem riccatiMode_linear (d a w I₂ k₁ k₂ t₁ t₂ σ₁ σ₂ : K)
    (hb : w*(1+a^4)=2*a^2*I₂) :
    (riccatiModeResidual d a w I₂ k₁ k₂ t₁ t₂ σ₁ σ₂).coeff 1 =
      d*σ₁+2*w*(1-a^4)*k₁+2*a^2*t₁ := by
  simp [riccatiModeResidual, curvatureInverse, amplitudeOneTwo, coeff_modeDerivative,
    pow_succ, mul_coeff_zero, coeff_one_product, coeff_one]
  linear_combination -2*k₁*hb

theorem riccatiMode_quadratic (d a w I₂ k₁ k₂ t₁ t₂ σ₁ σ₂ : K)
    (hb : w*(1+a^4)=2*a^2*I₂) :
    (riccatiModeResidual d a w I₂ k₁ k₂ t₁ t₂ σ₁ σ₂).coeff 2 =
      (2*d)*σ₂+2*w*(1-a^4)*k₂+2*a^2*t₂ +
        w*(σ₁^2+(7*a^4-3)*k₁^2)-4*a^2*k₁*t₁ := by
  simp [riccatiModeResidual, curvatureInverse, amplitudeOneTwo, coeff_modeDerivative,
    pow_succ, mul_coeff_zero, coeff_one_product, coeff_two_product, coeff_one]
  linear_combination (3*k₁^2-2*k₂)*hb

end
end GarrenBoozer.NearAxis
