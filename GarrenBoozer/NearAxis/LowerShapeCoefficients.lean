import GarrenBoozer.NearAxis.CircularPressure
import GarrenBoozer.NearAxis.TriangularShape

/-! Explicit quadratic shape coefficients from the first triangular step.
These provide the first coefficient identities for the ancillary recurrence. -/

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

def diskQuadratic (p₀ p₁ p₂ : K) : DiskPolynomial K :=
  C p₀ * uPoly ^ 2 + C p₁ * uPoly * vPoly + C p₂ * vPoly ^ 2

/-- Longitudinal degree two from the residuals before updating, with zero
constant radial covariant coefficient. `a,b,c` denote the three ellipse entries. -/
theorem longitudinalTwo_coefficients (a b c a' b' c' w L τ I₂ T₀ : K) (Z : DiskPolynomial K)
    (hL : (2 : K) * L ≠ 0) (hZ : Z.IsHomogeneous 2)
    (hA : linearCovariantU a b c a' b' c' w L τ 0 I₂ T₀ + C L * pderiv 0 Z = 0)
    (hC : linearCovariantV a b c b' c' w L τ 0 I₂ T₀ + C L * pderiv 1 Z = 0) :
    Z = diskQuadratic
      (-(a * (a' - L * τ * b) + b * (b' + L * τ * a + w * c)) / (2 * L))
      (-(a * (-L * τ * c - w * a) + b * (c' - w * b) + c * (b' + L * τ * a + w * c)) / (2 * L))
      (-(c * (c' - w * b)) / (2 * L)) := by
  rw [longitudinalRecurrence _ _ _ _ (by simpa using hL) hZ hA hC]
  simp only [diskQuadratic, linearCovariantU, linearCovariantV, leadingNormal, leadingBinormal,
    div_eq_mul_inv, map_add, map_neg, map_sub, map_mul, map_zero, zero_mul]
  ring

/-- Degree-two metric residual after updating `Z₂` and before inserting `X₂`.
This form factors the exact cancellations of the axial field strength term. -/
def updatedMetricTwo (dXu dXv dYu dYv Z₂₀ Z₂₁ Z₂₂ Z'₂₀ Z'₂₁ Z'₂₂ w L η p₂ b₂₀ b₂₁ b₂₂ : K) :
    DiskPolynomial K :=
  (C dXu * uPoly + C dXv * vPoly) ^ 2 + (C dYu * uPoly + C dYv * vPoly) ^ 2 +
    C (2 * L) * (diskQuadratic Z'₂₀ Z'₂₁ Z'₂₂ + C w * angularDerivative (diskQuadratic Z₂₀ Z₂₁ Z₂₂)) +
    C (2 * L ^ 2) * diskQuadratic (b₂₀ + p₂ - η ^ 2) b₂₁ (b₂₂ + p₂)

theorem updatedMetricTwo_coefficients (dXu dXv dYu dYv Z₂₀ Z₂₁ Z₂₂ Z'₂₀ Z'₂₁ Z'₂₂ w L η p₂ b₂₀ b₂₁ b₂₂ : K) :
    updatedMetricTwo dXu dXv dYu dYv Z₂₀ Z₂₁ Z₂₂ Z'₂₀ Z'₂₁ Z'₂₂ w L η p₂ b₂₀ b₂₁ b₂₂ =
      diskQuadratic
        (dXu ^ 2 + dYu ^ 2 + 2 * L * (Z'₂₀ + w * Z₂₁) + 2 * L ^ 2 * (b₂₀ + p₂ - η ^ 2))
        (2 * dXu * dXv + 2 * dYu * dYv + 2 * L * (Z'₂₁ + 2 * w * (Z₂₂ - Z₂₀)) + 2 * L ^ 2 * b₂₁)
        (dXv ^ 2 + dYv ^ 2 + 2 * L * (Z'₂₂ - w * Z₂₁) + 2 * L ^ 2 * (b₂₂ + p₂)) := by
  unfold updatedMetricTwo diskQuadratic
  rw [angularDerivative_quadratic]
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat]
  ring

/-- The particular binormal shape from the first-order Jacobian row. Its
pure `u²` coefficient is zero, leaving the single free coefficient of Eq. (12). -/
theorem binormalTwo_particular (L a b c η X₂₀ X₂₁ X₂₂ : K) (ha : a ≠ 0) (hTwo : (2 : K) ≠ 0) :
    let X := diskQuadratic X₂₀ X₂₁ X₂₂
    let Y := diskQuadratic 0 (-(η + 2 * c * X₂₀ - b * X₂₁) / a) (-(c * X₂₁ - 2 * b * X₂₂) / (2 * a))
    (C L * (C η * uPoly + C c * pderiv 0 X - C b * pderiv 1 X) + C (L * a) * pderiv 1 Y) = 0 := by
  intro X Y
  have h1 : a * (-(η + 2 * c * X₂₀ - b * X₂₁) / a) = -(η + 2 * c * X₂₀ - b * X₂₁) := by
    field_simp
  have h2 : a * (2 * (-(c * X₂₁ - 2 * b * X₂₂) / (2 * a))) = -(c * X₂₁ - 2 * b * X₂₂) := by
    field_simp [hTwo, ha]
  simp [X, Y, diskQuadratic, pderiv_X]
  have h1' := congrArg (C : K →+* DiskPolynomial K) h1
  have h2' := congrArg (C : K →+* DiskPolynomial K) h2
  simp only [neg_sub, map_mul, map_sub, map_add, map_ofNat] at h1' h2' ⊢
  linear_combination (norm := ring_nf) C L * uPoly * h1' + C L * vPoly * h2'

end

end GarrenBoozer.NearAxis
