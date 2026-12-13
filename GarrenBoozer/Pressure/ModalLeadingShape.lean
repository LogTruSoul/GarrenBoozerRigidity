import GarrenBoozer.NearAxis.LeadingEllipse
import GarrenBoozer.Pressure.SecondAmplitudeUniqueness

/-! The leading ellipse of a normalized circular modal jet, obtained
from its actual axis and linear raw residuals. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial

noncomputable section

theorem circularModalLeadingShape_of_rawRows (q : DiskJetData (AmplitudeTwo ℂ))
    (d k k₂ σ σ₂ : ℂ) (τ : AmplitudeTwo ℂ)
    (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial (AmplitudeTwo ℂ))
    (hq : q.VanishesBelow 1) (hAngle : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hA₀ : rhsA.coeff 0 = 0) (hC₀ : rhsC.coeff 0 = 0) (hJ₀ : rhsJ.coeff 0 = 1)
    (hS₁ : homogeneousComponent 1 rhsS = -(C (2 : AmplitudeTwo ℂ)*uPoly))
    (hA : (q.rawCovariant 1 (circularModalCurvature k k₂) τ pitch rhsA 0).coeff 0 = 0)
    (hC : (q.rawCovariant 1 (circularModalCurvature k k₂) τ pitch rhsC 1).coeff 0 = 0)
    (hJ : (q.rawJacobian 1 (circularModalCurvature k k₂) τ rhsJ).coeff 0 = 0)
    (hS : homogeneousComponent 1 (q.rawMetric 1 (circularModalCurvature k k₂) τ pitch rhsS) = 0)
    (hTilt : circularModalEllipseFactor k k₂ * (q.partial 0 1).coeff 0 = ⟨0, σ, σ₂⟩) :
    homogeneousComponent 1 (q.shape 0) = C (circularModalEllipseFactor k k₂)*uPoly ∧
    homogeneousComponent 1 (q.shape 1) = C (⟨0, σ, σ₂+k*σ⟩ : AmplitudeTwo ℂ)*uPoly +
      C (circularModalCurvature k k₂)*vPoly ∧ homogeneousComponent 1 (q.shape 2) = 0 := by
  let κ := circularModalCurvature k k₂
  let a := circularModalEllipseFactor k k₂
  have hInv : κ*a = 1 := circularModalCurvature_mul_ellipseFactor k k₂
  have hZ := leadingLongitudinal_of_rawRows_of_unit q hq 1 κ τ pitch rhsA rhsC isUnit_one hA₀ hC₀ hA hC
  have hZφ : homogeneousComponent 1 (q.toroidal 2) = 0 := by
    rw [hAngle 2, ← diskAmplitudeAngle_homogeneousComponent, hZ]
    apply MvPolynomial.ext
    intro j
    rw [coeff_diskAmplitudeAngle]
    change AmplitudeTwo.angle d (0 : AmplitudeTwo ℂ) = 0
    apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle]
  let half := AmplitudeTwo.scalar (1/2 : ℂ)
  have hTwo : (2 : AmplitudeTwo ℂ)*half = 1 := by
    dsimp [half]
    rw [← map_ofNat AmplitudeTwo.scalar, ← map_mul]
    norm_num
  have hΛ : 2*(1 : AmplitudeTwo ℂ)^2*κ*(half*a) = 1 := by
    calc
      _ = (2*half)*(κ*a) := by ring
      _ = 1 := by rw [hTwo, hInv, mul_one]
  have hX := leadingNormal_of_rawMetric_of_inverse q hq 1 κ τ 1 (half*a) pitch rhsS hΛ hZ hZφ
    (by simpa using hS₁) hS
  have hFactor : 2 * (1 : AmplitudeTwo ℂ)^2 * 1 * (half*a) = a := by
    rw [one_pow, mul_one, mul_one, ← mul_assoc, hTwo, one_mul]
  rw [hFactor] at hX
  have hYu : (q.partial 0 1).coeff 0 = (⟨0, σ, σ₂+k*σ⟩ : AmplitudeTwo ℂ) := by
    calc
      _ = κ*(a*(q.partial 0 1).coeff 0) := by rw [← mul_assoc, hInv, one_mul]
      _ = _ := by
        rw [hTilt]
        apply AmplitudeTwo.ext <;> simp [κ, circularModalCurvature]
  have hY := leadingBinormal_of_rawJacobian_of_inverse q hq a κ 1 κ τ rhsJ isUnit_one hInv hX hJ₀ hJ
  rw [hYu] at hY
  exact ⟨hX, hY, hZ⟩

end

end GarrenBoozer.Pressure
