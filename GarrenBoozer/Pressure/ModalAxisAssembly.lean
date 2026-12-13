import GarrenBoozer.NearAxis.LeadingRiccati
import GarrenBoozer.Pressure.ModalLeadingShape
import GarrenBoozer.Pressure.SecondAmplitudeRetainedShape

/-! Degree zero and one of the raw modal residuals determine the
first transverse ellipse and both torsion coefficients. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial

noncomputable section

private abbrev A₂ := AmplitudeTwo ℂ

private theorem circularModal_leading_at_orderOne (p : DiskPolynomial A₂)
    (hp : VanishesBelow 1 p) : truncate 1 p = homogeneousComponent 1 p := by
  have h0 : p.coeff 0 = 0 := hp 0 (by simp)
  simp [truncate, Finset.sum_range_succ, homogeneousComponent_zero, h0]

theorem circularModalLeadingTruncate_of_rawRows (q : DiskJetData A₂)
    (d k k₂ σ σ₂ : ℂ) (τ : A₂) (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial A₂)
    (hq : q.VanishesBelow 1) (hAngle : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hA₀ : rhsA.coeff 0 = 0) (hC₀ : rhsC.coeff 0 = 0) (hJ₀ : rhsJ.coeff 0 = 1)
    (hS₁ : homogeneousComponent 1 rhsS = -(C (2 : A₂)*uPoly))
    (hA : (q.rawCovariant 1 (circularModalCurvature k k₂) τ pitch rhsA 0).coeff 0 = 0)
    (hC : (q.rawCovariant 1 (circularModalCurvature k k₂) τ pitch rhsC 1).coeff 0 = 0)
    (hJ : (q.rawJacobian 1 (circularModalCurvature k k₂) τ rhsJ).coeff 0 = 0)
    (hS : homogeneousComponent 1 (q.rawMetric 1 (circularModalCurvature k k₂) τ pitch rhsS) = 0)
    (hTilt : circularModalEllipseFactor k k₂ * (q.partial 0 1).coeff 0 = ⟨0, σ, σ₂⟩) :
    modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂ := by
  obtain ⟨hX, hY, hZ⟩ :=
    circularModalLeadingShape_of_rawRows q d k k₂ σ σ₂ τ pitch rhsA rhsC rhsS rhsJ hq hAngle
      hA₀ hC₀ hJ₀ hS₁ hA hC hJ hS hTilt
  have hTiltProduct : circularModalCurvature k k₂ * ⟨0, σ, σ₂⟩ =
      (⟨0, σ, σ₂+k*σ⟩ : A₂) := by
    apply AmplitudeTwo.ext <;> simp [circularModalCurvature]
  exact circularPressureSecondLeadingShape_of_polynomials d k k₂ σ σ₂ q hAngle
    ((circularModal_leading_at_orderOne _ (hq 0).1).trans hX)
    (by rw [circularModal_leading_at_orderOne _ (hq 1).1, hY, hTiltProduct])
    ((circularModal_leading_at_orderOne _ (hq 2).1).trans hZ)

theorem circularModalTorsion_of_rawRows (q : DiskJetData A₂)
    (d k k₂ σ σ₂ τ₁ τ₂ : ℂ) (pitch rhsA rhsC : DiskPolynomial A₂)
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂)
    (hPitch : pitch.coeff 0 = AmplitudeTwo.scalar (1/3))
    (hTargetA : homogeneousComponent 1 rhsA = -(C (AmplitudeTwo.scalar (1/3))*vPoly))
    (hTargetC : homogeneousComponent 1 rhsC = C (AmplitudeTwo.scalar (1/3))*uPoly)
    (hA : homogeneousComponent 1
      (q.rawCovariant 1 (circularModalCurvature k k₂) ⟨0, τ₁, τ₂⟩ pitch rhsA 0) = 0)
    (hC : homogeneousComponent 1
      (q.rawCovariant 1 (circularModalCurvature k k₂) ⟨0, τ₁, τ₂⟩ pitch rhsC 1) = 0) :
    d*σ+2*τ₁ = 0 ∧ d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0 := by
  let a := circularModalEllipseFactor k k₂
  let c := circularModalCurvature k k₂
  let b : A₂ := ⟨0, σ, σ₂⟩
  let third : A₂ := AmplitudeTwo.scalar (1/3)
  have hb : b*c = (⟨0, σ, σ₂+k*σ⟩ : A₂) := by
    apply AmplitudeTwo.ext <;> simp [b, c, circularModalCurvature] <;> ring
  have hb' : AmplitudeTwo.angle d b*c+b*AmplitudeTwo.angle d c =
      AmplitudeTwo.angle d (b*c) := by
    apply AmplitudeTwo.ext <;> simp [b, c, circularModalCurvature, AmplitudeTwo.angle] <;> ring
  have hShape : circularPressureSecondLeadingShape d k k₂ σ σ₂ =
      leadingPlanarEllipse a (b*c) c (AmplitudeTwo.angle d a)
        (AmplitudeTwo.angle d b*c+b*AmplitudeTwo.angle d c) (AmplitudeTwo.angle d c) := by
    rw [hb', hb]
    rfl
  obtain ⟨r, hr, hq⟩ := modalShape_exists_higherRemainder 1 q
  rw [hLeading, hShape] at hq
  have hInv : a*c = 1 := (mul_comm a c).trans (circularModalCurvature_mul_ellipseFactor k k₂)
  have h := leadingRiccati_of_rawCovariants a c (AmplitudeTwo.angle d a)
    (AmplitudeTwo.angle d c) b (AmplitudeTwo.angle d b) third 1 c
    ⟨0, τ₁, τ₂⟩ 0 third 1 r hr hInv pitch rhsA rhsC hPitch
    (by simpa [third] using hTargetA) (by simpa [third] using hTargetC)
    (by rw [← hq]; exact ⟨hA, hC⟩)
  have hTwo : (2 : A₂) = AmplitudeTwo.scalar (2 : ℂ) := (map_ofNat AmplitudeTwo.scalar 2).symm
  rw [hTwo] at h
  have h₁ := congrArg AmplitudeTwo.linear h
  have h₂ := congrArg AmplitudeTwo.quadratic h
  simp [a, b, third, circularModalEllipseFactor, AmplitudeTwo.angle, pow_succ] at h₁ h₂
  have hFirst : d*σ+2*τ₁ = 0 := by linear_combination h₁
  refine ⟨hFirst, ?_⟩
  linear_combination h₂/2 + k*hFirst

end

end GarrenBoozer.Pressure
