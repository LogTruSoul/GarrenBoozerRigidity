import GarrenBoozer.Vacuum.OriginalVacuumScaleBounds
import GarrenBoozer.Vacuum.FiniteQAFamily

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

/-- The original strictly toroidal vacuum family is first-order rigid in
every nonrigid Fourier mode under QA through degree three. The original
assumption is phrased in terms of the actual field-strength polynomials
before variation. The same witness gives the three physical RMS bounds. -/
theorem vacuum_rigidity_of_original_currentFree_BoozerDisk_finite_QA
    (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {I G iota : ℝ × ℝ → ℝ} {fluxScale : ℝ → ℝ} {beta b : ℝ × Vec3 ℝ → ℝ} {L : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hPhys : IsOpen physicalRegion) (hL : 0 < L)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (0,transverseSlice t w) ∈ physicalRegion)
    (hCover : ∀ q ∈ physicalRegion, ∃ w ∈ s, ∃ t : ℝ, q = X (0,transverseSlice t w))
    (hRadius : ∀ q ∈ physicalRegion, q 0 ^ 2 + q 1 ^ 2 ≠ 0)
    (hAxis : X (0,transverseSlice 0 0) = ![1,0,0])
    (hEmbedded : InjOn (fun t => X (0,transverseSlice t 0)) (Ico 0 (2*Real.pi)))
    (hPositive : 0 < G (0,0))
    (hChart : ∀ w ∈ s, ∀ t : ℝ, CompactSpatialDerivativeTracesAt 4 (fun δ a => X (δ,a)) 0 (transverseSlice t w))
    (hInv : ∀ w ∈ s, ∀ t : ℝ, (fderiv ℝ (fun a => X (0,a)) (transverseSlice t w)).IsInvertible)
    (hFlux : ∀ w ∈ s, ∀ t : ℝ, diskPsi (fluxScale 0) (transverseSlice t w) < L)
    (hVacuum : ∀ q ∈ physicalRegion, ∀ᶠ δ in 𝓝 0,
      curl (fun p => B (δ,p)) q = 0 ∧ divergence (fun p => B (δ,p)) q = 0)
    (hBeta : ∀ w ∈ s, CompactSpatialDerivativeTracesAt 2 (fun δ a => beta (δ,a)) 0 (transverseSlice 0 w))
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0) (hScale : ContDiffAt ℝ 2 fluxScale 0)
    (hIota : ∀ w ∈ s, DifferentiableAt ℝ iota (0,diskPsi (fluxScale 0) (transverseSlice 0 w)))
    (hDisk : ∀ᶠ δ in 𝓝 0, CurrentFreeBoozerDiskAt (fun q => B (δ,q)) (fun a => X (δ,a))
      (fun ψ => I (δ,ψ)) (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fluxScale δ) L)
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (hSlope : fderiv ℝ (fun w : Transverse =>
      let b := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b)) 0 (transverseBasis 0) ≠ 0)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference physicalRegion)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (hQA : ∀ t : ℝ, ∀ᶠ δ : ℝ in 𝓝 0,
      diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (δ,t)) 3 =
        diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (δ,0)) 3)
    (hDirection : ∀ᶠ δ in 𝓝 0, ∀ a : Vec3 ℝ, diskPsi (fluxScale δ) a < L →
      let c := evaluateDiskCoordinates a (fluxScale δ) 0 (fun ψ => iota (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fun a => b (δ,a))
      DifferentiableAt ℝ (fun p => X (δ,p)) a ∧
      b (δ,a) = Real.sqrt (B (δ,X (δ,a)) ⬝ᵥ B (δ,X (δ,a))) ∧
      fderiv ℝ (fun p => X (δ,p)) a c.direction = c.T • B (δ,X (δ,a))) :
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ,
      VacuumBoozerModeWitness m B X relabel phase ∧
      geometricAngularMode m (familyVariation
        (fun p : ℝ × ℝ => geometricChartRadius (pairedBoozerChart X) ((p.1,0),p.2))) = 0 ∧
      geometricAngularMode m (familyVariation
        (fun p : ℝ × ℝ => geometricChartHeight (pairedBoozerChart X) ((p.1,0),p.2))) = 0 := by
  have hFinite := (originalBoozerQAThrough_iff_diskTaylor (by decide : 3 ≤ 4)
    (hStrength 0 h0s)).mpr hQA
  obtain ⟨relabel,phase,h⟩ := vacuum_modeWitness_of_original_currentFree_BoozerDisk_of_firstOrderReferenceQA
    m hm hs h0s hPhys hL hMap hCover hRadius hAxis hEmbedded hPositive hChart hInv hFlux hVacuum
    hBeta hG hScale hIota hDisk hPeriodic hSlope
    (fun t => hFinite.firstReferenceDerivative (by decide) t (transverseBasis 1)) hReference hDirection
  have hP (w : Transverse) (_ : w ∈ s) : ∀ᶠ δ : ℝ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi) :=
    Eventually.of_forall (fixedBoozerStrength_periodic_of_chart hPeriodic w)
  have hRigid := h.rigidity_of_finite_QA hm hs h0s hStrength hP hFinite
  rw [h.axisGeometricCoordinates.1,h.axisGeometricCoordinates.2] at hRigid
  exact ⟨relabel,phase,h,hRigid⟩

end GarrenBoozer.Vacuum
