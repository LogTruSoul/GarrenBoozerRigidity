import GarrenBoozer.Vacuum.PhysicalScale
import GarrenBoozer.Vacuum.ReferencePitchFirstOrderQA

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

set_option maxHeartbeats 450000 in
/-- The original physical vacuum witness from the finite first-degree
reference QA condition. Exact periodic toroidal transport promotes that
condition to angular independence on a smaller reference disk. -/
theorem vacuum_modeWitness_of_original_currentFree_BoozerDisk_of_firstOrderReferenceQA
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
    (hQA : ∀ t : ℝ, fderiv ℝ (fun w : Transverse =>
      let b := B (0,X (0,transverseSlice t w)); Real.sqrt (b ⬝ᵥ b)) 0 (transverseBasis 1) =
      fderiv ℝ (fun w : Transverse =>
        let b := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b)) 0 (transverseBasis 1))
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference physicalRegion)
    (hDirection : ∀ᶠ δ in 𝓝 0, ∀ a : Vec3 ℝ, diskPsi (fluxScale δ) a < L →
      let c := evaluateDiskCoordinates a (fluxScale δ) 0 (fun ψ => iota (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fun a => b (δ,a))
      DifferentiableAt ℝ (fun p => X (δ,p)) a ∧
      b (δ,a) = Real.sqrt (B (δ,X (δ,a)) ⬝ᵥ B (δ,X (δ,a))) ∧
      fderiv ℝ (fun p => X (δ,p)) a c.direction = c.T • B (δ,X (δ,a))) :
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ, VacuumBoozerModeWitness m B X relabel phase := by
  have hContra (w : Transverse) (hw : w ∈ s) (t : ℝ) :=
    physicalVacuumDirection_of_exact_disk_family (t := t) hL hScale.continuousAt (hFlux w hw 0) hDisk hDirection
  have hBase (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      B (0,X (0,transverseSlice t w)) = cartesianToroidalReference (X (0,transverseSlice t w)) :=
    hReference (hMap w hw t)
  have hRadius' (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      let q := X (0,transverseSlice t w); q 0^2+q 1^2 ≠ 0 := hRadius _ (hMap w hw t)
  let chart := fun p : Transverse × ℝ => X (0,transverseSlice p.2 p.1)
  have hRegular (w : Transverse) (hw : w ∈ s) (t : ℝ) : DifferentiableAt ℝ chart (w,t) := by
    have hSlice : DifferentiableAt ℝ (fun p : Transverse × ℝ => transverseSlice p.2 p.1) (w,t) := by
      rw [differentiableAt_pi]
      intro i
      fin_cases i <;> simp [transverseSlice_coordinates] <;> fun_prop
    exact DifferentiableAt.comp (w,t) (g := fun a : Vec3 ℝ => X (0,a))
      ((hChart w hw t).contDiffAt_spatialSlice.differentiableAt (by norm_num)) hSlice
  have hGnorm : G (0,0) = 1 := by
    apply physicalVacuumScale_toroidalPeriod_one hPositive hAxis (hPeriodic (0,0)) hEmbedded (hRegular 0 h0s)
      (hRadius' 0 h0s) (hBase 0 h0s)
    intro t
    simpa only [show poloidalGenerator (0 : Transverse) = 0 by simp [poloidalGenerator],smul_zero]
      using (hContra 0 h0s t).self_of_nhds
  have hTD (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      DifferentiableAt ℝ (physicalVacuumScale B X G) ((0,w),t) := by
    have hBeta' : CompactSpatialDerivativeTracesAt 2 (fun δ a => beta (δ,a)) 0
        (transverseSlice 0 (referenceDiskProjection (transverseSlice t w))) := by
      rw [referenceDiskProjection_slice]
      exact hBeta w hw
    have hB := vacuumField_contDiffAt_of_disk_compactTraces hL (hFlux w hw t) (hChart w hw t) hBeta'
      (hInv w hw t) hG hScale hDisk
    exact physicalVacuumScale_differentiableAt ((hChart w hw t).contDiffAt_joint_two (by norm_num) |>.differentiableAt (by norm_num))
      (hB.differentiableAt (by norm_num)) (hG.differentiableAt (by norm_num)) (hRadius' w hw t) (hBase w hw t)
  let refRate := fun r : ℝ => iota (0,fluxScale 0*r/2)
  have hPitch (w : Transverse) (hw : w ∈ s) :
      DifferentiableAt ℝ (fun δ => physicalBoozerPitch iota fluxScale (δ,w)) 0 := by
    have hFluxD : DifferentiableAt ℝ (fun δ => diskPsi (fluxScale δ) (transverseSlice 0 w)) 0 := by
      unfold diskPsi
      exact (hScale.differentiableAt (by norm_num)).mul_const _ |>.div_const 2
    exact DifferentiableAt.comp (0 : ℝ) (g := iota)
      (f := fun δ : ℝ => (δ,diskPsi (fluxScale δ) (transverseSlice 0 w))) (hIota w hw)
      (differentiableAt_id.prodMk hFluxD)
  have hRate : DifferentiableAt ℝ refRate 0 := by
    have hIota0 : DifferentiableAt ℝ iota (0,0) := by
      simpa [transverseSlice_coordinates,diskPsi] using hIota 0 h0s
    have hCompose : DifferentiableAt ℝ (fun r : ℝ => ((0 : ℝ),fluxScale 0*r/2)) 0 := by fun_prop
    have hAt : DifferentiableAt ℝ iota ((fun r : ℝ => ((0 : ℝ),fluxScale 0*r/2)) 0) := by simpa using hIota0
    exact DifferentiableAt.comp (0 : ℝ) (g := iota) (f := fun r : ℝ => ((0 : ℝ),fluxScale 0*r/2)) hAt hCompose
  have hT0 (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      physicalVacuumScale B X G ((0,w),t) = chart (w,t) 0^2+chart (w,t) 1^2 :=
    physicalVacuumScale_reference hGnorm (hRadius' w hw t) (hBase w hw t)
  have hS : ∀ᶠ w in 𝓝 (0 : Transverse), w ∈ s := hs.mem_nhds h0s
  have hRotation : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, DifferentiableAt ℝ chart (w,t) ∧
      0 < diskPsi 2 (chart (w,t)) ∧
      fderiv ℝ chart (w,t) (refRate (w 0^2+w 1^2) • poloidalGenerator w,1) =
        ![-chart (w,t) 1,chart (w,t) 0,0] := by
    filter_upwards [hS] with w hw t
    have hR : chart (w,t) 0^2+chart (w,t) 1^2 ≠ 0 := hRadius' w hw t
    have hPos : 0 < diskPsi 2 (chart (w,t)) := by
      rw [show diskPsi 2 (chart (w,t)) = chart (w,t) 0^2+chart (w,t) 1^2 by unfold diskPsi; ring]
      exact lt_of_le_of_ne (by positivity) hR.symm
    refine ⟨hRegular w hw t,hPos,?_⟩
    have hDir := (hContra w hw t).self_of_nhds
    change fderiv ℝ chart (w,t) (physicalBoozerPitch iota fluxScale (0,w) • poloidalGenerator w,1) =
      physicalVacuumScale B X G ((0,w),t) • B (0,chart (w,t)) at hDir
    rw [physicalBoozerPitch_reference,hT0 w hw t,hBase w hw t] at hDir
    rw [cartesianToroidalReference,smul_smul,mul_inv_cancel₀ hR,one_smul] at hDir
    exact hDir
  let strength := fun w t => let b := B (0,chart (w,t)); Real.sqrt (b ⬝ᵥ b)
  have hStrength (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      strength w t = toroidalReferenceStrength chart (w,t) := by
    change (let b := B (0,chart (w,t)); Real.sqrt (b ⬝ᵥ b)) = _
    rw [hBase w hw t]
    exact cartesianToroidalReference_measured_strength _ (by
      rw [show diskPsi 2 (chart (w,t)) = chart (w,t) 0^2+chart (w,t) 1^2 by unfold diskPsi; ring]
      exact hRadius' w hw t)
  have hStrengthD (t : ℝ) : fderiv ℝ (fun w => strength w t) 0 =
      fderiv ℝ (fun w => toroidalReferenceStrength chart (w,t)) 0 :=
    (show (fun w => strength w t) =ᶠ[𝓝 0] fun w => toroidalReferenceStrength chart (w,t) from
      hS.mono (fun w hw => hStrength w hw t)).fderiv_eq
  have hSlope' : fderiv ℝ (fun w => toroidalReferenceStrength chart (w,0)) 0 (transverseBasis 0) ≠ 0 := by
    rw [← hStrengthD 0]
    exact hSlope
  have hQA' (t : ℝ) : fderiv ℝ (fun w => toroidalReferenceStrength chart (w,t)) 0 (transverseBasis 1) =
      fderiv ℝ (fun w => toroidalReferenceStrength chart (w,0)) 0 (transverseBasis 1) := by
    rw [← hStrengthD t,← hStrengthD 0]
    exact hQA t
  obtain ⟨hChartC,hChartInv⟩ :=
    referenceChart_regular_of_disk_compactTraces (hChart 0 h0s 0) (hInv 0 h0s 0)
  have hReferenceQA := toroidalReferenceStrength_eventually_angularIndependent_of_firstOrderQA
    (hChartC.of_le (by norm_num)) hChartInv hRate (fun w => hPeriodic (0,w)) hRotation hSlope' hQA'
  have hReferenceQA' : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, strength w t = strength w 0 := by
    filter_upwards [hS,hReferenceQA] with w hw h t
    exact (hStrength w hw t).trans ((h t).trans (hStrength w hw 0).symm)
  exact vacuum_modeWitness_of_currentFree_BoozerDisk_compactTraces m hm hs h0s hPhys hL hMap hCover hRadius hAxis
    hChart hInv hFlux hVacuum hBeta hG hScale hDisk hPeriodic hPitch hRate.continuousAt
    (fun w _ => physicalBoozerPitch_reference (iota := iota) (scale := fluxScale) w) hSlope hReferenceQA' hTD
    hT0 hReference hContra


/-- Reference angular independence supplies the finite reference QA of the original witness. -/
theorem vacuum_modeWitness_of_original_currentFree_BoozerDisk (m : ℤ) (hm : 2 ≤ m.natAbs)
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
    (hQA : ∀ w ∈ s, ∀ t : ℝ, let b := B (0,X (0,transverseSlice t w));
      let b₀ := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b) = Real.sqrt (b₀ ⬝ᵥ b₀))
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference physicalRegion)
    (hDirection : ∀ᶠ δ in 𝓝 0, ∀ a : Vec3 ℝ, diskPsi (fluxScale δ) a < L →
      let c := evaluateDiskCoordinates a (fluxScale δ) 0 (fun ψ => iota (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fun a => b (δ,a))
      DifferentiableAt ℝ (fun p => X (δ,p)) a ∧
      b (δ,a) = Real.sqrt (B (δ,X (δ,a)) ⬝ᵥ B (δ,X (δ,a))) ∧
      fderiv ℝ (fun p => X (δ,p)) a c.direction = c.T • B (δ,X (δ,a))) :
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ, VacuumBoozerModeWitness m B X relabel phase := by
  apply vacuum_modeWitness_of_original_currentFree_BoozerDisk_of_firstOrderReferenceQA m hm hs h0s hPhys hL hMap hCover hRadius hAxis hEmbedded hPositive hChart hInv hFlux hVacuum hBeta hG hScale hIota hDisk hPeriodic hSlope _ hReference hDirection
  intro t
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  have hS : ∀ᶠ w in 𝓝 (0 : Transverse), w ∈ s := hs.mem_nhds h0s
  exact hS.mono (fun w hw => hQA w hw t)

/-- Projection to the physical RMS estimates in the original API. -/
theorem vacuum_bounds_of_original_currentFree_BoozerDisk (m : ℤ) (hm : 2 ≤ m.natAbs)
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
    (hQA : ∀ w ∈ s, ∀ t : ℝ, let b := B (0,X (0,transverseSlice t w));
      let b₀ := B (0,X (0,transverseSlice 0 w)); Real.sqrt (b ⬝ᵥ b) = Real.sqrt (b₀ ⬝ᵥ b₀))
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference physicalRegion)
    (hDirection : ∀ᶠ δ in 𝓝 0, ∀ a : Vec3 ℝ, diskPsi (fluxScale δ) a < L →
      let c := evaluateDiskCoordinates a (fluxScale δ) 0 (fun ψ => iota (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fun a => b (δ,a))
      DifferentiableAt ℝ (fun p => X (δ,p)) a ∧
      b (δ,a) = Real.sqrt (B (δ,X (δ,a)) ⬝ᵥ B (δ,X (δ,a))) ∧
      fderiv ℝ (fun p => X (δ,p)) a c.direction = c.T • B (δ,X (δ,a))) :
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ,
    let Y := spatiallyRelabeledBoozerChart X relabel phase
    let R := fun (w : Transverse) (p : ℝ × ℝ) => geometricChartRadius (pairedBoozerChart Y) ((p.1,w),p.2)
    let Z := fun (w : Transverse) (p : ℝ × ℝ) => geometricChartHeight (pairedBoozerChart Y) ((p.1,w),p.2)
    let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
    diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 →
    let x := (m : ℝ)^2
    let F := geometricAngularMode m (familyVariation (R 0))
    let Gm := geometricAngularMode m (familyVariation (Z 0))
    let g := diskStrengthJet P
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  obtain ⟨relabel,phase,h⟩ := vacuum_modeWitness_of_original_currentFree_BoozerDisk m hm hs h0s hPhys hL hMap hCover hRadius hAxis hEmbedded hPositive hChart hInv hFlux hVacuum hBeta hG hScale hIota hDisk hPeriodic hSlope hQA hReference hDirection
  exact ⟨relabel,phase,h.bounds⟩

end GarrenBoozer.Vacuum
