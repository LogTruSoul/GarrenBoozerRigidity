import GarrenBoozer.Vacuum.ActualNormalizedVacuumFamily
import GarrenBoozer.Vacuum.FluxProfileExtension

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix MvPolynomial Set Filter Topology

/-- The one-sided pitch endpoint with separate ambient and reference tubes. -/
theorem toroidalVacuum_of_actual_normalized_circle_family_of_oneSidedPitch_on_separate_tubes
    (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {Ω ambient : Set (Vec3 ℝ)}
    {I G ι P : ℝ × ℝ → ℝ} {scale : ℝ → ℝ} {β p : ℝ × Vec3 ℝ → ℝ} {L a : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hΩ : IsOpen Ω) (hL : 0 < L)
    (hSubset : Ω ⊆ ambient)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (0,transverseSlice t w) ∈ Ω)
    (hCover : ∀ q ∈ Ω, ∃ w ∈ s, ∃ t : ℝ, q = X (0,transverseSlice t w))
    (hRadius : ∀ q ∈ Ω, q 0^2+q 1^2 ≠ 0)
    (hAxis : diskAxisCurve (fun z => X (0,z)) = circleRadial)
    (hChart : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (fun δ z => X (δ,z)) 0 (transverseSlice t w))
    (hInv : ∀ w ∈ s, ∀ t : ℝ, (fderiv ℝ (fun z => X (0,z)) (transverseSlice t w)).IsInvertible)
    (hFlux : ∀ w ∈ s, ∀ t : ℝ, diskPsi (scale 0) (transverseSlice t w) < L)
    (hTube : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z < L → X (δ,z) ∈ ambient)
    (hVacuum : ∀ᶠ δ in 𝓝 0, ∀ q ∈ ambient, ContinuousAt (fun z => B (δ,z)) q ∧
      curl (fun z => B (δ,z)) q = 0 ∧ divergence (fun z => B (δ,z)) q = 0)
    (hBeta : ∀ w ∈ s,
      CompactSpatialDerivativeTracesAt 2 (fun δ z => β (δ,z)) 0 (transverseSlice 0 w))
    (hβPer : ∀ᶠ δ in 𝓝 0, ∀ u v : ℝ,
      Function.Periodic (fun t => β (δ,![u,v,t])) (2*Real.pi))
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0)
    (hScale : ContDiffAt ℝ 2 scale 0) (hScaleRef : scale 0 = 1)
    {pitchTrace : ℝ → C(Icc (0 : ℝ) L,ℝ)}
    (hPitchTrace : ∀ᶠ δ in 𝓝 0, ∀ q : Icc (0 : ℝ) L, pitchTrace δ q = ι (δ,↑q))
    (hPitchParameter : DifferentiableAt ℝ pitchTrace 0)
    (hProfiles : ∀ᶠ δ in 𝓝 0,
      ContDiffOn ℝ 2 (fun ψ => I (δ,ψ)) (Icc 0 L) ∧
      ContDiffOn ℝ 2 (fun ψ => G (δ,ψ)) (Icc 0 L) ∧
      ContDiffOn ℝ 1 (fun ψ => ι (δ,ψ)) (Icc 0 L))
    (hPunctured : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z ∈ Ioo 0 L →
      ∃ χ r, BoozerEquilibriumAt
        (fun q => B (δ,q)) (fun q => X (δ,q)) (fun q => p (δ,q)) (pulledBackStrength B X δ)
        (fun q => β (δ,q)) χ r (fun ψ => ι (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun ψ => P (δ,ψ)) z (scale δ) 0)
    (hPer : ∀ p : ℝ × Transverse, Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (ha : a ≠ 0)
    (hPhase : ∀ t : ℝ,
      homogeneousComponent 1
        (diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 1) = C a*uPoly)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference Ω)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w)) :
    ToroidalVacuumFamilyConclusions m X B := by
  let pitch := fluxProfileExtension ι
  have hPitchEq (δ ψ : ℝ) (hψ : 0 ≤ ψ) : pitch (δ,ψ) = ι (δ,ψ) :=
    fluxProfileExtension_of_nonneg ι (δ,ψ) hψ
  have hPitch (w : Transverse) (hw : w ∈ s) :
      DifferentiableAt ℝ pitch (0,diskPsi (scale 0) (transverseSlice 0 w)) := by
    have hNonneg : 0 ≤ diskPsi (scale 0) (transverseSlice 0 w) := by
      rw [hScaleRef]
      unfold diskPsi
      positivity
    exact differentiableAt_fluxProfileExtension_of_uniform hNonneg (hFlux w hw 0)
      hPitchTrace hPitchParameter hProfiles.self_of_nhds.2.2
  have hProfiles' : ∀ᶠ δ in 𝓝 0,
      ContDiffOn ℝ 2 (fun ψ => I (δ,ψ)) (Icc 0 L) ∧
      ContDiffOn ℝ 2 (fun ψ => G (δ,ψ)) (Icc 0 L) ∧
      ContinuousWithinAt (fun ψ => pitch (δ,ψ)) (Icc 0 L) 0 := by
    filter_upwards [hProfiles] with δ h
    refine ⟨h.1,h.2.1,?_⟩
    exact (h.2.2.continuousOn 0 ⟨le_rfl,hL.le⟩).congr
      (fun ψ hψ => hPitchEq δ ψ hψ.1) (hPitchEq δ 0 le_rfl)
  have hPunctured' : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z ∈ Ioo 0 L →
      ∃ χ r, BoozerEquilibriumAt
        (fun q => B (δ,q)) (fun q => X (δ,q)) (fun q => p (δ,q)) (pulledBackStrength B X δ)
        (fun q => β (δ,q)) χ r (fun ψ => pitch (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun ψ => P (δ,ψ)) z (scale δ) 0 := by
    filter_upwards [hPunctured] with δ h z hz
    obtain ⟨χ,r,h⟩ := h z hz
    have he := hPitchEq δ (diskPsi (scale δ) z) hz.1.le
    refine ⟨χ,r,{ h with
      volumeNonzero := ?_, contravariantField := ?_, fluxForm := ?_ }⟩
    · simpa only [evaluateDiskCoordinates,he] using h.volumeNonzero
    · simpa only [evaluateDiskCoordinates,he] using h.contravariantField
    · simpa only [evaluateDiskCoordinates,he] using h.fluxForm
  exact toroidalVacuum_of_actual_normalized_circle_family_on_separate_tubes
    m hm hs h0s hΩ hL hSubset hMap hCover hRadius
    hAxis hChart hInv hFlux hTube hVacuum hBeta hβPer hG hScale hScaleRef hProfiles' hPitch
    hPunctured' hPer ha hPhase hReference hStrength

/-- The normalized physical vacuum theorem with the rotational transform
given on its physical, one-sided flux domain. Parameter differentiability
of the continuous profile is measured in the uniform norm. -/
theorem toroidalVacuum_of_actual_normalized_circle_family_of_oneSidedPitch
    (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {Ω : Set (Vec3 ℝ)}
    {I G ι P : ℝ × ℝ → ℝ} {scale : ℝ → ℝ} {β p : ℝ × Vec3 ℝ → ℝ} {L a : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hΩ : IsOpen Ω) (hL : 0 < L)
    (hCover : ∀ q ∈ Ω, ∃ w ∈ s, ∃ t : ℝ, q = X (0,transverseSlice t w))
    (hRadius : ∀ q ∈ Ω, q 0^2+q 1^2 ≠ 0)
    (hAxis : diskAxisCurve (fun z => X (0,z)) = circleRadial)
    (hChart : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (fun δ z => X (δ,z)) 0 (transverseSlice t w))
    (hInv : ∀ w ∈ s, ∀ t : ℝ, (fderiv ℝ (fun z => X (0,z)) (transverseSlice t w)).IsInvertible)
    (hFlux : ∀ w ∈ s, ∀ t : ℝ, diskPsi (scale 0) (transverseSlice t w) < L)
    (hTube : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z < L → X (δ,z) ∈ Ω)
    (hVacuum : ∀ᶠ δ in 𝓝 0, ∀ q ∈ Ω, ContinuousAt (fun z => B (δ,z)) q ∧
      curl (fun z => B (δ,z)) q = 0 ∧ divergence (fun z => B (δ,z)) q = 0)
    (hBeta : ∀ w ∈ s,
      CompactSpatialDerivativeTracesAt 2 (fun δ z => β (δ,z)) 0 (transverseSlice 0 w))
    (hβPer : ∀ᶠ δ in 𝓝 0, ∀ u v : ℝ,
      Function.Periodic (fun t => β (δ,![u,v,t])) (2*Real.pi))
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0)
    (hScale : ContDiffAt ℝ 2 scale 0) (hScaleRef : scale 0 = 1)
    {pitchTrace : ℝ → C(Icc (0 : ℝ) L,ℝ)}
    (hPitchTrace : ∀ᶠ δ in 𝓝 0, ∀ q : Icc (0 : ℝ) L, pitchTrace δ q = ι (δ,↑q))
    (hPitchParameter : DifferentiableAt ℝ pitchTrace 0)
    (hProfiles : ∀ᶠ δ in 𝓝 0,
      ContDiffOn ℝ 2 (fun ψ => I (δ,ψ)) (Icc 0 L) ∧
      ContDiffOn ℝ 2 (fun ψ => G (δ,ψ)) (Icc 0 L) ∧
      ContDiffOn ℝ 1 (fun ψ => ι (δ,ψ)) (Icc 0 L))
    (hPunctured : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z ∈ Ioo 0 L →
      ∃ χ r, BoozerEquilibriumAt
        (fun q => B (δ,q)) (fun q => X (δ,q)) (fun q => p (δ,q)) (pulledBackStrength B X δ)
        (fun q => β (δ,q)) χ r (fun ψ => ι (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun ψ => P (δ,ψ)) z (scale δ) 0)
    (hPer : ∀ p : ℝ × Transverse, Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (ha : a ≠ 0)
    (hPhase : ∀ t : ℝ,
      homogeneousComponent 1
        (diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 1) = C a*uPoly)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference Ω)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w)) :
    ToroidalVacuumFamilyConclusions m X B := by
  exact toroidalVacuum_of_actual_normalized_circle_family_of_oneSidedPitch_on_separate_tubes
    m hm hs h0s hΩ hL Subset.rfl (fun w hw t => hTube.self_of_nhds _ (hFlux w hw t))
    hCover hRadius hAxis hChart hInv hFlux hTube hVacuum hBeta hβPer hG hScale hScaleRef
    hPitchTrace hPitchParameter hProfiles hPunctured hPer ha hPhase hReference hStrength

/-- The ambient vacuum tube need not be the image of the reference chart.
The reference subdomain is open by the inverse function theorem and is
chosen from the transverse disk used for the local strength bounds. -/
theorem toroidalVacuum_of_actual_normalized_circle_family_of_oneSidedPitch_on_common_tube
    (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {Ω : Set (Vec3 ℝ)}
    {I G ι P : ℝ × ℝ → ℝ} {scale : ℝ → ℝ} {β p : ℝ × Vec3 ℝ → ℝ} {L a : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hL : 0 < L)
    (hRadius : ∀ q ∈ Ω, q 0^2+q 1^2 ≠ 0)
    (hAxis : diskAxisCurve (fun z => X (0,z)) = circleRadial)
    (hChart : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (fun δ z => X (δ,z)) 0 (transverseSlice t w))
    (hInv : ∀ w ∈ s, ∀ t : ℝ, (fderiv ℝ (fun z => X (0,z)) (transverseSlice t w)).IsInvertible)
    (hFlux : ∀ w ∈ s, ∀ t : ℝ, diskPsi (scale 0) (transverseSlice t w) < L)
    (hTube : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z < L → X (δ,z) ∈ Ω)
    (hVacuum : ∀ᶠ δ in 𝓝 0, ∀ q ∈ Ω, ContinuousAt (fun z => B (δ,z)) q ∧
      curl (fun z => B (δ,z)) q = 0 ∧ divergence (fun z => B (δ,z)) q = 0)
    (hBeta : ∀ w ∈ s,
      CompactSpatialDerivativeTracesAt 2 (fun δ z => β (δ,z)) 0 (transverseSlice 0 w))
    (hβPer : ∀ᶠ δ in 𝓝 0, ∀ u v : ℝ,
      Function.Periodic (fun t => β (δ,![u,v,t])) (2*Real.pi))
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0)
    (hScale : ContDiffAt ℝ 2 scale 0) (hScaleRef : scale 0 = 1)
    {pitchTrace : ℝ → C(Icc (0 : ℝ) L,ℝ)}
    (hPitchTrace : ∀ᶠ δ in 𝓝 0, ∀ q : Icc (0 : ℝ) L, pitchTrace δ q = ι (δ,↑q))
    (hPitchParameter : DifferentiableAt ℝ pitchTrace 0)
    (hProfiles : ∀ᶠ δ in 𝓝 0,
      ContDiffOn ℝ 2 (fun ψ => I (δ,ψ)) (Icc 0 L) ∧
      ContDiffOn ℝ 2 (fun ψ => G (δ,ψ)) (Icc 0 L) ∧
      ContDiffOn ℝ 1 (fun ψ => ι (δ,ψ)) (Icc 0 L))
    (hPunctured : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z ∈ Ioo 0 L →
      ∃ χ r, BoozerEquilibriumAt
        (fun q => B (δ,q)) (fun q => X (δ,q)) (fun q => p (δ,q)) (pulledBackStrength B X δ)
        (fun q => β (δ,q)) χ r (fun ψ => ι (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun ψ => P (δ,ψ)) z (scale δ) 0)
    (hPer : ∀ p : ℝ × Transverse, Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (ha : a ≠ 0)
    (hPhase : ∀ t : ℝ,
      homogeneousComponent 1
        (diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 1) = C a*uPoly)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference Ω)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w)) :
    ToroidalVacuumFamilyConclusions m X B := by
  let referenceChart : Vec3 ℝ → Vec3 ℝ := fun z => X (0,z)
  let chartDomain := referenceDiskProjection ⁻¹' s
  let referenceRegion := referenceChart '' chartDomain
  have hSlice (z : Vec3 ℝ) : transverseSlice (z 2) (referenceDiskProjection z) = z := by
    ext i
    fin_cases i <;> simp [referenceDiskProjection,transverseSlice_coordinates]
  have hOpenDomain : IsOpen chartDomain :=
    hs.preimage referenceDiskProjection.continuous
  have hOpenReference : IsOpen referenceRegion := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z,hz,rfl⟩
    have hz' : referenceDiskProjection z ∈ s := hz
    have hRegular : ContDiffAt ℝ 4 referenceChart z := hSlice z ▸
      (hChart (referenceDiskProjection z) hz' (z 2)).contDiffAt_spatialSlice
    have hInvertible : (fderiv ℝ referenceChart z).IsInvertible := hSlice z ▸
      hInv (referenceDiskProjection z) hz' (z 2)
    obtain ⟨e,he⟩ := hInvertible
    have hDeriv : HasFDerivAt referenceChart e.toContinuousLinearMap z := by
      rw [he]
      exact (hRegular.differentiableAt (by norm_num)).hasFDerivAt
    rw [← (hRegular.hasStrictFDerivAt hDeriv (by norm_num)).map_nhds_eq_of_equiv]
    exact mem_map.mpr (mem_of_superset (hOpenDomain.mem_nhds hz) (fun y hy => ⟨y,hy,rfl⟩))
  have hCover : ∀ q ∈ referenceRegion, ∃ w ∈ s, ∃ t : ℝ,
      q = X (0,transverseSlice t w) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨referenceDiskProjection z,hz,z 2,by rw [hSlice]⟩
  have hMap (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      X (0,transverseSlice t w) ∈ referenceRegion :=
    ⟨transverseSlice t w,by simpa only [chartDomain,mem_preimage,referenceDiskProjection_slice] using hw,rfl⟩
  have hSubset : referenceRegion ⊆ Ω := by
    intro q hq
    obtain ⟨w,hw,t,rfl⟩ := hCover q hq
    exact hTube.self_of_nhds _ (hFlux w hw t)
  exact toroidalVacuum_of_actual_normalized_circle_family_of_oneSidedPitch_on_separate_tubes
    m hm hs h0s hOpenReference hL hSubset hMap hCover (fun q hq => hRadius q (hSubset hq))
    hAxis hChart hInv hFlux hTube hVacuum hBeta hβPer hG hScale hScaleRef
    hPitchTrace hPitchParameter hProfiles hPunctured hPer ha hPhase (hReference.mono hSubset) hStrength

end GarrenBoozer.Vacuum
