import GarrenBoozer.Pressure.ActualPressureFamily
import GarrenBoozer.Pressure.PhysicalPressureStrengthBound
import GarrenBoozer.NearAxis.FiniteQABetaSelection

namespace GarrenBoozer.Pressure

open Geometry NearAxis Generic MvPolynomial Set Filter Matrix
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

local notation "Angle" => AddCircle (2*Real.pi)

/-- Both cubic pressure cost bounds for actual equilibria in a
regular Boozer family based on the normalized circular reference.
The prescribed first strength jet is QA and the axis has a highest
positive first frequency. The doubled strength is measured at fixed
magnetic labels. -/
theorem outwardPressure_cubicBounds_of_normalized_Boozer_family
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {D : Set Transverse} {physical : Set (Vec3 ℝ)}
    (hs : IsOpen s) (h₀ : (0 : ℝ) ∈ s) (hD : IsOpen D) (hD₀ : (0 : Transverse) ∈ D)
    (hPhysical : IsOpen physical)
    {X B : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ strength₀ : ℝ → ℝ} {a : ℝ}
    (c t B₂₀ b₃₀ : ℝ) (ha : 0 < a)
    (hB₀pos : ∀ δ ∈ s, 0 < B₀ δ) (hBRef : B₀ 0 = 1) (hbRef : strength₀ 0 = 1)
    (hGPos : 0 < G 0 0)
    (hX : CompactSpatialDerivativeTraces K s 4 X)
    (hb : CompactSpatialDerivativeTraces K s 4 b)
    (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ φ ∈ Icc (0 : ℝ) (2*Real.pi), transverseSlice φ 0 ∈ K)
    (hXPer : ∀ δ ∈ s, ∀ φ : ℝ,
      (fun z => X δ ((2*Real.pi) • basisPhi + z)) =ᶠ[𝓝 (transverseSlice φ 0)] X δ)
    (hbPer : ∀ δ ∈ s, ∀ u ∈ D,
      Function.Periodic (fun φ => b δ (transverseSlice φ u)) (2*Real.pi))
    (hβPer : ∀ δ ∈ s, ∀ u ∈ D,
      Function.Periodic (fun φ => β δ (transverseSlice φ u)) (2*Real.pi))
    (hChart : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ, ContDiffAt ℝ 4 (X δ) (transverseSlice φ u))
    (hbTube : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ, ContDiffAt ℝ 3 (b δ) (transverseSlice φ u))
    (hβTube : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ, ContDiffAt ℝ 2 (β δ) (transverseSlice φ u))
    (hInv : ∀ δ ∈ s, ∀ φ, (fderiv ℝ (X δ) (transverseSlice φ 0)).IsInvertible)
    (hCurv : ∀ δ ∈ s, ∀ φ, let v := deriv (curveAxisTangent (diskAxisCurve (X δ))) φ; 0 < v ⬝ᵥ v)
    (hB : ∀ δ ∈ s, ∀ φ, ContinuousAt (B δ) (X δ (transverseSlice φ 0)))
    (hStrengthRef : ∀ u ∈ D, ∀ φ : ℝ, b 0 (transverseSlice φ u) = b 0 (transverseSlice 0 u))
    (hQuadraticQA : ∀ δ ∈ s, ∀ φ : ℝ,
      diskTaylor (b δ ∘ transverseSlice φ) 2 = diskTaylor (b δ ∘ transverseSlice 0) 2)
    (hTangentQA : ∀ e (φ : ℝ),
      deriv (fun δ => (diskTaylor (b δ ∘ transverseSlice φ) 3).coeff e) 0 =
        deriv (fun δ => (diskTaylor (b δ ∘ transverseSlice 0) 3).coeff e) 0)
    (hAxisStrength : ∀ δ ∈ s, b δ (transverseSlice 0 0) = strength₀ δ)
    (hAxisNonzero : ∀ δ ∈ s, strength₀ δ ≠ 0)
    (hAxisReg : ContDiffAt ℝ 2 strength₀ 0) (hB₀ : ContDiffAt ℝ 2 B₀ 0)
    (hι₀ : ContDiffAt ℝ 2 (fun δ => ι δ 0) 0) (hG₀ : ContDiffAt ℝ 2 (fun δ => G δ 0) 0)
    (h₂ : ∀ f ∈ ({ι,I,G} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 1 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0) 0)
    (h₄ : ∀ f ∈ ({I,G} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 2 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0/2) 0)
    (hι : ∀ δ ∈ s, ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*a/2)))
    (hI : ∀ δ ∈ s, ContDiffOn ℝ 2 (I δ) (Icc 0 (B₀ δ*a/2)))
    (hG : ∀ δ ∈ s, ContDiffOn ℝ 2 (G δ) (Icc 0 (B₀ δ*a/2)))
    (hP : ∀ δ ∈ s, ContDiffOn ℝ 2 (P δ) (Icc 0 (B₀ δ*a/2)))
    (hCurrent : iteratedDerivWithin 1 (fun q : ℝ => I 0 (q/2)) (Icc 0 a) 0 = 1/3)
    (hCurrent₄ : iteratedDerivWithin 2 (fun q : ℝ => I 0 (q/2)) (Icc 0 a) 0/2 = 0)
    (hPressure : iteratedDerivWithin 1 (fun q : ℝ => P 0 (q/2)) (Icc 0 a) 0 = -1/7)
    (hReferenceJet : diskTaylor (b 0 ∘ transverseSlice 0) 3 =
      1+C 1*uPoly+(C (B₂₀+c)*uPoly^2+C (B₂₀-c)*vPoly^2)+
        (C b₃₀*uPoly^3+C t*uPoly*vPoly^2))
    (hAxis : diskAxisCurve (X 0) = circleRadial)
    (hRefMap : ∀ u ∈ D, ∀ φ : ℝ, X 0 (transverseSlice φ u) ∈ physical)
    (hRefInv : ∀ u ∈ D, ∀ φ : ℝ, (fderiv ℝ (X 0) (transverseSlice φ u)).IsInvertible)
    (hRefRadius : ∀ x ∈ physical, x 0^2+x 1^2 ≠ 0)
    (hRefPeriod : ∀ u ∈ D, Function.Periodic (fun φ => X 0 (transverseSlice φ u)) (2*Real.pi))
    (hRefB : ContDiffOn ℝ 2 (B 0) physical)
    (hRefBNonzero : ∀ x ∈ physical, B 0 x ≠ 0)
    (hRefSymmetry : ToroidallyEquivariantOn (B 0) physical)
    (hRefMagnitude : ∀ u ∈ D, ∀ φ : ℝ, b 0 (transverseSlice φ u) =
      physicalMagneticStrength (B 0) (X 0 (transverseSlice φ u)))
    (hTube : ∀ δ ∈ s, ∀ u ∈ D, u ≠ 0 → ∀ φ : ℝ, ∃ χ ρ,
      BoozerEquilibriumAt (B δ) (X δ) (p δ) (b δ) (β δ) χ ρ
        (ι δ) (I δ) (G δ) (P δ) (transverseSlice φ u) (B₀ δ) 0)
    (hMean : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      (∫ θ : Angle, (β 0 (transverseSlice 0 (u • poloidalUnitDirection θ)) : ℂ)
        ∂AddCircle.haarAddCircle).re = 0)
    (hTilt : let axis := diskAxisCurve (X 0)
      let frame φ := ![curveAxisNormal axis φ,curveAxisBinormal axis φ,curveAxisTangent axis φ]
      let q := actualDiskJetData (physicalFrameOffsets (X 0) axis frame) 0
      (q.truncateShapeCubic.partial 0 1).coeff 0 = 0) :
    let η φ := deriv (fun δ => diskAxisCurve (X δ) φ) 0
    let F n := Vacuum.geometricAngularMode n (fun φ => circularDisplacementComponents η φ 0)
    let Gdisp n := Vacuum.geometricAngularMode n (fun φ => circularDisplacementComponents η φ 2)
    let z (m : ℤ) (j : Fin 4) := Vacuum.geometricAngularMode (2*m) (fun φ =>
      iteratedDeriv 2 (fun δ => transverseCoefficient (diskTaylor (b δ ∘ transverseSlice φ) 3)
        (3-j.val) j.val) 0/2)
    ∀ m : ℤ, 2 ≤ m.natAbs →
      (∀ n : ℤ, n ∉ Finset.Icc (-|m|) |m| → F n = 0 ∧ Gdisp n = 0) →
      F m ≠ 0 ∨ Gdisp m ≠ 0 →
      let x := (m : ℝ)^2
      (Complex.normSq (F m)+Complex.normSq (Gdisp m))^2*pressureUnitSquaredCost c x ≤ strengthSq (z m) ∧
        (Complex.normSq (F m))^2*pressureRadialSquaredCost c x ≤ strengthSq (z m) := by
  intro η F Gdisp z
  apply physicalCubicBounds_of_positiveModes c
    (fun φ => circularDisplacementComponents η φ 0)
    (fun φ => circularDisplacementComponents η φ 2)
    (fun j φ => iteratedDeriv 2 (fun δ =>
      transverseCoefficient (diskTaylor (b δ ∘ transverseSlice φ) 3) (3-j.val) j.val) 0/2)
  intro m hm hSupported hNonzero
  let x := (m : ℝ)^2
  have hNear : ∀ᶠ δ : ℝ in 𝓝 0, δ ∈ s := hs.mem_nhds h₀
  have hNearD : ∀ᶠ u : Transverse in 𝓝 0, u ∈ D := hD.mem_nhds hD₀
  have hAxisb δ (hδ : δ ∈ s) φ : b δ (transverseSlice φ 0) = strength₀ δ := by
    have he := congrArg (fun q : DiskPolynomial ℝ => q.coeff 0) (hQuadraticQA δ hδ φ)
    rw [diskTaylor_coeff_zero,diskTaylor_coeff_zero] at he
    exact he.trans (hAxisStrength δ hδ)
  have hXSlice δ (hδ : δ ∈ s) := hChart δ hδ 0 hD₀
  have hbSlice δ (hδ : δ ∈ s) := hbTube δ hδ 0 hD₀
  have hβSlice δ (hδ : δ ∈ s) := hβTube δ hδ 0 hD₀
  have hbGerm δ (hδ : δ ∈ s) φ := periodicDiskGerm_of_periodicTube hNearD (hbPer δ hδ) φ
  have hβGerm δ (hδ : δ ∈ s) φ := periodicDiskGerm_of_periodicTube hNearD (hβPer δ hδ) φ
  let referenceStrength := b 0 ∘ transverseSlice 0
  have hStrengthReg : ContDiffOn ℝ 2 referenceStrength D := by
    intro u hu
    exact (((hbTube 0 h₀ u hu 0).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp u
      (transverseInclusion.contDiff.contDiffAt.add contDiffAt_const)).contDiffWithinAt
  have hSlope : fderiv ℝ referenceStrength 0 (transverseBasis 0) = 1 := by
    have he := ((truncate_jetEq 2 (diskTaylor referenceStrength 3)).pderiv 0) 0 (by simp)
    rw [truncate_diskTaylor referenceStrength (by decide : 2 ≤ 3),
      ← diskTaylor_transversePartial_one (hStrengthReg.contDiffAt hNearD) 0,diskTaylor_coeff_zero] at he
    change fderiv ℝ referenceStrength 0 (transverseBasis 0) = _ at he
    rw [show diskTaylor referenceStrength 3 = _ from hReferenceJet] at he
    rw [he]
    change constantCoeff _ = _
    simp [uPoly,vPoly,pderiv_X]
  have hRefPitchNonzero := outwardPressure_referencePitch_ne_zero ha hD hD₀ c t B₂₀ b₃₀ hGPos
    (by simpa only [hBRef,one_mul] using hι 0 h₀)
    (by simpa only [hBRef,one_mul] using hI 0 h₀)
    (by simpa only [hBRef,one_mul] using hG 0 h₀)
    hCurrent hAxis hRefPeriod (hB 0 h₀) hStrengthRef hReferenceJet
    (hβSlice 0 h₀) (hbSlice 0 h₀) (hXSlice 0 h₀) (hInv 0 h₀) (hCurv 0 h₀)
    (fun u hu hu' φ => by simpa only [hBRef] using hTube 0 h₀ u hu hu' φ)
  have hEquiv := axisymmetricBoozerReference_equivariance_of_puncturedTube
    (B₀ := 1) (r := a/2) (F := referenceStrength) (by norm_num) (by positivity) hD hD₀ hPhysical hRefMap
    (fun u hu φ => (hChart 0 h₀ u hu φ).of_le (by norm_num)) hRefInv hRefRadius hRefPeriod
    hRefB hRefBNonzero hRefSymmetry
    (fun u hu φ => (hRefMagnitude u hu φ).symm.trans (hStrengthRef u hu φ))
    hStrengthRef hStrengthReg (hSlope.symm ▸ one_ne_zero)
    (by simpa only [hBRef,one_mul] using (hI 0 h₀).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (by simpa only [hBRef,one_mul] using (hG 0 h₀).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (by simpa only [hBRef,one_mul] using hι 0 h₀)
    hRefPitchNonzero hAxis (fun u hu hu' φ => by simpa only [hBRef] using hTube 0 h₀ u hu hu' φ)
  have hRay (δ : ℝ) (hδ : δ ∈ s) (φ : ℝ) (w : Transverse) (hw : w ≠ 0) :
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∃ χ ρ,
        BoozerEquilibriumAt (B δ) (X δ) (p δ) (b δ) (β δ) χ ρ
          (ι δ) (I δ) (G δ) (P δ) (transverseSlice φ (r • w)) (B₀ δ) 0 := by
    have hc : ContinuousWithinAt (fun r : ℝ => r • w) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    have he := hc.tendsto.eventually (by simpa only [zero_smul] using hNearD)
    filter_upwards [he,self_mem_nhdsWithin] with r hr hp
    exact hTube δ hδ _ hr (smul_ne_zero (show 0 < r from hp).ne' hw) φ
  obtain ⟨_,hGNorm,hPitch,hFlux,hCompletion,hBetaRef⟩ :=
    outwardPressure_reference_disk_completion ha hD hD₀ c t B₂₀ b₃₀
      (by simpa only [hBRef,one_mul] using hι 0 h₀)
      (by simpa only [hBRef,one_mul] using hI 0 h₀)
      (by simpa only [hBRef,one_mul] using hG 0 h₀)
      (by simpa only [hBRef,one_mul] using hP 0 h₀) hGPos hCurrent hCurrent₄ hPressure
      (hβTube 0 h₀) (hβPer 0 h₀) (hbSlice 0 h₀ 0) (hB 0 h₀ 0)
      hReferenceJet hAxis hEquiv (hChart 0 h₀) (hInv 0 h₀) (fun u hu hu' φ =>
        ⟨hStrengthRef u hu φ,by simpa only [hBRef] using hTube 0 h₀ u hu hu' φ⟩) hMean hTilt
  obtain ⟨Q,L,κ,τ,W,R,hEval,hRows⟩ :=
    physicalGeometricAmplitude_of_compactFamily hs h₀ (N := 0) ha hB₀pos hX hb hβ hK
      hXPer hbGerm hβGerm hXSlice hbSlice hβSlice hInv hCurv hB hAxisb hAxisNonzero
      hAxisReg hB₀ hι₀ hG₀ h₂ h₄ hι hI hG hRay
  have hSpeed := (physicalAngularAxisSpeed_of_compactFamily hs h₀ (N := 0) ha hB₀pos
    hXSlice hInv hCurv hB hAxisb hAxisNonzero hβSlice hbSlice hι hI hG hRay L
    (fun δ hδ φ => (hEval δ hδ φ).2.1)).2.2
  have hWConst := uniformPitch_evaluation_angleIndependent W
    (hNear.mono (fun δ hδ φ => (hEval δ hδ φ).2.2.2.2.1))
  have hb₀ : b 0 (transverseSlice 0 0) = 1 := (hAxisStrength 0 h₀).trans hbRef
  obtain ⟨hpRef,J₀,S₀,U₀,V₀,hJ,hS,hU,hV,hJ₀,hS₀,hU₀,hV₀⟩ :=
    outwardPressureAuxiliaryTargets_of_actual_reference c t a B₂₀ b₃₀ W R (ι 0) (I 0) (G 0)
      (β 0) (b 0) (by simpa only [hBRef,AddCircle.coe_zero] using (hEval 0 h₀ 0).2.2.2.2.1)
      (by simpa only [hBRef,AddCircle.coe_zero] using (hEval 0 h₀ 0).2.2.2.2.2)
      hPitch hCurrent hCurrent₄ hGNorm hb₀ hFlux hCompletion hReferenceJet (hBetaRef 0)
  have hI₀ δ (hδ : δ ∈ s) : I δ 0 = 0 := by
    have hRadial (r : ℝ) : transverseSlice 0 (r • transverseBasis 0) = radialCoordinateTrace 0 r := by
      rw [transverseSlice_coordinates]
      simp [radialCoordinateTrace,transverseBasis]
    have hBase : transverseSlice 0 0 = radialCoordinateTrace 0 0 := by simpa using hRadial 0
    have hn : (transverseBasis 0 : Transverse) ≠ 0 := by
      intro hz
      have h := congrFun hz (0 : Fin 2)
      simp [transverseBasis] at h
    have hp := hB₀pos δ hδ
    have hChart₂ := (hXSlice δ hδ 0).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
    apply axisCurrent_eq_zero_of_mhd_ray (B₀ δ) 0 0 (B₀ δ*a/2) hp (by positivity)
      (hBase ▸ hB δ hδ 0) (hBase ▸ hChart₂) (hI δ hδ).continuousOn
    filter_upwards [hRay δ hδ 0 (transverseBasis 0) hn] with r hr
    exact hRadial r ▸ hr
  have hβQA := betaDiskTaylor_toroidally_constant_near_pressure_family_of_quadratic_qa
    (N := 0) hD hD₀ ha (by simpa only [sub_zero] using hι₀.continuousAt)
    (by simpa only [sub_zero] using hPitch)
    (hNear.mono (fun δ hδ => ⟨hB₀pos δ hδ,hι δ hδ,hI δ hδ,hG δ hδ,hP δ hδ,hI₀ δ hδ⟩))
    (hNear.mono (fun δ hδ => ⟨hβTube δ hδ,hβPer δ hδ⟩))
    (hNear.mono (fun δ hδ => ⟨fun u hu φ => (hbTube δ hδ u hu φ).of_le (by norm_num),
      hbPer δ hδ,fun h => hAxisNonzero δ hδ ((hAxisStrength δ hδ).symm ▸ h),hQuadraticQA δ hδ⟩))
    (hNear.mono (fun δ hδ => hTube δ hδ))
  obtain ⟨bp,_,hBp⟩ := exists_uniformTracePolynomial_of_circle_coefficients hs h₀ 3
    (fun δ φ => diskTaylor (b δ ∘ transverseSlice φ) 3)
    (fun δ _ φ => diskTaylor_totalDegree (b δ ∘ transverseSlice φ) 3)
    (fun j _ => scalarDiskCoefficientTraces_of_compactFamily hb 3 (by decide : 3 ≤ 4) hK hbGerm hbSlice j)
  have hDiff := hNearD.mono (fun u hu φ => (hChart 0 h₀ u hu φ).differentiableAt (by norm_num))
  have hFrame δ (hδ : δ ∈ s) φ :=
    diskAxisFrenetFrame_differentiableAt (hXSlice δ hδ φ) (hInv δ hδ φ) (hCurv δ hδ φ)
  obtain ⟨hOrder,hGeo⟩ := circularPhysicalShape_of_traces hs h₀ Q L κ τ hAxis hEquiv hDiff
    hXSlice hFrame (fun δ hδ φ => ⟨(hEval δ hδ φ).1,(hEval δ hδ φ).2.1,
      (hEval δ hδ φ).2.2.1,(hEval δ hδ φ).2.2.2.1⟩) hTilt
  let f := uniformParameterAmplitudeHom (X := Angle) 0
  let q := Q.truncateShapeCubic.map f
  obtain ⟨hJ',hS',hA',hC'⟩ := hRows
  have hComp := retainedGeometricJet_of_raw_rows hOrder (f L) (f κ) (f τ) (MvPolynomial.map f W)
    (MvPolynomial.map f (R 0)) (MvPolynomial.map f (R 1)) (MvPolynomial.map f (R 2))
    (MvPolynomial.map f (R 3)) hJ' hS' hA' hC'
  have hTrunc : (Q.map f).truncateShapeCubic = q := by
    simp only [q,DiskJetData.truncateShapeCubic,DiskJetData.map,diskPolynomial_map_truncate]
  rw [hTrunc] at hComp
  have hSpeedAmp θ := uniformParameterAmplitudeHom_angleIndependent L 0 hSpeed θ
  have hModes n := diskAxis_uniformAmplitude_modes hX hs h₀ (by decide : 3 ≤ 4) hAxis hK
    hXSlice hXPer hInv hCurv (fun δ hδ φ => (hEval δ hδ φ).2.2.1)
    (fun δ hδ φ => (hEval δ hδ φ).2.2.2.1) n
  have hκ : supportedWithin m (f κ).linear := by
    intro n hn
    have h := (hModes n).1
    change fourierCoefficientCLM n (f κ).linear = ((n : ℂ)^2-1)*F n at h
    have hz : F n = 0 := (hSupported n hn).1
    rw [h,hz,mul_zero]
  have hτ : supportedWithin m (f τ).linear := by
    intro n hn
    have h := (hModes n).2
    change fourierCoefficientCLM n (f τ).linear =
      ((n : ℂ)*Complex.I)*(1-(n : ℂ)^2)*Gdisp n at h
    have hz : Gdisp n = 0 := (hSupported n hn).2
    rw [h,hz,mul_zero]
  have hd : fourierCoefficientCLM m (f κ).linear = ((x-1 : ℝ) : ℂ)*F m ∧
      fourierCoefficientCLM m (f τ).linear = ((m : ℂ)*Complex.I)*((1-x : ℝ) : ℂ)*Gdisp m := by
    simpa only [x,F,Gdisp,η,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_intCast]
      using hModes m
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx : 4 ≤ x := by dsimp only [x]; nlinarith
  have heK : ((x-1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have heT : ((m : ℂ)*Complex.I)*((1-x : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (by linarith))
  have hNonzero' : fourierCoefficientCLM m (f κ).linear ≠ 0 ∨
      fourierCoefficientCLM m (f τ).linear ≠ 0 := by
    rcases hNonzero with h|h
    · exact Or.inl (by rw [hd.1]; exact mul_ne_zero heK h)
    · exact Or.inr (by rw [hd.2]; exact mul_ne_zero heT h)
  have hbStatic (φ : ℝ) : diskTaylor (b 0 ∘ transverseSlice φ) 3 =
      diskTaylor (b 0 ∘ transverseSlice 0) 3 :=
    diskTaylor_congr_nearAxis 3 (hNearD.mono (fun u hu => hStrengthRef u hu φ))
  have hBreg : ContDiffAt ℝ 2 (fun δ => b δ (transverseSlice 0 0)) 0 :=
    hAxisReg.congr_of_eventuallyEq (hNear.mono hAxisStrength)
  exact pressure_cubicBounds_of_physicalStrengthTraces c t a m hm (F m) (Gdisp m) q (f L) (f κ) (f τ)
    hGeo W bp R hComp (fun θ => congrArg AmplitudeTwo.linear (hSpeedAmp θ))
    (fun θ => congrArg AmplitudeTwo.quadratic (hSpeedAmp θ)) hκ hτ hNonzero' hd hWConst hpRef
    J₀ S₀ U₀ V₀ ⟨hJ,hS,hU,hV⟩ hJ₀ hS₀ hU₀ hV₀
    (hNear.mono (fun δ hδ φ => (hEval δ hδ φ).2.2.2.2.2)) (hNear.mono hBp) hβQA
    (hNear.mono hQuadraticQA) hG₀ hGNorm hBreg hb₀ hbStatic hTangentQA

end

end GarrenBoozer.Pressure
