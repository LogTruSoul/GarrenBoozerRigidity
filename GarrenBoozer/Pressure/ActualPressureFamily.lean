import GarrenBoozer.Pressure.ActualCircularReference
import GarrenBoozer.Pressure.ActualReferenceTargets
import GarrenBoozer.Pressure.ReferencePitchNonzero
import GarrenBoozer.Pressure.AngularJetOfPhysicalTraces
import GarrenBoozer.Pressure.AngularMixedRigidity
import GarrenBoozer.Geometry.CircularAxisFourier
import GarrenBoozer.Geometry.PuncturedAxisymmetricReference
import GarrenBoozer.NearAxis.BoozerProfileAngular
import GarrenBoozer.NearAxis.PeriodicDiskGerm
import GarrenBoozer.NearAxis.PhysicalAngularAxisSpeed
import GarrenBoozer.NearAxis.PhysicalGeometricAmplitude

namespace GarrenBoozer.Pressure

open Geometry NearAxis Generic MvPolynomial Set Filter Matrix MeasureTheory
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

local notation "Angle" => AddCircle (2*Real.pi)

set_option synthInstance.maxHeartbeats 60000 in
/-- First-order displacement rigidity for exact pressure-family
Boozer disks with a physically axisymmetric circular reference.
The reference pressure and current are specified before its background
completion. Physical axisymmetry determines the reference chart rotation. -/
theorem outwardPressure_axisDisplacement_of_exact_QA_family
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ}
    {D : Set Transverse} {physical : Set (Vec3 ℝ)} (hs : IsOpen s) (h₀ : (0 : ℝ) ∈ s)
    (hD : IsOpen D) (hD₀ : (0 : Transverse) ∈ D) (hPhysical : IsOpen physical)
    {X B : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ strength₀ : ℝ → ℝ} {a : ℝ}
    (c t B₂₀ b₃₀ : ℝ) (ha : 0 < a) (hB₀pos : ∀ δ ∈ s, 0 < B₀ δ)
    (hBRef : B₀ 0 = 1) (hbRef : strength₀ 0 = 1) (hGPos : 0 < G 0 0)
    (hX : CompactSpatialDerivativeTraces K s 4 X)
    (hb : CompactSpatialDerivativeTraces K s 4 b)
    (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ φ ∈ Icc (0 : ℝ) (2*Real.pi), transverseSlice φ 0 ∈ K)
    (hXPer : ∀ δ ∈ s, ∀ φ : ℝ,
      (fun z => X δ ((2*Real.pi) • basisPhi + z)) =ᶠ[𝓝 (transverseSlice φ 0)] X δ)
    (hbPer : ∀ δ ∈ s, ∀ φ : ℝ,
      (fun z => b δ ((2*Real.pi) • basisPhi + z)) =ᶠ[𝓝 (transverseSlice φ 0)] b δ)
    (hβPer : ∀ δ ∈ s, ∀ u ∈ D,
      Function.Periodic (fun φ => β δ (transverseSlice φ u)) (2*Real.pi))
    (hChart : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ, ContDiffAt ℝ 4 (X δ) (transverseSlice φ u))
    (hbSlice : ∀ δ ∈ s, ∀ φ, ContDiffAt ℝ 3 (b δ) (transverseSlice φ 0))
    (hβTube : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ, ContDiffAt ℝ 2 (β δ) (transverseSlice φ u))
    (hInv : ∀ δ ∈ s, ∀ φ, (fderiv ℝ (X δ) (transverseSlice φ 0)).IsInvertible)
    (hCurv : ∀ δ ∈ s, ∀ φ, let v := deriv (curveAxisTangent (diskAxisCurve (X δ))) φ; 0 < v ⬝ᵥ v)
    (hB : ∀ δ ∈ s, ∀ φ, ContinuousAt (B δ) (X δ (transverseSlice φ 0)))
    (hStrength : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ : ℝ, b δ (transverseSlice φ u) = b δ (transverseSlice 0 u))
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
    (hPRef : ContDiffOn ℝ 2 (P 0) (Icc 0 (a/2)))
    (hCurrent : iteratedDerivWithin 1 (fun q : ℝ => I 0 (q/2)) (Icc 0 a) 0 = 1/3)
    (hCurrent₄ : iteratedDerivWithin 2 (fun q : ℝ => I 0 (q/2)) (Icc 0 a) 0/2 = 0)
    (hPressure : iteratedDerivWithin 1 (fun q : ℝ => P 0 (q/2)) (Icc 0 a) 0 = -1/7)
    (hStrengthRef : diskTaylor (b 0 ∘ transverseSlice 0) 3 =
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
    ∃ (translation angularVelocity : Vec3 ℝ) (radiusVariation : ℝ) (reparameterization : ℝ → ℝ),
      ContDiff ℝ 3 reparameterization ∧ Function.Periodic reparameterization (2 * Real.pi) ∧
      ∀ φ, deriv (fun δ => diskAxisCurve (X δ) φ) 0 = translation + angularVelocity ⨯₃ circleRadial φ +
        radiusVariation • circleRadial φ + reparameterization φ • circleTangent φ := by
  have hNear : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ s := hs.mem_nhds h₀
  have hNearD : ∀ᶠ u in 𝓝 (0 : Transverse), u ∈ D := hD.mem_nhds hD₀
  have hAxisb δ (hδ : δ ∈ s) φ :=
    (hStrength δ hδ 0 hD₀ φ).trans (hAxisStrength δ hδ)
  have hXSlice δ (hδ : δ ∈ s) := hChart δ hδ 0 hD₀
  have hβSlice δ (hδ : δ ∈ s) := hβTube δ hδ 0 hD₀
  let F := b 0 ∘ transverseSlice 0
  have hF : ContDiffOn ℝ 2 F D := by
    intro u hu
    let magneticF := fun w => physicalMagneticStrength (B 0) (X 0 (transverseSlice 0 w))
    have hx : ContDiffAt ℝ 2 (fun w => X 0 (transverseSlice 0 w)) u :=
      ((hChart 0 h₀ u hu 0).of_le (by norm_num)).comp u
        (transverseInclusion.contDiff.contDiffAt.add contDiffAt_const)
    have hb' := physicalMagneticStrength_contDiffAt
      (hRefB.contDiffAt (hPhysical.mem_nhds (hRefMap u hu 0))) (hRefBNonzero _ (hRefMap u hu 0))
    have hMag : ContDiffAt ℝ 2 magneticF u :=
      ContDiffAt.fun_comp (g := physicalMagneticStrength (B 0))
        (f := fun w => X 0 (transverseSlice 0 w)) u hb' hx
    have hNearU : ∀ᶠ w : Transverse in 𝓝 u, w ∈ D := hD.mem_nhds hu
    have hEq : F =ᶠ[𝓝 u] magneticF := hNearU.mono (fun w hw => hRefMagnitude w hw 0)
    exact (hMag.congr_of_eventuallyEq hEq).contDiffWithinAt
  have hSlope : fderiv ℝ F 0 (transverseBasis 0) = 1 := by
    have he := ((truncate_jetEq 2 (diskTaylor F 3)).pderiv 0) 0 (by simp)
    rw [truncate_diskTaylor F (by decide : 2 ≤ 3),
      ← diskTaylor_transversePartial_one (hF.contDiffAt hNearD) 0,diskTaylor_coeff_zero] at he
    change fderiv ℝ F 0 (transverseBasis 0) = _ at he
    rw [show diskTaylor F 3 = _ from hStrengthRef] at he
    rw [he]
    change constantCoeff _ = _
    simp [uPoly,vPoly,pderiv_X]
  have hRefPitchNonzero := outwardPressure_referencePitch_ne_zero ha hD hD₀ c t B₂₀ b₃₀ hGPos
    (by simpa only [hBRef,one_mul] using hι 0 h₀)
    (by simpa only [hBRef,one_mul] using hI 0 h₀)
    (by simpa only [hBRef,one_mul] using hG 0 h₀)
    hCurrent hAxis hRefPeriod (hB 0 h₀) (hStrength 0 h₀) hStrengthRef
    (hβSlice 0 h₀) (hbSlice 0 h₀) (hXSlice 0 h₀) (hInv 0 h₀) (hCurv 0 h₀)
    (fun u hu hu' φ => by simpa only [hBRef] using hTube 0 h₀ u hu hu' φ)
  have hEquiv := axisymmetricBoozerReference_equivariance_of_puncturedTube
    (B₀ := 1) (r := a/2) (F := F) (by norm_num) (by positivity) hD hD₀ hPhysical hRefMap
    (fun u hu φ => (hChart 0 h₀ u hu φ).of_le (by norm_num)) hRefInv hRefRadius hRefPeriod
    hRefB hRefBNonzero hRefSymmetry
    (fun u hu φ => (hRefMagnitude u hu φ).symm.trans (hStrength 0 h₀ u hu φ))
    (hStrength 0 h₀) hF (hSlope.symm ▸ one_ne_zero)
    (by simpa only [hBRef,one_mul] using (hI 0 h₀).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (by simpa only [hBRef,one_mul] using (hG 0 h₀).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (by simpa only [hBRef,one_mul] using hι 0 h₀)
    hRefPitchNonzero hAxis (fun u hu hu' φ => by simpa only [hBRef] using hTube 0 h₀ u hu hu' φ)
  have hβGerm (δ : ℝ) (hδ : δ ∈ s) (φ : ℝ) :
      (fun z => β δ ((2*Real.pi) • basisPhi + z)) =ᶠ[𝓝 (transverseSlice φ 0)] β δ :=
    periodicDiskGerm_of_periodicTube hNearD (hβPer δ hδ) φ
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
      hPRef hGPos hCurrent hCurrent₄ hPressure (hβTube 0 h₀) (hβPer 0 h₀)
      (hbSlice 0 h₀ 0) (hB 0 h₀ 0) hStrengthRef hAxis hEquiv (hChart 0 h₀)
      (hInv 0 h₀) (fun u hu hu' φ => ⟨hStrength 0 h₀ u hu φ,
        by simpa only [hBRef] using hTube 0 h₀ u hu hu' φ⟩) hMean hTilt
  obtain ⟨Q,L,κ,τ,W,R,hEval,hRows⟩ :=
    physicalGeometricAmplitude_of_compactFamily hs h₀ (N := 0) ha hB₀pos hX hb hβ hK
      hXPer hbPer hβGerm hXSlice hbSlice hβSlice hInv hCurv hB hAxisb hAxisNonzero
      hAxisReg hB₀ hι₀ hG₀ h₂ h₄ hι hI hG hRay
  have hSpeed := (physicalAngularAxisSpeed_of_compactFamily hs h₀ (N := 0) ha hB₀pos
    hXSlice hInv hCurv hB hAxisb hAxisNonzero hβSlice hbSlice hι hI hG hRay L
    (fun δ hd φ => (hEval δ hd φ).2.1)).2.2
  have hWConst := uniformPitch_evaluation_angleIndependent W
    (hNear.mono (fun δ hd φ => (hEval δ hd φ).2.2.2.2.1))
  have hRConst (j : Fin 4) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ θ : Angle,
      MvPolynomial.map (parameterTraceEvaluation (X := Angle) 0 δ θ) (R j) =
        MvPolynomial.map (parameterTraceEvaluation (X := Angle) 0 δ 0) (R j) := by
    have hn := beta_nonresonant_near_circular_pressure (w := fun δ => ι δ 0)
      hι₀.continuousAt hPitch
    filter_upwards [hNear,hn] with δ hd hnδ θ
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [show (0 : Angle) = ((0 : ℝ) : Angle) from rfl,
      (hEval δ hd φ).2.2.2.2.2 j,(hEval δ hd 0).2.2.2.2.2 j]
    rw [boozerGeometricTargetsTaylor_toroidally_constant a
      (hB₀pos δ hd) ha hD hD₀ (hι δ hd) (by simpa only [sub_zero] using hnδ.1)
      (by simpa only [sub_zero] using hnδ.2) (hβTube δ hd) (hβPer δ hd)
      (hStrength δ hd) (hTube δ hd) φ 0]
  have hb₀ : b 0 (transverseSlice 0 0) = 1 := (hAxisStrength 0 h₀).trans hbRef
  obtain ⟨hPitchRef,J₀,S₀,U₀,V₀,hJ,hS,hU,hV,hJ₀,hS₀,hU₀,hV₀⟩ :=
    outwardPressureAuxiliaryTargets_of_actual_reference c t a B₂₀ b₃₀ W R (ι 0) (I 0) (G 0)
      (β 0) (b 0) (by simpa only [hBRef,AddCircle.coe_zero] using (hEval 0 h₀ 0).2.2.2.2.1)
      (by simpa only [hBRef,AddCircle.coe_zero] using (hEval 0 h₀ 0).2.2.2.2.2)
      hPitch hCurrent hCurrent₄ hGNorm hb₀ hFlux hCompletion hStrengthRef (hBetaRef 0)
  have hDiff : ∀ᶠ u : Transverse in 𝓝 0, ∀ φ : ℝ,
      DifferentiableAt ℝ (X 0) (transverseSlice φ u) :=
    hNearD.mono (fun u hu φ => (hChart 0 h₀ u hu φ).differentiableAt (by norm_num))
  obtain ⟨q,_,hk,ht⟩ := circularPressureAngularJet_of_physicalTraces c t hs h₀ Q L κ τ W R
    hAxis hEquiv hDiff hXSlice
    (fun δ hd φ => diskAxisFrenetFrame_differentiableAt (hXSlice δ hd φ) (hInv δ hd φ) (hCurv δ hd φ))
    (fun δ hd φ => ⟨(hEval δ hd φ).1,(hEval δ hd φ).2.1,
      (hEval δ hd φ).2.2.1,(hEval δ hd φ).2.2.2.1⟩)
    hSpeed hWConst hRConst hPitchRef J₀ S₀ U₀ V₀ ⟨hJ,hS,hU,hV⟩ hJ₀ hS₀ hU₀ hV₀ hTilt hRows
  have hTrace (φ : ℝ) : CompactSpatialDerivativeTracesAt 3 (fun δ => diskAxisCurve (X δ)) 0 φ :=
    compactDiskAxisTraces_of_periodicFamily (hX.of_le (by decide : 3 ≤ 4)) hs h₀ φ hK
      (fun δ hd θ => (hXSlice δ hd θ).of_le (by norm_num)) hXPer
  have hRegular (φ : ℝ) : ∀ᶠ δ in 𝓝 (0 : ℝ),
      0 < deriv (diskAxisCurve (X δ)) φ ⬝ᵥ deriv (diskAxisCurve (X δ)) φ ∧
        0 < deriv (curveAxisTangent (diskAxisCurve (X δ))) φ ⬝ᵥ
          deriv (curveAxisTangent (diskAxisCurve (X δ))) φ :=
    hNear.mono (fun δ hd =>
      ⟨diskAxisCurve_positiveSpeed ((hXSlice δ hd φ).differentiableAt (by norm_num)) (hInv δ hd φ),
        hCurv δ hd φ⟩)
  have hPeriod : ∀ᶠ δ in 𝓝 (0 : ℝ), Function.Periodic (diskAxisCurve (X δ)) (2*Real.pi) := by
    refine hNear.mono (fun δ hd φ => ?_)
    have he := (hXPer δ hd φ).eq_of_nhds
    change X δ ((2*Real.pi) • basisPhi + transverseSlice φ 0) = X δ (transverseSlice φ 0) at he
    have heq : (2*Real.pi) • basisPhi + transverseSlice φ 0 =
        transverseSlice (φ+2*Real.pi) 0 := by
      simp only [transverseSlice,map_zero,zero_add,add_smul,add_comm (φ • basisPhi)]
    rw [heq] at he
    exact he
  apply curveAxis_displacement_rigid_decomposition_of_modes hAxis hTrace hRegular hPeriod κ.property τ.property
    (hNear.mono (fun δ hd φ => (hEval δ hd φ).2.2.1))
    (hNear.mono (fun δ hd φ => (hEval δ hd φ).2.2.2.1))
  intro m hm
  have he := q.mixed_rigidity m hm
  rw [hk,ht] at he
  exact he

end

end GarrenBoozer.Pressure
