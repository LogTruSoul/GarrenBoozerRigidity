import GarrenBoozer.Generic.ActualCircularReference
import GarrenBoozer.Generic.PhysicalAxisRigidity
import GarrenBoozer.Generic.CircularChartOpen
import GarrenBoozer.Geometry.PuncturedAxisymmetricReference
import GarrenBoozer.NearAxis.BoozerProfileAngular
import GarrenBoozer.NearAxis.FiniteQABetaSelection
import GarrenBoozer.NearAxis.PeriodicDiskGerm
import GarrenBoozer.NearAxis.PhysicalAngularAxisSpeed
import GarrenBoozer.NearAxis.PhysicalGeometricAmplitude
import GarrenBoozer.Pressure.PhysicalAngularProfiles

namespace GarrenBoozer.Generic

open Geometry NearAxis Pressure MvPolynomial Matrix Set Filter MeasureTheory
open scoped Topology

noncomputable section

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
local notation "Angle" => AddCircle (2*Real.pi)
local notation "A" => AngularAmplitude (2*Real.pi)

private theorem retainedReferenceProfile_of_comparison
    {p : DiskPolynomial A} {r q : DiskPolynomial (AmplitudeTwo ℂ)} {n : ℕ}
    (h : CircularReferenceProfile p r) (hRef : JetEq n r q) :
    CircularRetainedReferenceProfile p q n := by
  unfold CircularRetainedReferenceProfile
  rw [h.reference]
  exact ⟨h,hRef⟩

/-- On the common rigidity open set, an
exact QA Boozer family has rigid first-order magnetic-axis displacement
up to the allowed axisymmetric and reparametrization freedoms.
The actual static equilibrium supplies its circular completion.
At magnetic differential resonances the prescribed beta solution is
expressed by removing the free homogeneous Fourier coefficients. -/
theorem axisDisplacement_of_exact_QA_equilibria
    (x : CircularParameters ℝ) (hU : realPoint x.coordinates ∈ circularRigidityOpen)
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {D : Set Transverse}
    {physical : Set (Vec3 ℝ)} (hs : IsOpen s) (hRef : (0 : ℝ) ∈ s)
    (hD : IsOpen D) (hD₀ : (0 : Transverse) ∈ D) (hPhysical : IsOpen physical)
    {X B : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (B₂₀ b₃₀ : ℝ) (hB₀pos : ∀ δ ∈ s, 0 < B₀ δ) (hBRef : B₀ 0 = 1)
    (hX : CompactSpatialDerivativeTraces K s 4 X)
    (hb : CompactSpatialDerivativeTraces K s 4 b) (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ θ ∈ Icc (0 : ℝ) (2*Real.pi), transverseSlice θ 0 ∈ K)
    (hXPer : ∀ δ ∈ s, ∀ u ∈ D, Function.Periodic (fun θ => X δ (transverseSlice θ u)) (2*Real.pi))
    (hβPer : ∀ δ ∈ s, ∀ u ∈ D, Function.Periodic (fun θ => β δ (transverseSlice θ u)) (2*Real.pi))
    (hXTube : ∀ δ ∈ s, ∀ u ∈ D, ∀ θ, ContDiffAt ℝ 4 (X δ) (transverseSlice θ u))
    (hbTube : ∀ δ ∈ s, ∀ u ∈ D, ∀ θ, ContDiffAt ℝ 4 (b δ) (transverseSlice θ u))
    (hβTube : ∀ δ ∈ s, ∀ u ∈ D, ∀ θ, ContDiffAt ℝ 2 (β δ) (transverseSlice θ u))
    (hInv : ∀ δ ∈ s, ∀ u ∈ D, ∀ θ, (fderiv ℝ (X δ) (transverseSlice θ u)).IsInvertible)
    (hCurv : ∀ δ ∈ s, ∀ θ, let v := deriv (curveAxisTangent (diskAxisCurve (X δ))) θ; 0 < v ⬝ᵥ v)
    (hB : ∀ δ ∈ s, ∀ θ, ContinuousAt (B δ) (X δ (transverseSlice θ 0)))
    (hAxisStrength : ∀ δ ∈ s, b δ (transverseSlice 0 0) = B₀ δ)
    (hQA : ∀ δ ∈ s, ∀ u ∈ D, ∀ θ, b δ (transverseSlice θ u) = b δ (transverseSlice 0 u))
    (hB₀ : ContDiffAt ℝ 2 B₀ 0)
    (hι₀ : ContDiffAt ℝ 2 (fun δ => ι δ 0) 0) (hG₀ : ContDiffAt ℝ 2 (fun δ => G δ 0) 0)
    (h₂ : ∀ f ∈ ({ι,I,G} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 1 (fun q => f δ (B₀ δ*q/2)) (Icc 0 r) 0) 0)
    (h₄ : ∀ f ∈ ({I,G} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 2 (fun q => f δ (B₀ δ*q/2)) (Icc 0 r) 0/2) 0)
    (hι : ∀ δ ∈ s, ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*r/2)))
    (hI : ∀ δ ∈ s, ContDiffOn ℝ 2 (I δ) (Icc 0 (B₀ δ*r/2)))
    (hG : ∀ δ ∈ s, ContDiffOn ℝ 2 (G δ) (Icc 0 (B₀ δ*r/2)))
    (hP : ∀ δ ∈ s, ContDiffOn ℝ 2 (P δ) (Icc 0 (B₀ δ*r/2)))
    (hCurrent : iteratedDerivWithin 1 (fun q : ℝ => I 0 (q/2)) (Icc 0 r) 0 = x.currentTwo)
    (hCurrent₄ : iteratedDerivWithin 2 (fun q : ℝ => I 0 (q/2)) (Icc 0 r) 0/2 = x.currentFour)
    (hPressure : iteratedDerivWithin 1 (fun q : ℝ => P 0 (q/2)) (Icc 0 r) 0 = x.pressureTwo)
    (hPressure₄ : iteratedDerivWithin 2 (fun q : ℝ => P 0 (q/2)) (Icc 0 r) 0/2 = x.pressureFour)
    (hGPos : 0 < G 0 0) (hRefPitchNonzero : ι 0 0 ≠ 0)
    (hAxis : diskAxisCurve (X 0) = circleRadial)
    (hRefMap : ∀ u ∈ D, ∀ θ : ℝ, X 0 (transverseSlice θ u) ∈ physical)
    (hRefRadius : ∀ q ∈ physical, q 0^2+q 1^2 ≠ 0)
    (hRefB : ContDiffOn ℝ 2 (B 0) physical)
    (hRefBNonzero : ∀ q ∈ physical, B 0 q ≠ 0)
    (hSymm : ToroidallyEquivariantOn (B 0) physical)
    (hRefMagnitude : ∀ u ∈ D, ∀ θ : ℝ,
      b 0 (transverseSlice θ u) = physicalMagneticStrength (B 0) (X 0 (transverseSlice θ u)))
    (hStrengthRef : diskTaylor (b 0 ∘ transverseSlice 0) 3 =
      1+(C x.eta*uPoly+
        (C (B₂₀+x.cosineTwo)*uPoly^2+C (2*x.sineTwo)*uPoly*vPoly+C (B₂₀-x.cosineTwo)*vPoly^2)+
        (C b₃₀*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3)))
    (hTube : ∀ δ ∈ s, ∀ u ∈ D, u ≠ 0 → ∀ θ : ℝ, ∃ χ ρ,
      BoozerEquilibriumAt (B δ) (X δ) (p δ) (b δ) (β δ) χ ρ
        (ι δ) (I δ) (G δ) (P δ) (transverseSlice θ u) (B₀ δ) 0)
    (hMean : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ θ : Angle, (β 0 (transverseSlice 0 (ρ • poloidalUnitDirection θ)) : ℂ)
        ∂AddCircle.haarAddCircle).re = 0)
    (hSelected : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ a : Transverse → C(Angle,ℂ),
      (∀ᶠ u : Transverse in 𝓝 (0 : Transverse), ∀ θ : ℝ,
        a u (θ : Angle) = (β δ (transverseSlice θ u) : ℂ)) →
      BetaHomogeneousModesRemoved a (ι δ 0))
    (hTilt : let γ := diskAxisCurve (X 0)
      let frame θ := ![curveAxisNormal γ θ,curveAxisBinormal γ θ,curveAxisTangent γ θ]
      let q := actualDiskJetData (physicalFrameOffsets (X 0) γ frame) 0
      (q.truncateShapeCubic.partial 0 1).coeff 0 = 0) :
    ∃ (translation angularVelocity : Vec3 ℝ) (radiusVariation : ℝ) (reparameterization : ℝ → ℝ),
      ContDiff ℝ 3 reparameterization ∧ Function.Periodic reparameterization (2*Real.pi) ∧
      ∀ θ, deriv (fun δ => diskAxisCurve (X δ) θ) 0 =
        translation+angularVelocity ⨯₃ circleRadial θ+
          radiusVariation • circleRadial θ+reparameterization θ • circleTangent θ := by
  obtain ⟨chart,hx,h₀,hDegree,hNorm⟩ := (circularRigidityOpen_mem x).1 hU
  let n := chart.degreeIndex
  have hNear : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ s := hs.mem_nhds hRef
  have hNearD : ∀ᶠ u in 𝓝 (0 : Transverse), u ∈ D := hD.mem_nhds hD₀
  have hAxisb δ (hd : δ ∈ s) θ := (hQA δ hd 0 hD₀ θ).trans (hAxisStrength δ hd)
  have hSlice δ (hd : δ ∈ s) := hXTube δ hd 0 hD₀
  have hbSlice δ (hd : δ ∈ s) θ := (hbTube δ hd 0 hD₀ θ).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hInvSlice δ (hd : δ ∈ s) := hInv δ hd 0 hD₀
  have hXGerm δ (hd : δ ∈ s) θ := periodicDiskGerm_of_periodicTube hNearD (hXPer δ hd) θ
  have hβGerm δ (hd : δ ∈ s) θ := periodicDiskGerm_of_periodicTube hNearD (hβPer δ hd) θ
  have hbPer (δ : ℝ) (hd : δ ∈ s) (u : Transverse) (hu : u ∈ D) :
      Function.Periodic (fun θ => b δ (transverseSlice θ u)) (2*Real.pi) :=
    fun θ => (hQA δ hd u hu _).trans (hQA δ hd u hu θ).symm
  have hbGerm δ (hd : δ ∈ s) θ := periodicDiskGerm_of_periodicTube hNearD (hbPer δ hd) θ
  have hRay (δ : ℝ) (hd : δ ∈ s) (θ : ℝ) (u : Transverse) (hu : u ≠ 0) :
      ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ∃ χ rad,
        BoozerEquilibriumAt (B δ) (X δ) (p δ) (b δ) (β δ) χ rad
          (ι δ) (I δ) (G δ) (P δ) (transverseSlice θ (ρ • u)) (B₀ δ) 0 := by
    have hc : ContinuousWithinAt (fun ρ : ℝ => ρ • u) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    filter_upwards [hc.tendsto.eventually (by simpa only [zero_smul] using hNearD),self_mem_nhdsWithin]
      with ρ hρ hpos
    exact hTube δ hd _ hρ (smul_ne_zero (show 0 < ρ from hpos).ne' hu) θ
  have hI₀ (δ : ℝ) (hd : δ ∈ s) : I δ 0 = 0 := by
    have he (ρ : ℝ) : transverseSlice 0 (ρ • transverseBasis 0) = radialCoordinateTrace 0 ρ := by
      rw [transverseSlice_coordinates]
      simp [radialCoordinateTrace,transverseBasis]
    have hBase : transverseSlice 0 0 = radialCoordinateTrace 0 0 := by
      simpa only [zero_smul] using he 0
    have hn : (transverseBasis 0 : Transverse) ≠ 0 := by
      intro hz
      have hw := congrFun hz (0 : Fin 2)
      simp [transverseBasis] at hw
    have hp := hB₀pos δ hd
    apply axisCurrent_eq_zero_of_mhd_ray (B₀ δ) 0 0 (B₀ δ*r/2) hp (by positivity)
      (hBase ▸ hB δ hd 0) (hBase ▸ (hSlice δ hd 0).of_le (by norm_num)) (hI δ hd).continuousOn
    filter_upwards [hRay δ hd 0 (transverseBasis 0) hn] with ρ hρ
    exact he ρ ▸ hρ
  let F := b 0 ∘ transverseSlice 0
  have hF : ContDiffOn ℝ 2 F D := by
    intro u hu
    have hF' : ContDiffAt ℝ 2 F u :=
      ((hbTube 0 hRef u hu 0).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).comp u
        (transverseInclusion.contDiff.contDiffAt.add contDiffAt_const)
    exact hF'.contDiffWithinAt
  have hSlope : fderiv ℝ F 0 (transverseBasis 0) = x.eta := by
    have he := ((truncate_jetEq 2 (diskTaylor F 3)).pderiv 0) 0 (by simp)
    rw [truncate_diskTaylor F (by decide : 2 ≤ 3),
      ← diskTaylor_transversePartial_one (hF.contDiffAt hNearD) 0,diskTaylor_coeff_zero] at he
    change fderiv ℝ F 0 (transverseBasis 0) = _ at he
    rw [show diskTaylor F 3 = _ from hStrengthRef] at he
    rw [he]
    change constantCoeff _ = _
    simp [uPoly,vPoly,pderiv_X,map_mul]
  have hiRef : ContDiffOn ℝ 1 (ι 0) (Icc 0 (r/2)) := by simpa only [hBRef,one_mul] using hι 0 hRef
  have hIRef : ContDiffOn ℝ 2 (I 0) (Icc 0 (r/2)) := by simpa only [hBRef,one_mul] using hI 0 hRef
  have hGRef : ContDiffOn ℝ 2 (G 0) (Icc 0 (r/2)) := by simpa only [hBRef,one_mul] using hG 0 hRef
  have hPRef : ContDiffOn ℝ 2 (P 0) (Icc 0 (r/2)) := by simpa only [hBRef,one_mul] using hP 0 hRef
  have hEquiv := axisymmetricBoozerReference_equivariance_of_puncturedTube
    (B₀ := 1) (r := r/2) (F := F) (by norm_num) (by positivity) hD hD₀ hPhysical hRefMap
    (fun u hu θ => (hXTube 0 hRef u hu θ).of_le (by norm_num)) (hInv 0 hRef) hRefRadius
    (hXPer 0 hRef) hRefB hRefBNonzero hSymm
    (fun u hu θ => (hRefMagnitude u hu θ).symm.trans (hQA 0 hRef u hu θ))
    (hQA 0 hRef) hF (hSlope.symm ▸ (x.regular_pivots hx).1)
    (hIRef.of_le (by norm_num)) (hGRef.of_le (by norm_num)) hiRef hRefPitchNonzero hAxis
    (fun u hu hnu θ => by simpa only [hBRef] using hTube 0 hRef u hu hnu θ)
  obtain ⟨hG0,hw,hComplete,hG₂,_,hBetaRef⟩ :=
    circularCompletion_of_actual_reference hr hD hD₀ x hx B₂₀ b₃₀ hiRef hIRef hGRef hPRef hGPos
      hCurrent hCurrent₄ hPressure hPressure₄ (hβTube 0 hRef) (hβPer 0 hRef)
      (hbSlice 0 hRef 0) (hB 0 hRef 0) hStrengthRef hAxis hSymm hRefMap hEquiv
      (hXTube 0 hRef) (hInvSlice 0 hRef)
      (fun u hu hnu θ => ⟨hQA 0 hRef u hu θ,by simpa only [hBRef] using hTube 0 hRef u hu hnu θ⟩)
      hMean hTilt
  obtain ⟨Q,L,κ,τ,W,R,hEval,hRows⟩ := physicalGeometricAmplitude_of_compactFamily hs hRef
    (N := 0) hr hB₀pos hX hb hβ hK hXGerm hbGerm hβGerm hSlice hbSlice
    (fun δ hd => hβTube δ hd 0 hD₀) hInvSlice hCurv hB hAxisb (fun δ hd => (hB₀pos δ hd).ne')
    hB₀ hB₀ hι₀ hG₀ h₂ h₄ hι hI hG hRay
  have hStrConst (δ : ℝ) (hd : δ ∈ s) (θ : ℝ) (k : ℕ) :
      diskTaylor (b δ ∘ transverseSlice θ) k = diskTaylor (b δ ∘ transverseSlice 0) k :=
    diskTaylor_congr_nearAxis k (hNearD.mono (fun u hu => hQA δ hd u hu θ))
  have hβConst : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ θ : ℝ,
      diskTaylor (β δ ∘ transverseSlice θ) 2 = diskTaylor (β δ ∘ transverseSlice 0) 2 := by
    filter_upwards [hNear,hSelected] with δ hd hsel θ
    exact betaDiskTaylor_toroidally_constant_of_selected_modes_and_quadratic_qa hD hD₀ (hB₀pos δ hd) hr
      (N := 0) (fun a ha => by simpa only [sub_zero] using hsel a ha)
      (hι δ hd) (hI δ hd) (hG δ hd) (hP δ hd) (hI₀ δ hd) (hβTube δ hd) (hβPer δ hd)
      (fun u hu φ => (hbTube δ hd u hu φ).of_le (by norm_num))
      (hbPer δ hd) (hAxisStrength δ hd ▸ (hB₀pos δ hd).ne')
      (fun φ => hStrConst δ hd φ 2) (hTube δ hd) θ 0
  have hbConst := hNear.mono (fun δ hd θ => hStrConst δ hd θ 3)
  have hSpeed := (physicalAngularAxisSpeed_of_compactFamily hs hRef (N := 0) hr hB₀pos hSlice
    hInvSlice hCurv hB hAxisb (fun δ hd => (hB₀pos δ hd).ne') (fun δ hd => hβTube δ hd 0 hD₀)
    hbSlice hι hI hG hRay L (fun δ hd θ => (hEval δ hd θ).2.1)).2.2
  have hWConst := uniformPitch_evaluation_angleIndependent W
    (hNear.mono (fun δ hd θ => (hEval δ hd θ).2.2.2.2.1))
  have hREval := hNear.mono (fun δ hd θ => (hEval δ hd θ).2.2.2.2.2)
  have hRConst := uniformGeometricTargets_evaluation_angleIndependent R hREval hβConst hbConst
  have hPhysicalR := physicalAngularTargets_of_constant_jets r R hREval hβConst hbConst
  let f₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (fun q : ℝ => f (q/2)) (Icc 0 r) 0
  let f₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (fun q : ℝ => f (q/2)) (Icc 0 r) 0/2
  let y₀ : CircularCompletion ℝ := ⟨B₂₀,b₃₀,f₂ (ι 0)⟩
  let y := solveCircularCompletion x
  change y₀ = y at hComplete
  let rRef := boozerGeometricTargetsTaylor (ι 0) (I 0) (G 0) (β 0) (b 0) (B₀ 0) 0 r
  let pRef := circularTargets x y (RingHom.id ℝ)
  let T := pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0
  let S := diskTaylor (b 0 ∘ transverseSlice 0) 3
  have hRMatch : JetEq 3 (rRef 0) pRef.jacobian ∧ JetEq 3 (rRef 1) pRef.metric ∧
      JetEq 3 (rRef 2) pRef.covariantU ∧ JetEq 3 (rRef 3) pRef.covariantV := by
    have hCalc := (boozerTargetsFromRadialCoefficients_actual (ι 0) (I 0) (G 0) (β 0) (b 0) 1 0 r).symm
    simp only [one_mul,Function.comp_def] at hCalc
    change _ = boozerTargetsFromRadialCoefficients 1 (ι 0 0) y₀.shear (f₂ (I 0)) (f₄ (I 0))
      (G 0 0) (f₂ (G 0)) (f₄ (G 0)) (b 0 (transverseSlice 0 0))⁻¹
        (diskTaylor (β 0 ∘ transverseSlice 0) 2) S at hCalc
    have hb0 := (hAxisStrength 0 hRef).trans hBRef
    change f₂ (I 0) = x.currentTwo at hCurrent
    change f₄ (I 0) = x.currentFour at hCurrent₄
    rw [hw,hCurrent,hCurrent₄,hG0,hb0,inv_one,show _ = T from hBetaRef 0] at hCalc
    obtain ⟨hJ,hS,hA,hC⟩ := circularTargets_match_normalized_physical x y₀ (f₂ (G 0)) (f₄ (G 0)) hG₂
    have he : rRef = boozerTargetsFromRadialCoefficients 1 x.w y₀.shear x.currentTwo
        x.currentFour 1 (f₂ (G 0)) (f₄ (G 0)) 1 T S := by
      simpa only [rRef,hBRef] using hCalc
    rw [he]
    have hSActual : S = _ := hStrengthRef
    rw [hSActual]
    dsimp only [pRef]
    rw [← hComplete]
    exact ⟨hJ,hS,hA,hC⟩
  let f := uniformParameterAmplitudeHom (X := Angle) 0
  let e := AmplitudeTwo.scalar.comp Complex.ofRealHom
  let pAngular := circularTargets x y e
  have hpMap : pRef.map e = pAngular := by
    rw [show pRef = circularTargets x y (RingHom.id ℝ) from rfl,circularTargets_map,RingHom.comp_id]
  have hPitch : boozerPitchTaylor (ι 0) (B₀ 0) 0 r = pRef.pitch := by
    rw [hBRef]
    change _ = (circularTargets x y (RingHom.id ℝ)).pitch
    rw [← hComplete]
    simp [boozerPitchTaylor,circularTargets,y₀,f₂,hw,radiusSquaredPolynomial]
  have hPitchProfile : CircularReferenceProfile (MvPolynomial.map f W) pAngular.pitch := by
    apply circularReferenceProfile_of_uniform_trace W _ hWConst
    have hW₀ := (hEval 0 hRef 0).2.2.2.2.1
    rw [AddCircle.coe_zero] at hW₀
    rw [← MvPolynomial.map_map,hW₀,hPitch,MvPolynomial.map_map]
    exact congrArg CircularTargets.pitch hpMap
  let g : RetainedGeometricJet A := ⟨Q.truncateShapeCubic.map f,f L,f κ,f τ,MvPolynomial.map f W,
    MvPolynomial.map f (R 2),MvPolynomial.map f (R 3),MvPolynomial.map f (R 1),MvPolynomial.map f (R 0)⟩
  have hProfiles : CircularAngularReferenceProfiles x y g := by
    refine ⟨hPitchProfile,?_,?_,?_,?_⟩
    · apply retainedReferenceProfile_of_comparison (hPhysicalR 0)
      exact (congrArg CircularTargets.jacobian hpMap) ▸
        (fun j hj => (hRMatch.1.map e) j (by omega) : JetEq 2 _ _)
    · exact retainedReferenceProfile_of_comparison (hPhysicalR 1)
        ((congrArg CircularTargets.metric hpMap) ▸ hRMatch.2.1.map e)
    · exact retainedReferenceProfile_of_comparison (hPhysicalR 2)
        ((congrArg CircularTargets.covariantU hpMap) ▸ hRMatch.2.2.1.map e)
    · exact retainedReferenceProfile_of_comparison (hPhysicalR 3)
        ((congrArg CircularTargets.covariantV hpMap) ▸ hRMatch.2.2.2.map e)
  have hDiff : ∀ᶠ u : Transverse in 𝓝 0, ∀ θ : ℝ,
      DifferentiableAt ℝ (X 0) (transverseSlice θ u) :=
    hNearD.mono (fun u hu θ => (hXTube 0 hRef u hu θ).differentiableAt (by norm_num))
  obtain ⟨hOrder,hGeo⟩ := circularPhysicalShape_of_traces hs hRef Q L κ τ hAxis hEquiv hDiff hSlice
    (fun δ hd θ => diskAxisFrenetFrame_differentiableAt (hSlice δ hd θ) (hInvSlice δ hd θ) (hCurv δ hd θ))
    (fun δ hd θ => ⟨(hEval δ hd θ).1,(hEval δ hd θ).2.1,(hEval δ hd θ).2.2.1,
      (hEval δ hd θ).2.2.2.1⟩) hTilt
  have hg : g.Compatible := by
    have hTrunc : (Q.map f).truncateShapeCubic = g.data := by
      simp only [g,DiskJetData.map,DiskJetData.truncateShapeCubic,diskPolynomial_map_truncate]
    change (⟨g.data,f L,f κ,f τ,MvPolynomial.map f W,MvPolynomial.map f (R 2),MvPolynomial.map f (R 3),
      MvPolynomial.map f (R 1),MvPolynomial.map f (R 0)⟩ : RetainedGeometricJet A).Compatible
    rw [← hTrunc]
    exact retainedGeometricJet_of_raw_rows hOrder _ _ _ _ _ _ _ _ hRows.1 hRows.2.1 hRows.2.2.1 hRows.2.2.2
  have hBack : g.CoefficientsIn (constantBackgroundAmplitudes (2*Real.pi)) :=
    ⟨hGeo.shapeBackground,hGeo.derivativeBackground,
      fun θ => (hGeo.speedBackground θ).trans (hGeo.speedBackground 0).symm,
      fun θ => (hGeo.curvatureBackground θ).trans (hGeo.curvatureBackground 0).symm,
      fun θ => (hGeo.torsionBackground θ).trans (hGeo.torsionBackground 0).symm,
      circularProfile_background_of_uniform_evaluations W hWConst,
      circularProfile_background_of_uniform_evaluations (R 2) (hRConst 2),
      circularProfile_background_of_uniform_evaluations (R 3) (hRConst 3),
      circularProfile_background_of_uniform_evaluations (R 1) (hRConst 1),
      circularProfile_background_of_uniform_evaluations (R 0) (hRConst 0)⟩
  exact chart.physicalAxisDisplacement_of_compactFamily x y hx n hDegree h₀ hNorm hs hRef
    (hX.of_le (by decide)) hK (fun δ hd θ => (hSlice δ hd θ).of_le (by norm_num))
    hXGerm hInvSlice hCurv hAxis κ τ (fun δ hd θ => ⟨(hEval δ hd θ).2.2.1,(hEval δ hd θ).2.2.2.1⟩)
    g hg hBack hGeo rfl rfl
    (fun θ => congrArg AmplitudeTwo.linear (uniformParameterAmplitudeHom_angleIndependent L 0 hSpeed θ))
    (fun θ => congrArg AmplitudeTwo.quadratic (uniformParameterAmplitudeHom_angleIndependent L 0 hSpeed θ))
    hProfiles

end
end GarrenBoozer.Generic
