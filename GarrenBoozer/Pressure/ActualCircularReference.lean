import GarrenBoozer.Pressure.PhysicalCircularCompletion
import GarrenBoozer.Pressure.PhysicalPressureBeta
import GarrenBoozer.Geometry.StaticCircularPhysicalJet
import GarrenBoozer.NearAxis.BoozerProfileAxis

namespace GarrenBoozer.Pressure

open Geometry NearAxis Generic MvPolynomial Set Filter Matrix MeasureTheory
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

/-- The normalized outward-pressure reference constants of a true
static circular MHD disk, including the axis pitch and radial covector.
The free mean and pure radial cubic coefficients are the measured
Taylor coefficients before solving the compatibility equations. -/
theorem outwardPressure_reference_disk_completion
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {s : Set Transverse} {r : ℝ} (hr : 0 < r) (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s)
    (c t B₂₀ b₃₀ : ℝ)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (r/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (r/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (r/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (r/2)))
    (hGPos : 0 < G 0)
    (hCurrent : iteratedDerivWithin 1 (fun q : ℝ => I (q/2)) (Icc 0 r) 0 = 1/3)
    (hCurrent₄ : iteratedDerivWithin 2 (fun q : ℝ => I (q/2)) (Icc 0 r) 0 / 2 = 0)
    (hPressure : iteratedDerivWithin 1 (fun q : ℝ => P (q/2)) (Icc 0 r) 0 = -1/7)
    (hβ : ∀ u ∈ s, ∀ θ, ContDiffAt ℝ 2 β (transverseSlice θ u))
    (hPer : ∀ u ∈ s, Function.Periodic (fun θ => β (transverseSlice θ u)) (2*Real.pi))
    (hb : ContDiffAt ℝ 3 b (transverseSlice 0 0))
    (hB : ContinuousAt B (chart (transverseSlice 0 0)))
    (hStrength : diskTaylor (b ∘ transverseSlice 0) 3 =
      1+C 1*uPoly+(C (B₂₀+c)*uPoly^2+C (B₂₀-c)*vPoly^2)+
        (C b₃₀*uPoly^3+C t*uPoly*vPoly^2))
    (hAxis : diskAxisCurve chart = circleRadial)
    (hEquiv : ∀ᶠ w : Transverse in 𝓝 0, ∀ θ : ℝ,
      chart (transverseSlice θ w) = toroidalRotation θ (chart (transverseSlice 0 w)))
    (hChart : ∀ w ∈ s, ∀ θ, ContDiffAt ℝ 4 chart (transverseSlice θ w))
    (hInv : ∀ θ, (fderiv ℝ chart (transverseSlice θ 0)).IsInvertible)
    (hTube : ∀ u ∈ s, u ≠ 0 → ∀ θ : ℝ, b (transverseSlice θ u) = b (transverseSlice 0 u) ∧
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice θ u) 1 0)
    (hMean : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      (∫ θ : AddCircle (2*Real.pi), (β (transverseSlice 0 (u • poloidalUnitDirection θ)) : ℂ)
        ∂AddCircle.haarAddCircle).re = 0)
    (hTilt : let axis := diskAxisCurve chart
      let frame θ := ![curveAxisNormal axis θ,curveAxisBinormal axis θ,curveAxisTangent axis θ]
      let q := actualDiskJetData (physicalFrameOffsets chart axis frame) 0
      (q.truncateShapeCubic.partial 0 1).coeff 0 = 0) :
    I 0 = 0 ∧ G 0 = 1 ∧ ι 0 = 1/3 ∧
    iteratedDerivWithin 1 (fun q : ℝ => G (q/2)) (Icc 0 r) 0+(1/3)*(1/3) = 1/7 ∧
    (⟨B₂₀,b₃₀,iteratedDerivWithin 1 (fun q : ℝ => ι (q/2)) (Icc 0 r) 0⟩ :
      Generic.CircularCompletion ℝ) = outwardPressureCompletion c t ∧
    ∀ θ : ℝ, diskTaylor (β ∘ transverseSlice θ) 2 =
      pressureBetaParticular 1 c 0 (-1/7) (1/3) 0 0 := by
  let axis := diskAxisCurve chart
  let frame θ := ![curveAxisNormal axis θ,curveAxisBinormal axis θ,curveAxisTangent axis θ]
  let q := actualDiskJetData (physicalFrameOffsets chart axis frame) 0
  let q₃ := q.truncateShapeCubic
  let f₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (fun u : ℝ => f (u/2)) (Icc 0 r) 0
  let f₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (fun u : ℝ => f (u/2)) (Icc 0 r) 0/2
  let shear := f₂ ι
  let bJet := diskTaylor (b ∘ transverseSlice 0) 3
  let βJet := diskTaylor (β ∘ transverseSlice 0) 2
  let W := boozerPitchTaylor ι 1 0 r
  let R := boozerGeometricTargetsTaylor ι I G β b 1 0 r
  let U : DiskPolynomial ℝ := uPoly
  let V : DiskPolynomial ℝ := vPoly
  let Q := C (B₂₀+c)*U^2+C (B₂₀-c)*V^2
  let H := C b₃₀*U^3+C t*U*V^2
  have hu : U.IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : V.IsHomogeneous 1 := isHomogeneous_X _ _
  have hQ : VanishesBelow 2 Q :=
    vanishesBelow_of_homogeneous (((hu.pow 2).C_mul (B₂₀+c)).add ((hv.pow 2).C_mul (B₂₀-c)))
  have hH : VanishesBelow 3 H :=
    vanishesBelow_of_homogeneous (((hu.pow 3).C_mul b₃₀).add ((hu.C_mul t).mul (hv.pow 2)))
  have hbJet : bJet = 1+U+Q+H := by simpa [bJet,U,V,Q,H] using hStrength
  have hb₀ : b (transverseSlice 0 0) = 1 := by
    have he := congrArg (constantCoeff : DiskPolynomial ℝ →+* ℝ) hbJet
    change bJet.coeff 0 = _ at he
    rw [show bJet.coeff 0 = b (transverseSlice 0 0) from diskTaylor_coeff_zero _ _] at he
    rw [map_add,map_add,map_add,map_one,show constantCoeff U = 0 from
        (vanishesBelow_of_homogeneous hu) 0 (by simp),
      show constantCoeff Q = 0 from hQ 0 (by simp),show constantCoeff H = 0 from hH 0 (by simp)] at he
    simpa using he
  have hbFirst : JetEq 1 bJet (1+C 1*uPoly) := by
    rw [hbJet]
    intro j hj
    simp [U,(hQ j (by omega)),(hH j (by omega))]
  have hb₂ : diskTaylor (b ∘ transverseSlice 0) 2 =
      1+C 1*uPoly+(C (B₂₀+c)*uPoly^2+C (B₂₀-c)*vPoly^2) := by
    rw [← truncate_diskTaylor _ (by decide : 2 ≤ 3)]
    change truncate 2 bJet = 1+C 1*uPoly+Q
    have hd : (1+U+Q).totalDegree ≤ 2 := by
      exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le (by simp) (hu.totalDegree_le.trans (by decide))))
        ((((hu.pow 2).C_mul (B₂₀+c)).add ((hv.pow 2).C_mul (B₂₀-c))).totalDegree_le))
    rw [hbJet]
    ext j
    by_cases hj : j.degree ≤ 2
    · simp [coeff_truncate,hj,U,(hH j (by omega))]
    · rw [coeff_truncate,ite_eq_right hj]
      simpa [U] using (coeff_eq_zero_of_totalDegree_lt (hd.trans_lt (lt_of_not_ge hj))).symm
  have hNear : ∀ᶠ u : Transverse in 𝓝 0, u ∈ s := hs.mem_nhds h0s
  have hDiff : ∀ᶠ u : Transverse in 𝓝 0, ∀ θ, DifferentiableAt ℝ chart (transverseSlice θ u) :=
    hNear.mono (fun u hu θ => (hChart u hu θ).differentiableAt (by norm_num))
  have hRay (w : Transverse) (hw : w ≠ 0) :
      ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice 0 (u • w)) 1 0 := by
    have hc : ContinuousWithinAt (fun u : ℝ => u • w) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    have hSmall := hc.tendsto.eventually (by simpa only [zero_smul] using hNear)
    filter_upwards [hSmall,self_mem_nhdsWithin] with u hu hp
    exact (hTube _ hu (smul_ne_zero (show 0 < u from hp).ne' hw) 0).2
  have hRadial (u : ℝ) : transverseSlice 0 (u • transverseBasis 0) = radialCoordinateTrace 0 u := by
    rw [transverseSlice_coordinates]
    simp [radialCoordinateTrace,transverseBasis]
  have hI₀ : I 0 = 0 := by
    apply axisCurrent_eq_zero_of_mhd_ray (B := B) (chart := chart) (p := p)
      (b := b) (β := β) (ι := ι) (G := G) (P := P) 1 0 0 (r/2) (by norm_num) (by positivity)
    · simpa only [← hRadial,zero_smul] using hB
    · simpa only [← hRadial,zero_smul] using (hChart 0 h0s 0).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
    · exact hI.continuousOn
    · simpa only [hRadial] using hRay (transverseBasis 0) (by
        intro he
        have h := congrFun he 0
        simpa [transverseBasis] using h)
  obtain ⟨hOrder₃,hStatic₃,hDeg₃,hRet⟩ :=
    retainedStaticCircularPhysicalJet_of_axisChart hAxis hEquiv hDiff 1 0 r (by norm_num) hr
      (by simpa only [one_mul] using hι) (by simpa only [one_mul] using hI)
      (by simpa only [one_mul] using hG) hB (hb₀.symm ▸ one_ne_zero) (hβ 0 h0s 0) hb
      (hChart 0 h0s) hInv hRay
  change (⟨q₃,1,1,0,W,R 2,R 3,R 1,R 0⟩ : RetainedGeometricJet ℝ).Compatible at hRet
  have hS₀ : (R 1).coeff 0 = (G 0/1)^2 := by
    simpa only [R,hb₀] using boozerMetricTarget_axisCoeff ι I G β b 1 0 r (hb₀.symm ▸ one_ne_zero)
  have hG₀ : G 0 = 1 := by
    symm
    simpa only [div_one,abs_of_pos hGPos] using
      axisSpeed_of_poloidalMetricJet q₃ 1 1 0 (G 0) 1 W (R 1) 3 hOrder₃ zero_lt_one hS₀ hRet.2.2.1
  have hR : R = boozerTargetsFromRadialCoefficients 1 (ι 0) shear (f₂ I) (f₄ I)
      1 (f₂ G) (f₄ G) 1 βJet bJet := by
    simpa only [R,one_mul,hG₀,hb₀,inv_one,f₂,f₄,shear,βJet,bJet,Function.comp_def] using
      (boozerTargetsFromRadialCoefficients_actual ι I G β b 1 0 r).symm
  have hW : W = C (ι 0)+C shear*(U^2+V^2) := by
    simp only [W,boozerPitchTaylor,radiusSquaredPolynomial,U,V,shear,f₂,one_mul,mul_zero,
      zero_div,sub_zero]
  have hW₀ : W.coeff 0 = ι 0 := by
    change constantCoeff W = ι 0
    simp [hW,U,V,uPoly,vPoly]
  obtain ⟨hJ₀,hS₁,hA₀,hV₀,hA₁,hV₁⟩ := normalizedBoozerTargets_first (ι 0)
    shear (f₂ I) (f₄ I) (f₂ G) (f₄ G) 1 βJet bJet hbFirst
  obtain ⟨_,hRiccati,_,_,_,_⟩ := staticCircularLeading_of_rows q₃ hOrder₃
    hStatic₃ 1 (ι 0) (βJet.coeff 0) (f₂ I) W (R 0) (R 1) (R 2) (R 3)
    hW₀ (hR.symm ▸ hJ₀) (hR.symm ▸ hS₁) (hR.symm ▸ hA₀) (hR.symm ▸ hV₀)
    (hR.symm ▸ hA₁) (hR.symm ▸ hV₁) hTilt hRet.2.2.2.1 hRet.2.2.1 hRet.1 hRet.2.1
  have hpitch : ι 0 = 1/3 := by
    change f₂ I = 1/3 at hCurrent
    rw [hCurrent] at hRiccati
    norm_num at hRiccati
    linarith
  have hbPoint : ContDiffAt ℝ 2 (b ∘ transverseSlice 0) 0 :=
    (hb.of_le (by norm_num)).comp 0 (transverseInclusion.contDiff.contDiffAt.add contDiffAt_const)
  obtain ⟨hFlux,hBeta⟩ := outwardPressureBeta_of_reference_disk hr hs h0s c B₂₀
    hι hI hG hP hI₀ hG₀ hb₀ hbPoint hb₂ hβ hPer hTube hpitch hCurrent hPressure hMean
  let y : Generic.CircularCompletion ℝ := ⟨B₂₀,b₃₀,shear⟩
  refine ⟨hI₀,hG₀,hpitch,hFlux,?_,hBeta⟩
  apply outwardPressureCompletion_of_physical_static c t (f₂ G) (f₄ G) y q₃
    hOrder₃ hStatic₃ hDeg₃ hTilt hFlux
  let x := outwardPressureParameters c t
  have hw : x.w = (1/3 : ℝ) := by norm_num [x,outwardPressureParameters,Generic.CircularParameters.w]
  have hPitchEq : W = (Generic.circularTargets x y (RingHom.id ℝ)).pitch := by
    rw [hW,hpitch]
    simp [Generic.circularTargets,hw,y,U,V]
  have hRmodel : R =
      boozerTargetsFromRadialCoefficients 1 x.w y.shear x.currentTwo x.currentFour 1 (f₂ G) (f₄ G) 1
        (pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0)
        (1+(C x.eta*uPoly+
          (C (y.mean+x.cosineTwo)*uPoly^2+C (2*x.sineTwo)*uPoly*vPoly+
            C (y.mean-x.cosineTwo)*vPoly^2)+
          (C y.cubicU*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+C x.cubicUVV*uPoly*vPoly^2+
            C x.cubicVVV*vPoly^3))) := by
    rw [hR,hpitch,hbJet,hw]
    change f₂ I = 1/3 at hCurrent
    change f₄ I = 0 at hCurrent₄
    have hBeta₀ : βJet = pressureBetaParticular 1 c 0 (-1/7) (1/3) 0 0 := hBeta 0
    rw [hCurrent,hCurrent₄,hBeta₀]
    simp [x,y,outwardPressureParameters,U,V,Q,H,add_assoc]
  rw [hPitchEq,hRmodel] at hRet
  exact hRet

end

end GarrenBoozer.Pressure
