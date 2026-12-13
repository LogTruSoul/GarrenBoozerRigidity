import GarrenBoozer.Generic.PhysicalCircularCompletion
import GarrenBoozer.NearAxis.PhysicalCircularFluxBeta
import GarrenBoozer.NearAxis.BoozerProfileAxis
import GarrenBoozer.Geometry.StaticCircularPhysicalJet

namespace GarrenBoozer.Generic

open Geometry NearAxis MvPolynomial Set Filter MeasureTheory
open scoped Topology

noncomputable section

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The measured circular equilibrium coefficients give the regular
ten-parameter completion. The pitch and the two flux identities come
from the actual geometric and force-balance rows. -/
theorem circularCompletion_of_actual_reference
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {V : Set Transverse} {physical : Set (Vec3 ℝ)} {r : ℝ}
    (hr : 0 < r) (hV : IsOpen V) (hV₀ : (0 : Transverse) ∈ V)
    (x : CircularParameters ℝ) (hx : x.Regular) (B₂₀ b₃₀ : ℝ)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (r/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (r/2))) (hG : ContDiffOn ℝ 2 G (Icc 0 (r/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (r/2))) (hGPos : 0 < G 0)
    (hCurrent : iteratedDerivWithin 1 (fun q : ℝ => I (q/2)) (Icc 0 r) 0 = x.currentTwo)
    (hCurrent₄ : iteratedDerivWithin 2 (fun q : ℝ => I (q/2)) (Icc 0 r) 0/2 = x.currentFour)
    (hPressure : iteratedDerivWithin 1 (fun q : ℝ => P (q/2)) (Icc 0 r) 0 = x.pressureTwo)
    (hPressure₄ : iteratedDerivWithin 2 (fun q : ℝ => P (q/2)) (Icc 0 r) 0/2 = x.pressureFour)
    (hβ : ∀ u ∈ V, ∀ θ, ContDiffAt ℝ 2 β (transverseSlice θ u))
    (hPer : ∀ u ∈ V, Function.Periodic (fun θ => β (transverseSlice θ u)) (2*Real.pi))
    (hb : ContDiffAt ℝ 3 b (transverseSlice 0 0))
    (hB : ContinuousAt B (chart (transverseSlice 0 0)))
    (hStrength : diskTaylor (b ∘ transverseSlice 0) 3 =
      1+(C x.eta*uPoly+
        (C (B₂₀+x.cosineTwo)*uPoly^2+C (2*x.sineTwo)*uPoly*vPoly+C (B₂₀-x.cosineTwo)*vPoly^2)+
        (C b₃₀*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3)))
    (hAxis : diskAxisCurve chart = circleRadial)
    (hSymm : ToroidallyEquivariantOn B physical)
    (hMap : ∀ u ∈ V, ∀ θ, chart (transverseSlice θ u) ∈ physical)
    (hEquiv : ∀ᶠ u : Transverse in 𝓝 0, ∀ θ : ℝ,
      chart (transverseSlice θ u) = toroidalRotation θ (chart (transverseSlice 0 u)))
    (hChart : ∀ u ∈ V, ∀ θ, ContDiffAt ℝ 4 chart (transverseSlice θ u))
    (hInv : ∀ θ, (fderiv ℝ chart (transverseSlice θ 0)).IsInvertible)
    (hTube : ∀ u ∈ V, u ≠ 0 → ∀ θ : ℝ, b (transverseSlice θ u) = b (transverseSlice 0 u) ∧
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice θ u) 1 0)
    (hMean : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ θ : AddCircle (2*Real.pi), (β (transverseSlice 0 (ρ • poloidalUnitDirection θ)) : ℂ)
        ∂AddCircle.haarAddCircle).re = 0)
    (hTilt : let γ := diskAxisCurve chart
      let F θ := ![curveAxisNormal γ θ,curveAxisBinormal γ θ,curveAxisTangent γ θ]
      let q := actualDiskJetData (physicalFrameOffsets chart γ F) 0
      (q.truncateShapeCubic.partial 0 1).coeff 0 = 0) :
    let f₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (fun q : ℝ => f (q/2)) (Icc 0 r) 0
    let f₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (fun q : ℝ => f (q/2)) (Icc 0 r) 0/2
    let y : CircularCompletion ℝ := ⟨B₂₀,b₃₀,f₂ ι⟩
    G 0 = 1 ∧ ι 0 = x.w ∧ y = solveCircularCompletion x ∧
      f₂ G+x.w*x.currentTwo = -x.pressureTwo ∧
      f₄ G = -x.currentTwo*y.shear/2-3*x.eta^2*x.pressureTwo/4+B₂₀*x.pressureTwo-
        x.w*x.currentFour-x.pressureFour+x.pressureTwo^2/2 ∧
      ∀ θ, diskTaylor (β ∘ transverseSlice θ) 2 =
        pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0 := by
  intro f₂ f₄ y
  let γ := diskAxisCurve chart
  let F θ := ![curveAxisNormal γ θ,curveAxisBinormal γ θ,curveAxisTangent γ θ]
  let q := (actualDiskJetData (physicalFrameOffsets chart γ F) 0).truncateShapeCubic
  let S := diskTaylor (b ∘ transverseSlice 0) 3
  let T := diskTaylor (β ∘ transverseSlice 0) 2
  let W := boozerPitchTaylor ι 1 0 r
  let R := boozerGeometricTargetsTaylor ι I G β b 1 0 r
  let U := C x.eta*uPoly
  let Q := C (B₂₀+x.cosineTwo)*uPoly^2+C (2*x.sineTwo)*uPoly*vPoly+C (B₂₀-x.cosineTwo)*vPoly^2
  let H := C b₃₀*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3
  have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hU : U.IsHomogeneous 1 := hu.C_mul _
  have hQ : Q.IsHomogeneous 2 :=
    (((hu.pow 2).C_mul _).add ((hu.C_mul _).mul hv)).add ((hv.pow 2).C_mul _)
  have hH : H.IsHomogeneous 3 :=
    ((((hu.pow 3).C_mul _).add (((hu.pow 2).C_mul _).mul hv)).add
      ((hu.C_mul _).mul (hv.pow 2))).add ((hv.pow 3).C_mul _)
  have hbS : S = 1+(U+Q+H) := hStrength
  have hb₀ : b (transverseSlice 0 0) = 1 := by
    have h := congrArg (constantCoeff : DiskPolynomial ℝ →+* ℝ) hbS
    change S.coeff 0 = _ at h
    rw [show S.coeff 0 = b (transverseSlice 0 0) from diskTaylor_coeff_zero _ _] at h
    have hU₀ : constantCoeff U = 0 := (vanishesBelow_of_homogeneous hU) 0 (by simp)
    have hQ₀ : constantCoeff Q = 0 := (vanishesBelow_of_homogeneous hQ) 0 (by simp)
    have hH₀ : constantCoeff H = 0 := (vanishesBelow_of_homogeneous hH) 0 (by simp)
    rw [map_add,map_one,map_add,map_add,hU₀,hQ₀,hH₀] at h
    simpa only [add_zero] using h
  have hb₁ : JetEq 1 S (1+U) := by
    rw [hbS]
    intro e he
    simp [(vanishesBelow_of_homogeneous hQ) e (by omega),(vanishesBelow_of_homogeneous hH) e (by omega),add_assoc]
  have hb₂ : diskTaylor (b ∘ transverseSlice 0) 2 = 1+U+Q := by
    rw [← truncate_diskTaylor _ (by decide : 2 ≤ 3)]
    change truncate 2 S = 1+U+Q
    have hdeg : (1+U+Q).totalDegree ≤ 2 := (totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le (by simp) (hU.totalDegree_le.trans (by decide)))) hQ.totalDegree_le)
    rw [hbS]
    ext e
    by_cases he : e.degree ≤ 2
    · simp [coeff_truncate,he,(vanishesBelow_of_homogeneous hH) e (by omega),add_assoc]
    · rw [coeff_truncate,ite_eq_right he]
      exact (coeff_eq_zero_of_totalDegree_lt (hdeg.trans_lt (lt_of_not_ge he))).symm
  have hNear : ∀ᶠ u : Transverse in 𝓝 0, u ∈ V := hV.mem_nhds hV₀
  have hDiff : ∀ᶠ u : Transverse in 𝓝 0, ∀ θ, DifferentiableAt ℝ chart (transverseSlice θ u) :=
    hNear.mono (fun u hu θ => (hChart u hu θ).differentiableAt (by norm_num))
  have hRay (u : Transverse) (hu : u ≠ 0) : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ χ rad, BoozerEquilibriumAt B chart p b β χ rad ι I G P (transverseSlice 0 (ρ • u)) 1 0 := by
    have hc : ContinuousWithinAt (fun ρ : ℝ => ρ • u) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    filter_upwards [hc.tendsto.eventually (by simpa only [zero_smul] using hNear),self_mem_nhdsWithin]
      with ρ hρ hpos
    exact (hTube _ hρ (smul_ne_zero (show 0 < ρ from hpos).ne' hu) 0).2
  obtain ⟨hOrder,hStatic,hDeg,hRows⟩ := retainedStaticCircularPhysicalJet_of_axisChart
    hAxis hEquiv hDiff 1 0 r (by norm_num) hr
    (by simpa only [one_mul] using hι) (by simpa only [one_mul] using hI)
    (by simpa only [one_mul] using hG) hB (hb₀.symm ▸ one_ne_zero) (hβ 0 hV₀ 0) hb
    (hChart 0 hV₀) hInv hRay
  change (⟨q,1,1,0,W,R 2,R 3,R 1,R 0⟩ : RetainedGeometricJet ℝ).Compatible at hRows
  have hS₀ : (R 1).coeff 0 = (G 0/1)^2 := by
    simpa only [R,hb₀] using boozerMetricTarget_axisCoeff ι I G β b 1 0 r (hb₀.symm ▸ one_ne_zero)
  have hG₀ : G 0 = 1 := by
    symm
    simpa only [div_one,abs_of_pos hGPos] using axisSpeed_of_poloidalMetricJet q 1 1 0
      (G 0) 1 W (R 1) 3 hOrder zero_lt_one hS₀ hRows.2.2.1
  have hR : R = boozerTargetsFromRadialCoefficients 1 (ι 0) (f₂ ι) (f₂ I) (f₄ I)
      1 (f₂ G) (f₄ G) 1 T S := by
    simpa only [R,one_mul,hG₀,hb₀,inv_one,f₂,f₄,T,S,Function.comp_def] using
      (boozerTargetsFromRadialCoefficients_actual ι I G β b 1 0 r).symm
  have hW : W = C (ι 0)+C (f₂ ι)*(uPoly^2+vPoly^2) := by
    simp only [W,boozerPitchTaylor,radiusSquaredPolynomial,f₂,one_mul,mul_zero,zero_div,sub_zero]
  have hW₀ : W.coeff 0 = ι 0 := by
    change constantCoeff W = ι 0
    simp [hW,uPoly,vPoly]
  obtain ⟨hJ₀,hS₁,hA₀,hCovV₀,hA₁,hV₁⟩ := normalizedBoozerTargets_first
    (ι 0) (f₂ ι) (f₂ I) (f₄ I) (f₂ G) (f₄ G) x.eta T S hb₁
  obtain ⟨_,hRiccati,_,_,_,_⟩ := staticCircularLeading_of_rows q hOrder hStatic
    x.eta (ι 0) (T.coeff 0) (f₂ I) W (R 0) (R 1) (R 2) (R 3) hW₀
    (hR.symm ▸ hJ₀) (hR.symm ▸ hS₁) (hR.symm ▸ hA₀) (hR.symm ▸ hCovV₀) (hR.symm ▸ hA₁)
    (hR.symm ▸ hV₁) hTilt hRows.2.2.2.1 hRows.2.2.1 hRows.1 hRows.2.1
  have hpitch : ι 0 = x.w := by
    have hBase := circularParameters_riccati x hx
    change f₂ I = x.currentTwo at hCurrent
    rw [hCurrent] at hRiccati
    exact mul_right_cancel₀ (by positivity : (1+x.eta^4 : ℝ) ≠ 0) (hRiccati.trans hBase.symm)
  have hFlux := circularFluxProfiles_and_beta_of_axisymmetric_disk hr hV hV₀
    x.eta x.cosineTwo x.sineTwo B₂₀ (hpitch.symm ▸ (x.regular_pivots hx).2.1)
    hι hI hG hP hG₀ hb₀ hSymm hMap hEquiv
    (fun u hu θ => (hChart u hu θ).of_le (by norm_num))
    hB ((hb.of_le (by norm_num)).comp 0 (transverseInclusion.contDiff.contDiffAt.add contDiffAt_const))
    hb₂ hβ hPer hTube hMean
  change f₂ G = -(ι 0)*f₂ I-f₂ P ∧
    f₄ G = -f₂ I*f₂ ι/2-3*x.eta^2*f₂ P/4+B₂₀*f₂ P-(ι 0)*f₄ I-f₄ P+(f₂ P)^2/2 ∧
    ∀ θ, diskTaylor (β ∘ transverseSlice θ) 2 =
      pressureBetaParticular x.eta x.cosineTwo x.sineTwo (f₂ P) (ι 0) 0 0 at hFlux
  change f₂ I = x.currentTwo at hCurrent
  change f₄ I = x.currentFour at hCurrent₄
  change f₂ P = x.pressureTwo at hPressure
  change f₄ P = x.pressureFour at hPressure₄
  rw [hpitch,hCurrent,hCurrent₄,hPressure,hPressure₄] at hFlux
  have hG₂ : f₂ G+x.w*x.currentTwo = -x.pressureTwo := by linarith only [hFlux.1]
  refine ⟨hG₀,hpitch,?_,hG₂,hFlux.2.1,hFlux.2.2⟩
  apply circularCompletion_of_physical_static x hx (f₂ G) (f₄ G) y q
    hOrder hStatic hDeg hTilt hG₂
  have hPitch : W = (circularTargets x y (RingHom.id ℝ)).pitch := by
    rw [hW,hpitch]
    simp [circularTargets,y]
  have hβ₀ : T = pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0 := hFlux.2.2 0
  rw [hPitch,hR,hpitch,hCurrent,hCurrent₄,hβ₀,hbS] at hRows
  exact hRows

end

end GarrenBoozer.Generic
