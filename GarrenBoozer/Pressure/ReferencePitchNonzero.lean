import GarrenBoozer.Geometry.StaticCircularPhysicalJet
import GarrenBoozer.NearAxis.BoozerProfileAngular
import GarrenBoozer.NearAxis.PhysicalLeadingRiccati
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace GarrenBoozer.Pressure

open Geometry NearAxis MvPolynomial Matrix Set Filter
open scoped Topology

/-- Positive reference current and the normalized first strength
coefficient force nonzero pitch on the circular axis. The proof uses
periodicity of the actual elliptic tilt and requires neither a choice of
pressure solution nor rotational equivariance of the reference chart. -/
theorem outwardPressure_referencePitch_ne_zero
    {B X : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {D : Set Transverse} {r : ℝ} (hr : 0 < r) (hD : IsOpen D) (hD₀ : (0 : Transverse) ∈ D)
    (c t B₂₀ b₃₀ : ℝ) (hG₀ : 0 < G 0)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (r/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (r/2))) (hG : ContDiffOn ℝ 2 G (Icc 0 (r/2)))
    (hCurrent : iteratedDerivWithin 1 (fun q : ℝ => I (q/2)) (Icc 0 r) 0 = 1/3)
    (hAxis : diskAxisCurve X = circleRadial)
    (hPeriod : ∀ u ∈ D, Function.Periodic (fun φ => X (transverseSlice φ u)) (2*Real.pi))
    (hB : ∀ φ : ℝ, ContinuousAt B (X (transverseSlice φ 0)))
    (hStrength : ∀ u ∈ D, ∀ φ : ℝ, b (transverseSlice φ u) = b (transverseSlice 0 u))
    (hRefTaylor : diskTaylor (b ∘ transverseSlice 0) 3 =
      1+C 1*uPoly+(C (B₂₀+c)*uPoly^2+C (B₂₀-c)*vPoly^2)+
        (C b₃₀*uPoly^3+C t*uPoly*vPoly^2))
    (hβ : ∀ φ : ℝ, ContDiffAt ℝ 2 β (transverseSlice φ 0))
    (hb : ∀ φ : ℝ, ContDiffAt ℝ 3 b (transverseSlice φ 0))
    (hChart : ∀ φ : ℝ, ContDiffAt ℝ 4 X (transverseSlice φ 0))
    (hInv : ∀ φ : ℝ, (fderiv ℝ X (transverseSlice φ 0)).IsInvertible)
    (hCurv : ∀ φ : ℝ, let v := deriv (curveAxisTangent (diskAxisCurve X)) φ; 0 < v ⬝ᵥ v)
    (hTube : ∀ u ∈ D, u ≠ 0 → ∀ φ : ℝ, ∃ χ rad,
      BoozerEquilibriumAt B X p b β χ rad ι I G P (transverseSlice φ u) 1 0) :
    ι 0 ≠ 0 := by
  intro hZero
  have hNearD : ∀ᶠ u in 𝓝 (0 : Transverse), u ∈ D := hD.mem_nhds hD₀
  have hTaylor (φ : ℝ) : diskTaylor (b ∘ transverseSlice φ) 3 = diskTaylor (b ∘ transverseSlice 0) 3 :=
    diskTaylor_congr_nearAxis 3 (hNearD.mono fun u hu => hStrength u hu φ)
  have hb₀ (φ : ℝ) : b (transverseSlice φ 0) = 1 := by
    have h := congrArg (fun q : DiskPolynomial ℝ => q.coeff 0) ((hTaylor φ).trans hRefTaylor)
    rw [diskTaylor_coeff_zero] at h
    change b (transverseSlice φ 0) = _ at h
    rw [h]
    rw [← constantCoeff_eq]
    simp [uPoly,vPoly]
  have hb₁ (φ : ℝ) :
      homogeneousComponent 1 (diskTaylor (b ∘ transverseSlice φ) 3) = C (1*1 : ℝ)*uPoly := by
    have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
    have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
    have h₂ : (C (B₂₀+c)*uPoly^2+C (B₂₀-c)*vPoly^2 : DiskPolynomial ℝ).IsHomogeneous 2 :=
      ((hu.pow 2).C_mul _).add ((hv.pow 2).C_mul _)
    have h₃ : (C b₃₀*uPoly^3+C t*uPoly*vPoly^2 : DiskPolynomial ℝ).IsHomogeneous 3 :=
      ((hu.pow 3).C_mul _).add ((hu.C_mul _).mul (hv.pow 2))
    have hOne : homogeneousComponent 1 (1 : DiskPolynomial ℝ) = 0 :=
      homogeneousComponent_eq_zero 1 1 (by simp)
    have h₂' := (vanishesBelow_of_homogeneous h₂).homogeneousComponent_eq_zero (by decide : 1 < 2)
    have h₃' := (vanishesBelow_of_homogeneous h₃).homogeneousComponent_eq_zero (by decide : 1 < 3)
    rw [hTaylor,hRefTaylor,map_add,h₃',add_zero,map_add,h₂',add_zero,map_add,hOne,zero_add,one_mul]
    exact homogeneousComponent_eq_self (hu.C_mul 1)
  have hRay (φ : ℝ) (u : Transverse) (hu : u ≠ 0) :
      ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∃ χ rad,
        BoozerEquilibriumAt B X p b β χ rad ι I G P (transverseSlice φ (e • u)) 1 0 := by
    have hc : ContinuousWithinAt (fun e : ℝ => e • u) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    filter_upwards [hc.tendsto.eventually (by simpa only [zero_smul] using hNearD),self_mem_nhdsWithin]
      with e he hp
    exact hTube _ he (smul_ne_zero (show 0 < e from hp).ne' hu) φ
  let axis := diskAxisCurve X
  let frame φ := ![curveAxisNormal axis φ,curveAxisBinormal axis φ,curveAxisTangent axis φ]
  let f := physicalFrameOffsets X axis frame
  let σ φ := (1/curveAxisCurvature axis φ)*((actualDiskJetData f φ).partial 0 1).coeff 0
  have hNormalization (φ : ℝ) :
      curveAxisSpeed axis φ = 1 ∧ curveAxisCurvature axis φ = 1 ∧ curveAxisTorsion axis φ = 0 := by
    change curveAxisSpeed (diskAxisCurve X) φ = 1 ∧ curveAxisCurvature (diskAxisCurve X) φ = 1 ∧
      curveAxisTorsion (diskAxisCurve X) φ = 0
    rw [hAxis]
    exact unitCircle_frenet_normalizations φ
  have hAxisPeriod (φ : ℝ) : axis (φ+2*Real.pi) = axis φ := hPeriod 0 hD₀ φ
  have hFramePeriod (φ : ℝ) : frame (φ+2*Real.pi) = frame φ := by
    funext i
    dsimp only [frame,axis]
    rw [hAxis,unitCircleFrenet_rotates (φ+2*Real.pi) i,unitCircleFrenet_rotates φ i]
    simp [toroidalRotation,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hσPeriod (φ : ℝ) : σ (φ+2*Real.pi) = σ φ := by
    have hOff : meridionalOffsets f (φ+2*Real.pi) 1 =ᶠ[𝓝 (0 : Transverse)] meridionalOffsets f φ 1 := by
      filter_upwards [hNearD] with u hu
      have he (θ : ℝ) : meridionalOffsets f θ 1 u =
          frame θ 1 ⬝ᵥ (X (transverseSlice θ u)-axis θ) := by
        change frame ((transverseSlice θ u) 2) 1 ⬝ᵥ
          (X (transverseSlice θ u)-axis ((transverseSlice θ u) 2)) = _
        have ht : (transverseSlice θ u) 2 = θ := by rw [transverseSlice_coordinates]; rfl
        rw [ht]
      have hXP : X (transverseSlice (φ+2*Real.pi) u) = X (transverseSlice φ u) := hPeriod u hu φ
      rw [he (φ+2*Real.pi),he φ,hFramePeriod,hAxisPeriod,hXP]
    have hJet := diskTaylor_congr_nearAxis 4 hOff
    simp only [σ,(hNormalization (φ+2*Real.pi)).2.1,(hNormalization φ).2.1,
      div_one,one_mul,DiskJetData.partial,actualDiskJetData,hJet]
  have hSlope (φ : ℝ) : 0 < deriv σ φ := by
    have h := physicalLeadingRiccati_of_boozer_equilibrium 1 0 r 1 φ
      (by norm_num) hr hG₀ (by simpa only [one_mul] using hι)
      (by simpa only [one_mul] using hI) (by simpa only [one_mul] using hG)
      hB hb₀ hb₁ hβ hb hChart hInv hCurv hRay
    obtain ⟨hL,hκ,hτ⟩ := hNormalization φ
    have hI₂ : iteratedDerivWithin 1 (I ∘ fun q : ℝ => 1*q/2) (Icc 0 r) 0 = 1/3 := by
      simpa only [Function.comp_def,one_mul] using hCurrent
    change deriv σ φ+(ι 0-0)*(1+(σ φ)^2+(1/curveAxisCurvature axis φ)^4)-
      2*curveAxisSpeed axis φ*(1/curveAxisCurvature axis φ)^2*
        (iteratedDerivWithin 1 (I ∘ fun q : ℝ => 1*q/2) (Icc 0 r) 0/1-curveAxisTorsion axis φ) = 0 at h
    rw [hZero,hL,hκ,hτ,hI₂] at h
    norm_num at h
    linarith
  have hMono : StrictMono σ := strictMono_of_deriv_pos hSlope
  have hLt := hMono (show (0 : ℝ) < 0+2*Real.pi by positivity)
  rw [hσPeriod 0] at hLt
  exact (lt_irrefl _ hLt)

end GarrenBoozer.Pressure
