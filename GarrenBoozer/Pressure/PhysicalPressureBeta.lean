import GarrenBoozer.NearAxis.NormalizedPhysicalPressure
import GarrenBoozer.NearAxis.PressureBetaNormalization
import GarrenBoozer.NearAxis.ToroidalMeanJet
import GarrenBoozer.NearAxis.PoloidalMeanJet
import GarrenBoozer.NearAxis.PhysicalBeta
import GarrenBoozer.NearAxis.BoozerProfileAssembly

namespace GarrenBoozer.Pressure

open NearAxis Geometry MvPolynomial MeasureTheory Set Filter
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Reference radial pressure and covector conditions derived from
the physical force equation and the prescribed zero flux mean on the
outward-pressure branch. -/
theorem outwardPressureBeta_of_normalized_mhd {T : ℝ} [Fact (0 < T)]
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {strength : Transverse → ℝ} {A D : Transverse → C(AddCircle T,ℂ)}
    {r : ℝ} (hr : 0 < r) (c B₂₀ : ℝ)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (r/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (r/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (r/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (r/2)))
    (hI₀ : I 0 = 0) (hG₀ : G 0 = 1) (hb₀ : strength 0 = 1)
    (hb : ContDiffAt ℝ 2 strength 0)
    (hbProfile : diskTaylor strength 2 =
      1+C 1*uPoly+(C (B₂₀+c)*uPoly^2+C (B₂₀-c)*vPoly^2))
    (hA : ContDiffAt ℝ 2 A 0)
    (hβ : ∀ t, ContDiffAt ℝ 2 (β ∘ transverseSlice t) 0)
    (hβConstant : ∀ t, diskTaylor (β ∘ transverseSlice t) 2 =
      diskTaylor (β ∘ transverseSlice 0) 2)
    (hTrace : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      A w (t : AddCircle T) = (β (transverseSlice t w) : ℂ))
    (hTheta : ∀ w : Transverse, w ≠ 0 → ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      D (e • w) (t : AddCircle T) = (fderiv ℝ β (transverseSlice t (e • w)) basisPhi : ℂ))
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      b (transverseSlice t (e • w)) = strength (e • w) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t (e • w)) 1 0)
    (hPitch : ι 0 = 1/3)
    (hCurrent : iteratedDerivWithin 1 (fun q : ℝ => I (q/2)) (Icc 0 r) 0 = 1/3)
    (hPressure : iteratedDerivWithin 1 (fun q : ℝ => P (q/2)) (Icc 0 r) 0 = -1/7)
    (hMean : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      (∫ θ : AddCircle (2*Real.pi), (β (transverseSlice 0 (u • poloidalUnitDirection θ)) : ℂ)
        ∂AddCircle.haarAddCircle).re = 0) :
    iteratedDerivWithin 1 (fun q : ℝ => G (q/2)) (Icc 0 r) 0 + (1/3)*(1/3) = 1/7 ∧
      ∀ t : ℝ, diskTaylor (β ∘ transverseSlice t) 2 =
        pressureBetaParticular 1 c 0 (-1/7) (1/3) 0 0 := by
  let β₀ := diskTaylor (β ∘ transverseSlice 0) 2
  let f₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (fun q : ℝ => f (q/2)) (Icc 0 r) 0
  let f₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (fun q : ℝ => f (q/2)) (Icc 0 r) 0/2
  have hProfile : diskTaylor strength 2 =
      1+C 1*uPoly+(C (B₂₀+c)*uPoly^2+C (2*0)*uPoly*vPoly+C (B₂₀-c)*vPoly^2) := by
    simpa only [mul_zero,map_zero,zero_mul,add_zero] using hbProfile
  have hM := normalizedPressureMean_of_mhd hr 1 c 0 B₂₀ hι hI hG hP hI₀ hG₀ hb₀ hb
    hProfile hA hTrace hTheta hTube
  have hToroidalMean := diskTaylor_toroidalMean_eq_of_constant_jet 2 hA hβ hTrace hβConstant
  have hM' : JetEq 2 (normalizedPressureResidual 1 c 0 (-1/7) (f₄ P) (1/3)
      (1/3) (f₄ I) (f₂ ι) (f₂ G) (f₄ G) B₂₀ β₀) 0 := by
    dsimp only at hM
    rw [hToroidalMean,hPitch] at hM
    simpa only [one_mul, f₂, f₄, β₀, hCurrent, hPressure, Function.comp_apply] using hM
  have hDeg : β₀.totalDegree ≤ 2 := diskTaylor_totalDegree _ _
  obtain ⟨hMean₀,hMean₂⟩ := diskTaylor_quadratic_of_zero_poloidalMean (hβ 0) hMean
  have hFlux := (normalizedPressure_mean_of_quadratic_jet _ _ _ _ _ _ _ _ _ _ _ _ β₀ hDeg hM').1
  have hPart := pressureBetaParticular_of_zero_flux_mean_jet _ _ _ _ _ _ _ _ _ _ _ _ β₀
    hDeg (by norm_num : (1/3 : ℝ) ≠ 0) hMean₀ hMean₂ hM'
  exact ⟨by linarith, fun t => (hβConstant t).trans hPart⟩

/-- This physical reference-disk statement constructs its own weak
toroidal traces and derives angle independence of the covector jet. -/
theorem outwardPressureBeta_of_reference_disk
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {strength : Transverse → ℝ} {s : Set Transverse}
    {r : ℝ} (hr : 0 < r) (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s)
    (c B₂₀ : ℝ)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (r/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (r/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (r/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (r/2)))
    (hI₀ : I 0 = 0) (hG₀ : G 0 = 1) (hb₀ : strength 0 = 1)
    (hb : ContDiffAt ℝ 2 strength 0)
    (hbProfile : diskTaylor strength 2 =
      1+C 1*uPoly+(C (B₂₀+c)*uPoly^2+C (B₂₀-c)*vPoly^2))
    (hβ : ∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 β (transverseSlice t u))
    (hPer : ∀ u ∈ s, Function.Periodic (fun t => β (transverseSlice t u)) (2*Real.pi))
    (hTube : ∀ u ∈ s, u ≠ 0 → ∀ t : ℝ, b (transverseSlice t u) = strength u ∧
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t u) 1 0)
    (hPitch : ι 0 = 1/3)
    (hCurrent : iteratedDerivWithin 1 (fun q : ℝ => I (q/2)) (Icc 0 r) 0 = 1/3)
    (hPressure : iteratedDerivWithin 1 (fun q : ℝ => P (q/2)) (Icc 0 r) 0 = -1/7)
    (hMean : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      (∫ θ : AddCircle (2*Real.pi), (β (transverseSlice 0 (u • poloidalUnitDirection θ)) : ℂ)
        ∂AddCircle.haarAddCircle).re = 0) :
    iteratedDerivWithin 1 (fun q : ℝ => G (q/2)) (Icc 0 r) 0 + (1/3)*(1/3) = 1/7 ∧
      ∀ t : ℝ, diskTaylor (β ∘ transverseSlice t) 2 =
        pressureBetaParticular 1 c 0 (-1/7) (1/3) 0 0 := by
  obtain ⟨A,D,hA,hEval,hD⟩ := betaDiskTraces_of_local_C2 hs hβ hPer
  have hNear : ∀ᶠ u : Transverse in 𝓝 (0 : Transverse), u ∈ s := hs.mem_nhds h0s
  have hTrace : ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
      A u (t : AddCircle (2*Real.pi)) = (β (transverseSlice t u) : ℂ) :=
    hNear.mono (fun _ hu => hEval _ hu)
  have hRay (w : Transverse) : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε • w ∈ s := by
    have hc : ContinuousWithinAt (fun ε : ℝ => ε • w) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    exact hc.tendsto.eventually (by simpa only [zero_smul] using hNear)
  have hTheta (w : Transverse) (_ : w ≠ 0) :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      D (ε • w) (t : AddCircle (2*Real.pi)) = (fderiv ℝ β (transverseSlice t (ε • w)) basisPhi : ℂ) :=
    (hRay w).mono (fun _ hu => hD _ hu)
  have hOnRay (w : Transverse) (hw : w ≠ 0) :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, b (transverseSlice t (ε • w)) = strength (ε • w) ∧
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t (ε • w)) 1 0 := by
    filter_upwards [hRay w,self_mem_nhdsWithin] with ε hε hp t
    exact hTube _ hε (smul_ne_zero (show 0 < ε from hp).ne' hw) t
  let shear := iteratedDerivWithin 1 (fun q : ℝ => ι (q/2)) (Icc 0 r) 0
  have hPitchJet : DiskPeano 2 (fun u => ι (1*diskRadiusSquared u/2)-0)
      (C (1/3)+C shear*radiusSquaredPolynomial) := by
    have he := boozerPitchTaylor_peano 1 0 r (by norm_num) hr (by simpa only [one_mul] using hι)
    simpa only [boozerPitchTaylor,shear,one_mul,sub_zero,zero_div,hPitch] using he
  obtain ⟨hw,h₂w⟩ := (beta_nonresonant_near_circular_pressure
    (w := fun _ => (1/3 : ℝ)) (δ := 0) continuousAt_const rfl).self_of_nhds
  have hβStatic t := betaDiskTaylor_toroidally_constant_of_mhd
    (1/3) shear hs h0s hw h₂w hβ hPer hPitchJet hTube t 0
  have hβSlice (t : ℝ) : ContDiffAt ℝ 2 (β ∘ transverseSlice t) 0 :=
    (hβ 0 h0s t).comp 0 (transverseInclusion.contDiff.contDiffAt.add contDiffAt_const)
  exact outwardPressureBeta_of_normalized_mhd hr c B₂₀ hι hI hG hP hI₀ hG₀ hb₀ hb
    hbProfile (hA.contDiffAt (hs.mem_nhds h0s)) hβSlice hβStatic hTrace hTheta hOnRay
    hPitch hCurrent hPressure hMean

end GarrenBoozer.Pressure
