import GarrenBoozer.NearAxis.CircularFluxProfiles
import GarrenBoozer.NearAxis.BetaDiskTraces
import GarrenBoozer.NearAxis.ToroidalMeanJet
import GarrenBoozer.NearAxis.PoloidalMeanJet
import GarrenBoozer.Geometry.AxisymmetricBoozerReference

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial AddCircle MeasureTheory Filter Set
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The normalized circular weak pressure row determines both radial
flux identities and the selected zero-flux-mean β jet, for general
phase and flux coefficients on the nonzero-pitch branch. -/
theorem circularFluxProfiles_and_beta_of_mhd {T : ℝ} [Fact (0 < T)]
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {strength : Transverse → ℝ} {A D : Transverse → C(AddCircle T,ℂ)}
    {r : ℝ} (hr : 0 < r) (a c s B₂₀ : ℝ) (hw : ι 0 ≠ 0)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (r/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (r/2))) (hG : ContDiffOn ℝ 2 G (Icc 0 (r/2)))
    (hP : ContDiffOn ℝ 2 P (Icc 0 (r/2)))
    (hI₀ : I 0 = 0) (hG₀ : G 0 = 1) (hb₀ : strength 0 = 1)
    (hb : ContDiffAt ℝ 2 strength 0)
    (hbProfile : diskTaylor strength 2 =
      1+C a*uPoly+(C (B₂₀+c)*uPoly^2+C (2*s)*uPoly*vPoly+C (B₂₀-c)*vPoly^2))
    (hA : ContDiffAt ℝ 2 A 0)
    (hβ : ∀ t : ℝ, ContDiffAt ℝ 2 (β ∘ transverseSlice t) 0)
    (hβConstant : ∀ t : ℝ, diskTaylor (β ∘ transverseSlice t) 2 = diskTaylor (β ∘ transverseSlice 0) 2)
    (hTrace : ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ, A u (t : AddCircle T) = (β (transverseSlice t u) : ℂ))
    (hTheta : ∀ u : Transverse, u ≠ 0 → ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      D (e • u) (t : AddCircle T) = (fderiv ℝ β (transverseSlice t (e • u)) basisPhi : ℂ))
    (hTube : ∀ u : Transverse, u ≠ 0 → ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      b (transverseSlice t (e • u)) = strength (e • u) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t (e • u)) 1 0)
    (hMean : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      (∫ θ : AddCircle (2*Real.pi), (β (transverseSlice 0 (u • poloidalUnitDirection θ)) : ℂ)
        ∂AddCircle.haarAddCircle).re = 0) :
    let f₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (fun q : ℝ => f (q/2)) (Icc 0 r) 0
    let f₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (fun q : ℝ => f (q/2)) (Icc 0 r) 0/2
    f₂ G = -(ι 0)*f₂ I-f₂ P ∧
      f₄ G = -f₂ I*f₂ ι/2-3*a^2*f₂ P/4+B₂₀*f₂ P-(ι 0)*f₄ I-f₄ P+(f₂ P)^2/2 ∧
      ∀ t : ℝ, diskTaylor (β ∘ transverseSlice t) 2 = pressureBetaParticular a c s (f₂ P) (ι 0) 0 0 := by
  intro f₂ f₄
  let β₀ := diskTaylor (β ∘ transverseSlice 0) 2
  have hM := normalizedPressureMean_of_mhd hr a c s B₂₀ hι hI hG hP hI₀ hG₀ hb₀ hb
    hbProfile hA hTrace hTheta hTube
  have hToroidalMean := diskTaylor_toroidalMean_eq_of_constant_jet 2 hA hβ hTrace hβConstant
  have hNormalized : JetEq 2 (normalizedPressureResidual a c s (f₂ P) (f₄ P) (ι 0)
      (f₂ I) (f₄ I) (f₂ ι) (f₂ G) (f₄ G) B₂₀ β₀) 0 := by
    dsimp only at hM
    rw [hToroidalMean] at hM
    simpa only [one_mul,f₂,f₄,β₀,Function.comp_apply] using hM
  have hDeg : β₀.totalDegree ≤ 2 := diskTaylor_totalDegree _ _
  obtain ⟨h₂,h₄⟩ := normalizedPressure_mean_of_quadratic_jet _ _ _ _ _ _ _ _ _ _ _ _ β₀ hDeg hNormalized
  have hFlux : f₂ G+(ι 0)*f₂ I = -f₂ P := by linarith
  rw [hFlux] at h₄
  obtain ⟨hMean₀,hMean₂⟩ := diskTaylor_quadratic_of_zero_poloidalMean (hβ 0) hMean
  have hPart := pressureBetaParticular_of_zero_flux_mean_jet _ _ _ _ _ _ _ _ _ _ _ _ β₀
    hDeg hw hMean₀ hMean₂ hNormalized
  exact ⟨by linarith only [h₂],by nlinarith only [h₄],fun t => (hβConstant t).trans hPart⟩

/-- On an equivariant physical reference chart the original covariant
radial row makes the true β polynomial toroidally constant, including
when the magnetic differential equation has resonant homogeneous modes. -/
theorem axisymmetricReference_betaTaylor_constant_of_punctured_boozer
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {B₀ : ℝ} {V : Set Transverse} {physical : Set (Vec3 ℝ)}
    (hs : IsOpen V) (h0 : (0 : Transverse) ∈ V) (hB₀ : B₀ ≠ 0)
    (hSymm : ToroidallyEquivariantOn B physical)
    (hMap : ∀ u ∈ V, ∀ t : ℝ, chart (transverseSlice t u) ∈ physical)
    (hEq : ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
      chart (transverseSlice t u) = toroidalRotation t (chart (transverseSlice 0 u)))
    (hChart : ∀ u ∈ V, ∀ t : ℝ, DifferentiableAt ℝ chart (transverseSlice t u))
    (hBeta : ∀ t : ℝ, ContinuousAt (β ∘ transverseSlice t) 0)
    (hTube : ∀ u ∈ V, u ≠ 0 → ∀ t : ℝ,
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t u) B₀ 0) :
    ∀ t : ℝ, diskTaylor (β ∘ transverseSlice t) 2 = diskTaylor (β ∘ transverseSlice 0) 2 := by
  let L : Transverse × ℝ →L[ℝ] Vec3 ℝ :=
    transverseInclusion.comp (ContinuousLinearMap.fst ℝ Transverse ℝ) +
      (ContinuousLinearMap.snd ℝ Transverse ℝ).smulRight basisPhi
  have hNear : ∀ᶠ u : Transverse in 𝓝 0, u ∈ V := hs.mem_nhds h0
  have hDiff (u : Transverse) (hu : u ∈ V) (t : ℝ) :
      DifferentiableAt ℝ (chart ∘ L) (u,t) :=
    (hChart u hu t).comp (u,t) L.differentiableAt
  have hCov : ∀ᶠ u : Transverse in 𝓝 0, u ≠ 0 → ∀ t : ℝ,
      B ((chart ∘ L) (u,t)) ⬝ᵥ fderiv ℝ (chart ∘ L) (u,t) (u,0) =
        (β ∘ L) (u,t) * (B₀*(u 0^2+u 1^2)) := by
    filter_upwards [hNear] with u hu hn t
    obtain ⟨χ,ρ,hMHD⟩ := hTube u hu hn t
    have hOff : u 0^2+u 1^2 ≠ 0 := by
      intro h
      have h₀ : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
      have h₁ : u 1 = 0 := by nlinarith [sq_nonneg (u 0)]
      exact hn (by ext i; fin_cases i <;> assumption)
    have hRow := boozerCovariant_radial_of_polar (beta := β) (r := ρ) u t hOff
      (hMHD.angleSmooth.differentiableAt (by norm_num)) hMHD.polarCoordinates
      (fun x => congrFun hMHD.covariantForm.self_of_nhds x)
    rw [((hChart u hu t).hasFDerivAt.comp (u,t) L.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
    exact hRow
  have hConst := referenceBeta_eventually_constant (chart := chart ∘ L) (beta := β ∘ L) hB₀
    hSymm (hNear.mono hMap) hEq (hNear.mono hDiff) hCov hBeta
  intro t
  have hEqβ : β ∘ transverseSlice t =ᶠ[𝓝 (0 : Transverse)] β ∘ transverseSlice 0 :=
    hConst.mono fun _ h => h t
  unfold diskTaylor
  apply Finset.sum_congr rfl
  intro k _
  rw [(hEqβ.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]

/-- The circular reference disk supplies the two pressure flux identities
and the selected β jet directly from its punctured physical data.
Axisymmetry supplies angle independence even at resonant pitch. -/
theorem circularFluxProfiles_and_beta_of_axisymmetric_disk
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {V : Set Transverse} {physical : Set (Vec3 ℝ)} {r : ℝ} (hr : 0 < r)
    (hs : IsOpen V) (h0 : (0 : Transverse) ∈ V) (a c s B₂₀ : ℝ) (hw : ι 0 ≠ 0)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (r/2))) (hI : ContDiffOn ℝ 2 I (Icc 0 (r/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (r/2))) (hP : ContDiffOn ℝ 2 P (Icc 0 (r/2)))
    (hG₀ : G 0 = 1) (hb₀ : b (transverseSlice 0 0) = 1)
    (hSymm : ToroidallyEquivariantOn B physical)
    (hMap : ∀ u ∈ V, ∀ t : ℝ, chart (transverseSlice t u) ∈ physical)
    (hEq : ∀ᶠ u : Transverse in 𝓝 0, ∀ t : ℝ,
      chart (transverseSlice t u) = toroidalRotation t (chart (transverseSlice 0 u)))
    (hChart : ∀ u ∈ V, ∀ t : ℝ, ContDiffAt ℝ 2 chart (transverseSlice t u))
    (hB : ContinuousAt B (chart (transverseSlice 0 0)))
    (hb : ContDiffAt ℝ 2 (b ∘ transverseSlice 0) 0)
    (hbProfile : diskTaylor (b ∘ transverseSlice 0) 2 =
      1+C a*uPoly+(C (B₂₀+c)*uPoly^2+C (2*s)*uPoly*vPoly+C (B₂₀-c)*vPoly^2))
    (hβ : ∀ u ∈ V, ∀ t : ℝ, ContDiffAt ℝ 2 β (transverseSlice t u))
    (hPer : ∀ u ∈ V, Function.Periodic (fun t => β (transverseSlice t u)) (2*Real.pi))
    (hTube : ∀ u ∈ V, u ≠ 0 → ∀ t : ℝ,
      b (transverseSlice t u) = b (transverseSlice 0 u) ∧
        ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t u) 1 0)
    (hMean : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      (∫ θ : AddCircle (2*Real.pi), (β (transverseSlice 0 (u • poloidalUnitDirection θ)) : ℂ)
        ∂AddCircle.haarAddCircle).re = 0) :
    let f₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (fun q : ℝ => f (q/2)) (Icc 0 r) 0
    let f₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (fun q : ℝ => f (q/2)) (Icc 0 r) 0/2
    f₂ G = -(ι 0)*f₂ I-f₂ P ∧
      f₄ G = -f₂ I*f₂ ι/2-3*a^2*f₂ P/4+B₂₀*f₂ P-(ι 0)*f₄ I-f₄ P+(f₂ P)^2/2 ∧
      ∀ t : ℝ, diskTaylor (β ∘ transverseSlice t) 2 = pressureBetaParticular a c s (f₂ P) (ι 0) 0 0 := by
  let T := 2*Real.pi
  let : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  obtain ⟨A,D,hA,hEval,hD⟩ := betaDiskTraces_of_local_C2 (T := T) hs hβ hPer
  have hNear : ∀ᶠ u : Transverse in 𝓝 0, u ∈ V := hs.mem_nhds h0
  have hβSlice (t : ℝ) : ContDiffAt ℝ 2 (β ∘ transverseSlice t) 0 :=
    (hβ 0 h0 t).comp 0 (transverseInclusion.contDiff.contDiffAt.add contDiffAt_const)
  have hβConstant := axisymmetricReference_betaTaylor_constant_of_punctured_boozer hs h0
    (one_ne_zero : (1 : ℝ) ≠ 0) hSymm hMap hEq
    (fun u hu t => (hChart u hu t).differentiableAt (by norm_num))
    (fun t => (hβSlice t).continuousAt) (fun u hu hn t => (hTube u hu hn t).2)
  have hRay (w : Transverse) : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e • w ∈ V := by
    have hc : ContinuousWithinAt (fun e : ℝ => e • w) (Ioi 0) 0 :=
      (continuous_id.smul continuous_const).continuousAt.continuousWithinAt
    exact hc.tendsto.eventually (by simpa only [zero_smul] using hNear)
  have hOnRay (w : Transverse) (hn : w ≠ 0) :
      ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        b (transverseSlice t (e • w)) = (b ∘ transverseSlice 0) (e • w) ∧
          ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t (e • w)) 1 0 := by
    filter_upwards [hRay w,self_mem_nhdsWithin] with e he hp t
    exact hTube _ he (smul_ne_zero (show 0 < e from hp).ne' hn) t
  have hI₀ : I 0 = 0 := by
    have he (e : ℝ) : transverseSlice 0 (e • transverseBasis 0) = radialCoordinateTrace 0 e := by
      rw [transverseSlice_coordinates]
      simp [radialCoordinateTrace,transverseBasis]
    have hBase : transverseSlice 0 0 = radialCoordinateTrace 0 0 := by
      simpa only [zero_smul] using he 0
    have hn : (transverseBasis 0 : Transverse) ≠ 0 := by
      intro hz
      have h := congrFun hz (0 : Fin 2)
      simp [transverseBasis] at h
    apply axisCurrent_eq_zero_of_mhd_ray 1 0 0 (r/2) (by norm_num) (by positivity)
      (hBase ▸ hB) (hBase ▸ hChart 0 h0 0) hI.continuousOn
    exact (hOnRay _ hn).mono fun e heq => he e ▸ (heq 0).2
  exact circularFluxProfiles_and_beta_of_mhd hr a c s B₂₀ hw hι hI hG hP hI₀ hG₀ hb₀ hb hbProfile
    (hA.contDiffAt hNear) hβSlice hβConstant (hNear.mono fun _ hu => hEval _ hu)
    (fun w _ => (hRay w).mono fun _ he => hD _ he) hOnRay hMean

end GarrenBoozer.NearAxis
