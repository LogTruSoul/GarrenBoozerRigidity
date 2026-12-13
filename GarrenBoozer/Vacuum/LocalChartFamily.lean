import GarrenBoozer.Vacuum.OneSidedActualVacuumFamily
import GarrenBoozer.NearAxis.BoozerProfileAngular
import GarrenBoozer.Foundations.CompactSpatialTraceGerm
import GarrenBoozer.Vacuum.BoozerPeriodicExtension
import GarrenBoozer.Geometry.BoozerEquilibriumGerm

namespace GarrenBoozer.Vacuum

open Filter Set Topology Geometry NearAxis Matrix MvPolynomial

/-- The local periodic family of Boozer charts has a globally periodic
representative with the same values everywhere on its local flux tube.
The physical bounds apply to that representative. -/
theorem toroidalVacuum_of_local_actual_normalized_circle_family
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
    (hβPer : ∀ᶠ δ in 𝓝 0, ∀ w : Transverse, diskPsi (scale δ) (transverseSlice 0 w) < L →
      Function.Periodic (fun t => β (δ,transverseSlice t w)) (2*Real.pi))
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
    (hPer : ∀ᶠ δ in 𝓝 0, ∀ w : Transverse, diskPsi (scale δ) (transverseSlice 0 w) < L →
      Function.Periodic (fun t => pairedBoozerChart X ((δ,w),t)) (2*Real.pi))
    (ha : a ≠ 0)
    (hPhase : ∀ t : ℝ,
      homogeneousComponent 1
        (diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 1) = C a*uPoly)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference Ω)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w)) :
    ∃ Y : ℝ × Vec3 ℝ → Vec3 ℝ,
      (∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z < L → Y (δ,z) = X (δ,z)) ∧
      ToroidalVacuumFamilyConclusions m Y B := by
  let A : Set ℝ := {δ |
    (∀ w : Transverse, diskPsi (scale δ) (transverseSlice 0 w) < L →
      Function.Periodic (fun t => pairedBoozerChart X ((δ,w),t)) (2*Real.pi)) ∧
    (∀ w : Transverse, diskPsi (scale δ) (transverseSlice 0 w) < L →
      Function.Periodic (fun t => β (δ,transverseSlice t w)) (2*Real.pi))}
  let U : Set (ℝ × Transverse) := {q | q.1 ∈ A ∧ diskPsi (scale q.1) (transverseSlice 0 q.2) < L}
  let Y := extendPeriodicBoozerChart U X
  let γ := extendPeriodicBoozerChart U β
  have hNearA : ∀ᶠ δ in 𝓝 0, δ ∈ A := hPer.and hβPer
  have hA : A ∈ 𝓝 (0 : ℝ) := hNearA
  have hA₀ : (0 : ℝ) ∈ A := mem_of_mem_nhds hA
  have hAt {V : Type} [Zero V] (f : ℝ × Vec3 ℝ → V)
      (δ : ℝ) (hδ : δ ∈ A) (z : Vec3 ℝ) (hz : diskPsi (scale δ) z < L) :
      extendPeriodicBoozerChart U f (δ,z) = f (δ,z) := by
    apply extendPeriodicBoozerChart_eq
    exact ⟨hδ, (chartBase_diskPsi scale (δ,z)).trans_lt hz⟩
  have hDiskCont (b : ℝ) : Continuous (diskPsi b) := by
    unfold diskPsi
    fun_prop
  have hSpatial {V : Type} [Zero V] (f : ℝ × Vec3 ℝ → V)
      (δ : ℝ) (hδ : δ ∈ A) (z : Vec3 ℝ) (hz : diskPsi (scale δ) z < L) :
      (fun q => extendPeriodicBoozerChart U f (δ,q)) =ᶠ[𝓝 z] fun q => f (δ,q) := by
    filter_upwards [(hDiskCont (scale δ)).continuousAt.eventually (Iio_mem_nhds hz)] with q hq
    exact hAt f δ hδ q hq
  have hJoint (z : Vec3 ℝ) (hz : diskPsi (scale 0) z < L) : U ∈ 𝓝 (chartBase (0,z)) := by
    have hContinuous : ContinuousAt (fun q : ℝ × Transverse =>
        diskPsi (scale q.1) (transverseSlice 0 q.2)) (chartBase (0,z)) := by
      have hScale' : ContinuousAt (fun q : ℝ × Transverse => scale q.1) (chartBase (0,z)) :=
        (show ContinuousAt scale (chartBase (0,z)).1 from hScale.continuousAt).comp
          (continuous_fst.continuousAt (x := chartBase (0,z)))
      simp only [diskPsi,transverseSlice_coordinates,cons_val_zero,cons_val_one]
      fun_prop
    refine inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hA)
      (hContinuous.eventually (Iio_mem_nhds ?_))
    exact (chartBase_diskPsi scale (0,z)).trans_lt hz
  have hYper : ∀ q : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart Y (q,t)) (2*Real.pi) :=
    paired_extendPeriodicBoozerChart U X _ (fun q hq => hq.1.1 q.2 hq.2)
  have hγPer (q : ℝ × Transverse) :
      Function.Periodic (fun t => γ (q.1,transverseSlice t q.2)) (2*Real.pi) :=
    paired_extendPeriodicBoozerChart U β _ (fun q hq => hq.1.2 q.2 hq.2) q
  have hγPer' : ∀ᶠ δ in 𝓝 0, ∀ u v : ℝ,
      Function.Periodic (fun t => γ (δ,![u,v,t])) (2*Real.pi) := by
    exact Eventually.of_forall fun δ u v => by
      simpa only [transverseSlice_coordinates,cons_val_zero,cons_val_one] using hγPer (δ,![u,v])
  refine ⟨Y,hNearA.mono (fun δ hδ z hz => hAt X δ hδ z hz),?_⟩
  refine toroidalVacuum_of_actual_normalized_circle_family_of_oneSidedPitch_on_common_tube
    (X := Y) (β := γ) (P := P) (p := p) m hm hs h0s hL hRadius ?_ ?_ ?_ hFlux ?_ hVacuum ?_ hγPer' hG
    hScale hScaleRef hPitchTrace hPitchParameter hProfiles ?_ hYper ha ?_ hReference ?_
  · funext t
    change Y (0,transverseSlice t 0) = _
    rw [show Y (0,transverseSlice t 0) = X (0,transverseSlice t 0) from hAt X 0 hA₀ _ (hFlux 0 h0s t)]
    exact congrFun hAxis t
  · intro w hw t
    exact (hChart w hw t).congr_germ
      (extendPeriodicBoozerChart_eventuallyEq X (hJoint _ (hFlux w hw t))).symm
  · intro w hw t
    rw [(hSpatial X 0 hA₀ _ (hFlux w hw t)).fderiv_eq]
    exact hInv w hw t
  · filter_upwards [hNearA,hTube] with δ hδ ht
    intro z hz
    rw [show Y (δ,z) = X (δ,z) from hAt X δ hδ z hz]
    exact ht z hz
  · intro w hw
    exact (hBeta w hw).congr_germ
      (extendPeriodicBoozerChart_eventuallyEq β (hJoint _ (hFlux w hw 0))).symm
  · filter_upwards [hNearA,hPunctured] with δ hδ hp
    intro z hz
    obtain ⟨χ,r,h⟩ := hp z hz
    have he : (fun q => Y (δ,q)) =ᶠ[𝓝 z] fun q => X (δ,q) := hSpatial X δ hδ z hz.2
    exact ⟨χ,r,h.congr_germ he (hSpatial β δ hδ z hz.2) (by simp only [pulledBackStrength,he.eq_of_nhds])⟩
  · intro t
    refine (congrArg (homogeneousComponent 1) (diskTaylor_congr_nearAxis 1 ?_)).trans (hPhase t)
    have hLift : ContinuousAt (fun w : Transverse => ((0 : ℝ),transverseSlice t w)) 0 := by
      simp only [transverseSlice_coordinates]
      fun_prop
    have hEq : Y =ᶠ[𝓝 (0,transverseSlice t 0)] X :=
      extendPeriodicBoozerChart_eventuallyEq X (hJoint _ (hFlux 0 h0s t))
    filter_upwards [hLift.tendsto.eventually hEq] with w hw
    simp only [fixedBoozerStrength,hw]
  · intro w hw t
    apply (hStrength w hw t).congr_germ
    have hEq : Y =ᶠ[𝓝 (0,transverseSlice t w)] X :=
      extendPeriodicBoozerChart_eventuallyEq X (hJoint _ (hFlux w hw t))
    filter_upwards [hEq] with q hq
    simp only [pulledBackStrength,hq]

end GarrenBoozer.Vacuum
