import GarrenBoozer.Geometry.AxisymmetricBoozerReference

open Filter Topology Set Matrix

namespace GarrenBoozer.Geometry

open NearAxis

private def diskPairLinear : (Transverse × ℝ) →L[ℝ] Vec3 ℝ :=
  transverseInclusion.comp (ContinuousLinearMap.fst ℝ Transverse ℝ) +
    (ContinuousLinearMap.snd ℝ Transverse ℝ).smulRight basisPhi

private theorem diskPairLinear_invertible : diskPairLinear.IsInvertible := by
  let A := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
  let U := ContinuousLinearMap.pi ![A 0,A 1]
  let inv := U.prod (A 2)
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := inv)
  · apply ContinuousLinearMap.ext
    intro a
    ext i
    fin_cases i <;> simp [diskPairLinear,inv,U,A,transverseInclusion,basisPhi]
  · apply ContinuousLinearMap.ext
    intro a
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [diskPairLinear,inv,U,A,transverseInclusion,basisPhi]
    · simp [diskPairLinear,inv,U,A,transverseInclusion,basisPhi]

private theorem fderiv_diskChart_pair
    {X : Vec3 ℝ → Vec3 ℝ} {w : Transverse} {t : ℝ}
    (hX : DifferentiableAt ℝ X (transverseSlice t w)) :
    let chart := fun p : Transverse × ℝ => X (transverseSlice p.2 p.1)
    DifferentiableAt ℝ chart (w,t) ∧
      fderiv ℝ chart (w,t) = (fderiv ℝ X (transverseSlice t w)).comp diskPairLinear := by
  have h := hX.hasFDerivAt.comp (w,t) diskPairLinear.hasFDerivAt
  exact ⟨h.differentiableAt,h.fderiv⟩

theorem fderiv_diskChart_pair_apply
    {X : Vec3 ℝ → Vec3 ℝ} {w v : Transverse} {t r : ℝ}
    (hX : DifferentiableAt ℝ X (transverseSlice t w)) :
    fderiv ℝ (fun p : Transverse × ℝ => X (transverseSlice p.2 p.1)) (w,t) (v,r) =
      fderiv ℝ X (transverseSlice t w) (transverseSlice r v) := by
  rw [(fderiv_diskChart_pair hX).2]
  rfl

private theorem diskPairLinear_angular : diskPairLinear (0,1) = basisPhi := by
  change transverseSlice 1 0 = basisPhi
  simp [transverseSlice]

private theorem diskPairLinear_boozerDirection (w : Transverse) (t rate : ℝ) :
    diskPairLinear (rate • poloidalGenerator w,1) =
      ![-rate * transverseSlice t w 1, rate * transverseSlice t w 0,1] := by
  change transverseSlice 1 (rate • poloidalGenerator w) = _
  ext i
  fin_cases i <;> simp [transverseSlice_coordinates,poloidalGenerator,transverseBasis]

set_option maxHeartbeats 500000 in
/-- Axisymmetry of the original physical field promotes the regular
finite-pressure Boozer reference chart to exact toroidal equivariance.
The original contravariant law is used directly with its actual strength
and profile factor (T=(G+ιI)/b²). -/
theorem raw_axisymmetricQABoozerReference_equivariance
    {X B : Vec3 ℝ → Vec3 ℝ} {I G ι : ℝ → ℝ} {beta : Vec3 ℝ → ℝ}
    {F : Transverse → ℝ} {B₀ : ℝ} {s : Set Transverse} {physical : Set (Vec3 ℝ)}
    (hs : IsOpen s) (h0s : 0 ∈ s) (hPhys : IsOpen physical)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (transverseSlice t w) ∈ physical)
    (hChart : ∀ w ∈ s, ∀ t : ℝ, let a := transverseSlice t w
      DifferentiableAt ℝ X a ∧ (fderiv ℝ X a).IsInvertible)
    (hRadius : ∀ q ∈ physical, q 0^2+q 1^2 ≠ 0)
    (hPeriod : ∀ w ∈ s, Function.Periodic (fun t => X (transverseSlice t w)) (2*Real.pi))
    (hB : ContDiffOn ℝ 2 B physical) (hBPositive : ∀ q ∈ physical, B q ≠ 0)
    (hSymm : ToroidallyEquivariantOn B physical)
    (hQA : ∀ w ∈ s, ∀ t : ℝ, physicalMagneticStrength B (X (transverseSlice t w)) = F w)
    (hF : ContDiffOn ℝ 2 F s) (hFu : fderiv ℝ F 0 (transverseBasis 0) ≠ 0)
    (hI : ContDiffAt ℝ 1 (fun w : Transverse => I (diskPsi B₀ (transverseSlice 0 w))) 0)
    (hG : ContDiffAt ℝ 1 (fun w : Transverse => G (diskPsi B₀ (transverseSlice 0 w))) 0)
    (hIota : ContDiffAt ℝ 1 (fun w : Transverse => ι (diskPsi B₀ (transverseSlice 0 w))) 0)
    (hIota0 : ι 0 ≠ 0)
    (hAxis : (fun t : ℝ => X (transverseSlice t 0)) = circleRadial)
    (hCov : ∀ w ∈ s, ∀ t : ℝ, let a := transverseSlice t w
      B (X a) ⬝ᵥ fderiv ℝ X a basisPhi = G (diskPsi B₀ a))
    (hContra : ∀ w ∈ s, ∀ t : ℝ, let a := transverseSlice t w
      let c := evaluateDiskCoordinates a B₀ 0 ι I G beta (fun a => physicalMagneticStrength B (X a))
      fderiv ℝ X a c.direction = c.T • B (X a)) :
    ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      X (transverseSlice t w) = toroidalRotation t (X (transverseSlice 0 w)) := by
  let chart := fun p : Transverse × ℝ => X (transverseSlice p.2 p.1)
  let ψ := fun w : Transverse => diskPsi B₀ (transverseSlice 0 w)
  let pitch := fun w => ι (ψ w)
  let scale := fun w => (G (ψ w)+pitch w*I (ψ w))/(F w)^2
  let toroidalCov := fun w => G (ψ w)
  have hChartPair (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      DifferentiableAt ℝ chart (w,t) ∧ (fderiv ℝ chart (w,t)).IsInvertible := by
    have h := fderiv_diskChart_pair (hChart w hw t).1
    refine ⟨h.1,?_⟩
    rw [h.2]
    exact (hChart w hw t).2.comp diskPairLinear_invertible
  have hPsi (w : Transverse) (t : ℝ) : diskPsi B₀ (transverseSlice t w) = ψ w := by
    simp [ψ,diskPsi,transverseSlice_coordinates]
  have hCovPair (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      B (chart (w,t)) ⬝ᵥ fderiv ℝ chart (w,t) (0,1) = toroidalCov w := by
    rw [(fderiv_diskChart_pair (hChart w hw t).1).2,ContinuousLinearMap.comp_apply,diskPairLinear_angular]
    exact (hCov w hw t).trans (congrArg G (hPsi w t))
  have hContraPair (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      fderiv ℝ chart (w,t) (pitch w • poloidalGenerator w,1) = scale w • B (chart (w,t)) := by
    let a := transverseSlice t w
    let c := evaluateDiskCoordinates a B₀ 0 ι I G beta (fun a => physicalMagneticStrength B (X a))
    have hDir : diskPairLinear (pitch w • poloidalGenerator w,1) = c.direction := by
      rw [diskPairLinear_boozerDirection w t]
      simp only [c,evaluateDiskCoordinates,DiskCoordinates.direction,a,hPsi,pitch,sub_zero]
    have hT : c.T = scale w := by
      change (G (diskPsi B₀ a)+ι (diskPsi B₀ a)*I (diskPsi B₀ a)) /
        (physicalMagneticStrength B (X a))^2 = _
      rw [hPsi w t,hQA w hw t]
    rw [(fderiv_diskChart_pair (hChart w hw t).1).2,ContinuousLinearMap.comp_apply,hDir,← hT]
    exact hContra w hw t
  have hScaleNZ (w : Transverse) (hw : w ∈ s) : scale w ≠ 0 := by
    intro hz
    have hd := hContraPair w hw 0
    rw [hz,zero_smul] at hd
    have hp := (hChartPair w hw 0).2.injective (hd.trans (map_zero _).symm)
    have : (1 : ℝ) = 0 := congrArg Prod.snd hp
    exact one_ne_zero this
  have hF0 : F 0 ≠ 0 := by
    rw [← hQA 0 h0s 0,physicalMagneticStrength]
    exact Real.sqrt_ne_zero'.mpr (dotProduct_self_star_pos_iff.mpr (hBPositive _ (hMap 0 h0s 0)))
  have hScaleC : ContDiffAt ℝ 1 scale 0 :=
    (hG.add (hIota.mul hI)).div (((hF.contDiffAt (hs.mem_nhds h0s)).of_le (by norm_num)).pow 2)
      (pow_ne_zero _ hF0)
  have hp0 : pitch 0 ≠ 0 := by simpa [pitch,ψ,diskPsi,transverseSlice_coordinates] using hIota0
  have hAxisRot (t : ℝ) : chart (0,t) = toroidalRotation t (chart (0,0)) := by
    change X (transverseSlice t 0) = toroidalRotation t (X (transverseSlice 0 0))
    have hEq (θ : ℝ) : X (transverseSlice θ 0) = circleRadial θ := congrFun hAxis θ
    rw [hEq,hEq]
    ext j
    fin_cases j <;> simp [circleRadial,toroidalRotation]
  have hMNZ := referenceAxisMomentum_ne_zero_of_contravariant hAxisRot
    (hRadius _ (hMap 0 h0s 0)) (fun t => (hChartPair 0 h0s t).1)
    (fun t => by simpa [poloidalGenerator] using hContraPair 0 h0s t)
  have hSpeed := referenceCovariantSpeed_eq_one (hChartPair 0 h0s 0).1 hAxisRot (hCovPair 0 h0s 0) (hMNZ 0)
  have hMomentumC (t : ℝ) : ContinuousAt (toroidalMagneticMomentum B ∘ chart) (0,t) := by
    have hBC := hB.continuousOn.continuousAt (hPhys.mem_nhds (hMap 0 h0s t))
    have hn (i : Fin 3) := continuousAt_pi.mp hBC i
    have hEll : ContinuousAt (toroidalMagneticMomentum B) (chart (0,t)) := by
      change ContinuousAt (fun q => B q ⬝ᵥ toroidalRotationVector q) _
      simp [toroidalRotationVector,dotProduct,Fin.sum_univ_three]
      let π (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
      exact ((hn 0).mul (π 1).continuous.continuousAt).neg.add
        ((hn 1).mul (π 0).continuous.continuousAt)
    exact hEll.comp (hChartPair 0 h0s t).1.continuousAt
  have hNear : ∀ᶠ w in 𝓝 (0 : Transverse), w ∈ s := hs.mem_nhds h0s
  have hMomentumOn : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      w ∈ s → toroidalMagneticMomentum B (chart (w,t)) ≠ 0 := by
    apply Vacuum.eventually_forall_of_periodic (P := 2*Real.pi) (x₀ := 0)
      (predicate := fun p : Transverse × ℝ => p.1 ∈ s → toroidalMagneticMomentum B (chart p) ≠ 0)
      (by positivity)
    · intro w t
      change (w ∈ s → toroidalMagneticMomentum B (chart (w,t+2*Real.pi)) ≠ 0) =
        (w ∈ s → toroidalMagneticMomentum B (chart (w,t)) ≠ 0)
      by_cases hw : w ∈ s
      · rw [show chart (w,t+2*Real.pi) = chart (w,t) from hPeriod w hw t]
      · simp [hw]
    · intro t
      exact ((hMomentumC t).eventually (isOpen_ne.mem_nhds (hMNZ t))).mono (fun _ hh _ => hh)
  have hM : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      toroidalMagneticMomentum B (chart (w,t)) ≠ 0 := by
    filter_upwards [hNear,hMomentumOn] with w hw hm
    exact fun t => hm t hw
  obtain ⟨u,hu,huOpen,hu0⟩ := mem_nhds_iff.mp (hNear.and hM)
  exact axisymmetricQABoozerReference_equivariance
    huOpen hu0 hPhys (fun w hw => hMap w (hu hw).1) (fun w hw => hChartPair w (hu hw).1)
    (fun w hw => hRadius _ (hMap w (hu hw).1 0)) (fun w hw => hPeriod w (hu hw).1)
    hB hBPositive hSymm (fun w hw => hQA w (hu hw).1) (hF.mono (fun w hw => (hu hw).1)) hFu
    hIota hp0 hScaleC (fun w hw => hScaleNZ w (hu hw).1) (fun _ hw => (hu hw).2)
    (fun w hw => hCovPair w (hu hw).1) hG.continuousAt hSpeed (fun w hw => hContraPair w (hu hw).1)

end GarrenBoozer.Geometry
