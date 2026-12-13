import GarrenBoozer.Geometry.RawAxisymmetricBoozerReference
import GarrenBoozer.Geometry.PuncturedBoozerReference

namespace GarrenBoozer.Geometry

open NearAxis Filter Set Matrix
open scoped Topology

/-- A one-sided flux profile gives a regular function of the two
transverse coordinates near the axis without extending the profile
to negative flux. -/
theorem contDiffAt_fluxProfile_transverseSlice {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hn : n ≤ 2) {B₀ r : ℝ} (hB₀ : 0 ≤ B₀) (hr : 0 < r)
    (hf : ContDiffOn ℝ n f (Icc 0 r)) :
    ContDiffAt ℝ n (fun w : Transverse => f (diskPsi B₀ (transverseSlice 0 w))) 0 := by
  let ψ := diskPsi B₀ ∘ transverseSlice 0
  have hSlice : ContDiff ℝ n (transverseSlice 0) :=
    transverseInclusion.contDiff.add contDiff_const
  have hψ : ContDiff ℝ n ψ := ((contDiff_diskPsi B₀).of_le hn).comp hSlice
  have hψ₀ : ψ 0 = 0 := by simp [ψ,diskPsi,transverseSlice_coordinates]
  have hs : IsOpen (ψ ⁻¹' Iio r) := isOpen_Iio.preimage hψ.continuous
  have h₀ : (0 : Transverse) ∈ ψ ⁻¹' Iio r := by simpa only [mem_preimage,mem_Iio,hψ₀] using hr
  have hmap : MapsTo ψ (ψ ⁻¹' Iio r) (Icc 0 r) := by
    intro w hw
    refine ⟨?_,(show ψ w < r from hw).le⟩
    simp only [ψ,Function.comp_apply,diskPsi,transverseSlice_coordinates,cons_val_zero,cons_val_one]
    positivity
  exact (hf.comp hψ.contDiffOn hmap).contDiffAt (hs.mem_nhds h₀)

/-- For the zero-helicity regular pressure branch, physical axisymmetry
and exact quasi-axisymmetry imply rotation of the actual reference
chart. The covariant and contravariant laws are supplied by the
physical Boozer data on the punctured tube. -/
theorem axisymmetricBoozerReference_equivariance_of_puncturedTube
    {X B : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    {F : Transverse → ℝ} {B₀ r : ℝ} {s : Set Transverse} {physical : Set (Vec3 ℝ)}
    (hB₀ : 0 ≤ B₀) (hr : 0 < r)
    (hs : IsOpen s) (h₀ : 0 ∈ s) (hPhys : IsOpen physical)
    (hMap : ∀ w ∈ s, ∀ φ : ℝ, X (transverseSlice φ w) ∈ physical)
    (hX : ∀ w ∈ s, ∀ φ : ℝ, ContDiffAt ℝ 2 X (transverseSlice φ w))
    (hInv : ∀ w ∈ s, ∀ φ : ℝ, (fderiv ℝ X (transverseSlice φ w)).IsInvertible)
    (hRadius : ∀ q ∈ physical, q 0^2+q 1^2 ≠ 0)
    (hPeriod : ∀ w ∈ s, Function.Periodic (fun φ => X (transverseSlice φ w)) (2*Real.pi))
    (hB : ContDiffOn ℝ 2 B physical) (hBNonzero : ∀ q ∈ physical, B q ≠ 0)
    (hSymm : ToroidallyEquivariantOn B physical)
    (hQA : ∀ w ∈ s, ∀ φ : ℝ, physicalMagneticStrength B (X (transverseSlice φ w)) = F w)
    (hb : ∀ w ∈ s, ∀ φ : ℝ, b (transverseSlice φ w) = F w)
    (hF : ContDiffOn ℝ 2 F s) (hFu : fderiv ℝ F 0 (transverseBasis 0) ≠ 0)
    (hIProfile : ContDiffOn ℝ 1 I (Icc 0 r))
    (hGProfile : ContDiffOn ℝ 1 G (Icc 0 r))
    (hιProfile : ContDiffOn ℝ 1 ι (Icc 0 r))
    (hι₀ : ι 0 ≠ 0)
    (hAxis : (fun φ : ℝ => X (transverseSlice φ 0)) = circleRadial)
    (hTube : ∀ w ∈ s, w ≠ 0 → ∀ φ : ℝ, ∃ χ r,
      BoozerEquilibriumAt B X p b β χ r ι I G P (transverseSlice φ w) B₀ 0) :
    ∀ᶠ w : Transverse in 𝓝 0, ∀ φ : ℝ,
      X (transverseSlice φ w) = toroidalRotation φ (X (transverseSlice 0 w)) := by
  let strength (x : Vec3 ℝ) := physicalMagneticStrength B (X x)
  have hI := contDiffAt_fluxProfile_transverseSlice (by decide : (1 : WithTop ℕ∞) ≤ 2) hB₀ hr hIProfile
  have hG := contDiffAt_fluxProfile_transverseSlice (by decide : (1 : WithTop ℕ∞) ≤ 2) hB₀ hr hGProfile
  have hι := contDiffAt_fluxProfile_transverseSlice (by decide : (1 : WithTop ℕ∞) ≤ 2) hB₀ hr hιProfile
  have hF₀ : F 0 ≠ 0 := by
    rw [← hQA 0 h₀ 0,physicalMagneticStrength]
    exact Real.sqrt_ne_zero'.mpr (dotProduct_self_star_pos_iff.mpr (hBNonzero _ (hMap 0 h₀ 0)))
  have hAxisRows (φ : ℝ) := zeroHelicityBoozerRows_at_axis_of_punctured
    (B₀ := B₀) (P := P) (p := p) (b := b) (β := β) φ (hX 0 h₀ φ)
    (hB.continuousOn.continuousAt (hPhys.mem_nhds (hMap 0 h₀ φ)))
    (hF.continuousOn.continuousAt (hs.mem_nhds h₀)) hF₀
    hι.continuousAt hI.continuousAt hG.continuousAt (by
      have hNear : ∀ᶠ w : Transverse in 𝓝 (0 : Transverse), w ∈ s := hs.mem_nhds h₀
      have hn := hNear.filter_mono
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : Transverse) ≤ 𝓝 0)
      filter_upwards [hn,self_mem_nhdsWithin] with w hw hne
      exact ⟨hb w hw φ,hTube w hw (by simpa using hne) φ⟩)
  refine raw_axisymmetricQABoozerReference_equivariance (beta := β)
    hs h₀ hPhys hMap (fun w hw φ => ⟨(hX w hw φ).differentiableAt (by norm_num),hInv w hw φ⟩)
    hRadius hPeriod hB hBNonzero hSymm hQA hF hFu hI hG hι hι₀ hAxis ?_ ?_
  · intro w hw φ
    by_cases he : w = 0
    · subst w
      simpa only [diskPsi,transverseSlice_coordinates,cons_val_zero,cons_val_one,Pi.zero_apply,
        zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,zero_div] using (hAxisRows φ).1
    · obtain ⟨χ,r,hh⟩ := hTube w hw he φ
      exact hh.toroidalCov_zeroHelicity
  · intro w hw φ
    by_cases he : w = 0
    · subst w
      let a := transverseSlice φ 0
      have hψ : diskPsi B₀ a = 0 := by simp [a,diskPsi,transverseSlice_coordinates]
      change fderiv ℝ X a (evaluateDiskCoordinates a B₀ 0 ι I G β strength).direction =
        (evaluateDiskCoordinates a B₀ 0 ι I G β strength).T • B (X a)
      have hT : (evaluateDiskCoordinates a B₀ 0 ι I G β strength).T =
          (G 0+ι 0*I 0)/(F 0)^2 := by
        change (G (diskPsi B₀ a)+ι (diskPsi B₀ a)*I (diskPsi B₀ a))/(strength a)^2 = _
        rw [hψ,show strength a = F 0 from hQA 0 h₀ φ]
      have hD : (evaluateDiskCoordinates a B₀ 0 ι I G β strength).direction = basisPhi := by
        simp [evaluateDiskCoordinates,DiskCoordinates.direction,a,basisPhi,transverseSlice_coordinates]
      rw [hT,hD]
      exact (hAxisRows φ).2
    · obtain ⟨χ,r,hh⟩ := hTube w hw he φ
      let a := transverseSlice φ w
      let c := evaluateDiskCoordinates a B₀ 0 ι I G β strength
      let old := evaluateDiskCoordinates a B₀ 0 ι I G β b
      have ht : old.T = c.T := by
        change ((G (diskPsi B₀ a)+ι (diskPsi B₀ a)*I (diskPsi B₀ a))/(b a)^2) =
          (G (diskPsi B₀ a)+ι (diskPsi B₀ a)*I (diskPsi B₀ a))/(strength a)^2
        rw [show b a = F w from hb w hw φ,show strength a = F w from hQA w hw φ]
      have he : fderiv ℝ X a old.direction = old.T • B (X a) := hh.contravariantField
      rw [ht] at he
      exact he

end GarrenBoozer.Geometry
