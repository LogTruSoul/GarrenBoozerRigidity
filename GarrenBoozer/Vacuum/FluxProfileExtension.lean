import GarrenBoozer.Foundations.JointEvaluation
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace GarrenBoozer.Vacuum

open Filter Set Asymptotics
open scoped Topology

noncomputable section

/-- Uniform parameter differentiation of a profile gives a joint derivative
within its spatial domain, including at its boundary. -/
theorem hasFDerivWithinAt_joint_of_uniformParameterDerivative
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} [CompactSpace U]
    {f : ℝ × E → V} {F : ℝ → C(U,V)} {F₁ : C(U,V)} {D : E →L[ℝ] V}
    {t₀ : ℝ} {x₀ : U}
    (hF : ∀ᶠ t in 𝓝 t₀, ∀ y : U, F t y = f (t,↑y))
    (hParameter : HasDerivAt F F₁ t₀)
    (hSpatial : HasFDerivWithinAt (fun y => f (t₀,y)) D U (x₀ : E)) :
    HasFDerivWithinAt f ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (F₁ x₀) +
      D.comp (ContinuousLinearMap.snd ℝ ℝ E)) (univ ×ˢ U) (t₀,↑x₀) := by
  classical
  let z₀ : ℝ × E := (t₀,↑x₀)
  let S : Set (ℝ × E) := univ ×ˢ U
  let l := 𝓝[S] z₀
  let lift : E → U := fun y => if hy : y ∈ U then ⟨y,hy⟩ else x₀
  have hmem : ∀ᶠ y in 𝓝[U] (x₀ : E), y ∈ U := self_mem_nhdsWithin
  have hLift : Tendsto lift (𝓝[U] (x₀ : E)) (𝓝 x₀) := by
    apply tendsto_subtype_rng.mpr
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hmem] with y hy
    simp [lift,hy]
  have hSnd : Tendsto Prod.snd l (𝓝[U] (x₀ : E)) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hy => hy.2)
  have hFst : Tendsto Prod.fst l (𝓝 t₀) := continuous_fst.continuousWithinAt
  have hEval : (fun z : ℝ × E => (F z.1-F t₀-(z.1-t₀) • F₁) (lift z.2)) =O[l]
      (fun z => F z.1-F t₀-(z.1-t₀) • F₁) :=
    IsBigO.of_bound 1 (.of_forall (fun _ => by
      simpa only [one_mul] using ContinuousMap.norm_coe_le_norm _ _))
  have hFirst : (fun z : ℝ × E => z.1-t₀) =O[l] (fun z => z-z₀) :=
    (ContinuousLinearMap.fst ℝ ℝ E).isBigO_comp _ _
  have hSecond : (fun z : ℝ × E => z.2-(x₀ : E)) =O[l] (fun z => z-z₀) :=
    (ContinuousLinearMap.snd ℝ ℝ E).isBigO_comp _ _
  have hTime := (hEval.trans_isLittleO (hParameter.isLittleO.comp_tendsto hFst)).trans_isBigO hFirst
  have hSpace := (hSpatial.isLittleO.comp_tendsto hSnd).trans_isBigO hSecond
  have hCont : Tendsto (fun z : ℝ × E => F₁ (lift z.2)-F₁ x₀) l (𝓝 0) := by
    have h := (F₁.continuous.tendsto x₀).comp (hLift.comp hSnd)
    have hConst : Tendsto (fun _ : ℝ × E => F₁ x₀) l (𝓝 (F₁ x₀)) := tendsto_const_nhds
    simpa only [Function.comp_def,sub_self] using h.sub hConst
  have hCont' := (isLittleO_one_iff ℝ).mpr hCont
  have hCross : (fun z : ℝ × E => (z.1-t₀) • (F₁ (lift z.2)-F₁ x₀)) =o[l]
      (fun z => z-z₀) := by
    simpa only [smul_eq_mul,mul_one,isLittleO_norm_right] using
      hFirst.norm_right.smul_isLittleO hCont'
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  refine ((hTime.add hSpace).add hCross).congr' ?_ EventuallyEq.rfl
  filter_upwards [hSnd.eventually hmem,hFst.eventually hF] with z hz hzt
  simp [ContinuousLinearMap.smulRight_apply,hzt,hF.self_of_nhds,lift,hz,smul_sub]
  abel

/-- Reflection of the change from the value on the axis preserves the
physical profile on the nonnegative flux half-plane. -/
def fluxProfileExtension (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  if 0 ≤ x.2 then f x else 2*f (x.1,0)-f (x.1,-x.2)

theorem fluxProfileExtension_of_nonneg (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (h : 0 ≤ x.2) :
    fluxProfileExtension f x = f x := ite_eq_left h

/-- The reflected profile has the same joint derivative at the axis as
the original profile within the nonnegative flux half-plane. -/
theorem hasFDerivAt_fluxProfileExtension_at_zero {f : ℝ × ℝ → ℝ}
    {D : (ℝ × ℝ) →L[ℝ] ℝ} {t : ℝ}
    (h : HasFDerivWithinAt f D (univ ×ˢ Ici 0) (t,0)) :
    HasFDerivAt (fluxProfileExtension f) D (t,0) := by
  let E := ℝ × ℝ
  let P : E →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  let S : E →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  let U : Set E := univ ×ˢ Ici 0
  let L : Set E := univ ×ˢ Iic 0
  have hP : MapsTo P L U := fun _ _ => ⟨mem_univ _,by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have hS : MapsTo S L U := fun x hx => ⟨mem_univ _,by
    change 0 ≤ -x.2
    exact neg_nonneg.mpr hx.2⟩
  have hAtP : HasFDerivWithinAt f D U (P (t,0)) := h
  have hAtS : HasFDerivWithinAt f D U (S (t,0)) := by
    change HasFDerivWithinAt f D U (t,-(0 : ℝ))
    rw [neg_zero]
    exact h
  have hLower : HasFDerivWithinAt (fun x => 2*f (P x)-f (S x))
      ((2 : ℝ) • D.comp P-D.comp S) L (t,0) := by
    have hp := hAtP.comp (t,0) P.hasFDerivAt.hasFDerivWithinAt hP
    have hs := hAtS.comp (t,0) S.hasFDerivAt.hasFDerivWithinAt hS
    exact (hp.const_smul (2 : ℝ)).sub hs
  have hCombined : (2 : ℝ) • D.comp P-D.comp S = D := by
    apply ContinuousLinearMap.ext
    intro x
    change 2 * D (x.1,0) - D (x.1,-x.2) = D x
    have he : (x.1,-x.2) = (x.1,0) + (x.1,0) - x := by
      apply Prod.ext
      · change x.1 = x.1+x.1-x.1
        ring
      · change -x.2 = 0+0-x.2
        ring
    rw [he,map_sub,map_add]
    ring
  rw [hCombined] at hLower
  have hHigh' := h.congr' (fun x hx => fluxProfileExtension_of_nonneg f x hx.2) (by simp)
  have hLow' := hLower.congr' (show EqOn (fluxProfileExtension f)
      (fun x => 2*f (P x)-f (S x)) L from fun x hx => by
    by_cases hx0 : 0 ≤ x.2
    · have hz : x.2 = 0 := le_antisymm hx.2 hx0
      rw [fluxProfileExtension_of_nonneg f x hx0]
      change f x = 2*f (x.1,0)-f (x.1,-x.2)
      rw [hz,neg_zero]
      have he : f x = f (x.1,0) := congrArg f (Prod.ext rfl hz)
      rw [he]
      ring
    · exact ite_eq_right hx0) (show (t,0) ∈ L from
      ⟨mem_univ _,by change (0 : ℝ) ≤ 0; exact le_rfl⟩)
  have hUnion : U ∪ L = univ := eq_univ_of_forall fun x => by
    rcases le_total 0 x.2 with hx | hx
    · exact Or.inl ⟨mem_univ _,hx⟩
    · exact Or.inr ⟨mem_univ _,hx⟩
  exact (hHigh'.union hLow').hasFDerivAt (by rw [hUnion]; exact univ_mem)

/-- One-sided spatial `C¹` and parameter differentiability in the
uniform norm imply the ambient differentiability of the reflected
physical profile at every flux below the outer boundary. -/
theorem differentiableAt_fluxProfileExtension_of_uniform
    {f : ℝ × ℝ → ℝ} {a ψ L : ℝ} (hψ : 0 ≤ ψ) (hL : ψ < L)
    [CompactSpace (Icc (0 : ℝ) L)]
    {F : ℝ → C(Icc (0 : ℝ) L,ℝ)}
    (hF : ∀ᶠ t in 𝓝 a, ∀ y : Icc (0 : ℝ) L, F t y = f (t,↑y))
    (hParameter : DifferentiableAt ℝ F a)
    (hSpatial : ContDiffOn ℝ 1 (fun q => f (a,q)) (Icc 0 L)) :
    DifferentiableAt ℝ (fluxProfileExtension f) (a,ψ) := by
  let x : Icc (0 : ℝ) L := ⟨ψ,hψ,hL.le⟩
  have hSpatialD := (hSpatial.differentiableOn (by norm_num) ψ x.property).hasFDerivWithinAt
  have hWithin := hasFDerivWithinAt_joint_of_uniformParameterDerivative
    (x₀ := x) hF hParameter.hasDerivAt hSpatialD
  have hUpper : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,ψ), z.2 < L :=
    (continuous_snd.tendsto (a,ψ)).eventually (Iio_mem_nhds hL)
  by_cases hzero : ψ = 0
  · subst ψ
    have hNeighborhood : univ ×ˢ Icc (0 : ℝ) L ∈ 𝓝[univ ×ˢ Ici 0] (a,0) := by
      filter_upwards [self_mem_nhdsWithin,hUpper.filter_mono nhdsWithin_le_nhds]
        with z hz hB
      exact ⟨mem_univ _,hz.2,hB.le⟩
    exact (hasFDerivAt_fluxProfileExtension_at_zero
      (hWithin.mono_of_mem_nhdsWithin hNeighborhood)).differentiableAt
  · have hLower : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,ψ), 0 < z.2 :=
      (continuous_snd.tendsto (a,ψ)).eventually (Ioi_mem_nhds (lt_of_le_of_ne hψ (Ne.symm hzero)))
    have hNeighborhood : univ ×ˢ Icc (0 : ℝ) L ∈ 𝓝 (a,ψ) := by
      filter_upwards [hLower,hUpper] with z hz hB
      exact ⟨mem_univ _,hz.le,hB.le⟩
    exact (hWithin.hasFDerivAt hNeighborhood).differentiableAt.congr_of_eventuallyEq
      (hLower.mono fun z hz => fluxProfileExtension_of_nonneg f z hz.le)

end
end GarrenBoozer.Vacuum
