import GarrenBoozer.Foundations.CompactTrace
import Mathlib.Analysis.Normed.Operator.Asymptotics

/-! Differentiating the evaluation of a time-dependent spatial map.
Uniform-norm control of the parameter derivative is enough when the
evaluation point also varies in the interior of the compact domain. -/

namespace GarrenBoozer

open Filter Set Asymptotics
open scoped Topology

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasFDerivAt_joint_of_uniformParameterDerivative {U : Set E} [CompactSpace U]
    {f : ℝ × E → V} {F : ℝ → C(U, V)} {F₁ : C(U, V)} {D : E →L[ℝ] V}
    {t₀ : ℝ} {x₀ : U} (hx₀ : (x₀ : E) ∈ interior U)
    (hF : ∀ t y, F t y = f (t, (y : E)))
    (hParameter : HasDerivAt F F₁ t₀)
    (hSpatial : HasFDerivAt (fun y => f (t₀, y)) D (x₀ : E)) :
    HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (F₁ x₀) +
      D.comp (ContinuousLinearMap.snd ℝ ℝ E)) (t₀, (x₀ : E)) := by
  classical
  let z₀ : ℝ × E := (t₀, (x₀ : E))
  let ℓ := 𝓝 z₀
  let into : E → U := fun y => if hy : y ∈ U then ⟨y, hy⟩ else x₀
  have hmem : ∀ᶠ y : E in 𝓝 (x₀ : E), y ∈ U := mem_interior_iff_mem_nhds.mp hx₀
  have hInto : Tendsto into (𝓝 (x₀ : E)) (𝓝 x₀) := by
    apply tendsto_subtype_rng.mpr
    refine tendsto_id.congr' ?_
    filter_upwards [hmem] with y hy
    simp [into, hy]
  have htrace (z : ℝ × E) : ‖(F z.1-F t₀-(z.1-t₀) • F₁) (into z.2)‖ ≤
      ‖F z.1-F t₀-(z.1-t₀) • F₁‖ := ContinuousMap.norm_coe_le_norm _ _
  have hTraceO : (fun z : ℝ × E => (F z.1-F t₀-(z.1-t₀) • F₁) (into z.2)) =O[ℓ]
      (fun z => F z.1-F t₀-(z.1-t₀) • F₁) :=
    IsBigO.of_bound 1 (Eventually.of_forall (fun z => by simpa only [one_mul] using htrace z))
  have hFst : (fun z : ℝ × E => z.1-t₀) =O[ℓ] (fun z => z-z₀) := by
    exact (ContinuousLinearMap.fst ℝ ℝ E).isBigO_comp _ _
  have hSnd : (fun z : ℝ × E => z.2-(x₀ : E)) =O[ℓ] (fun z => z-z₀) := by
    exact (ContinuousLinearMap.snd ℝ ℝ E).isBigO_comp _ _
  have hTime := (hTraceO.trans_isLittleO (hParameter.isLittleO.comp_tendsto
    (continuous_fst.tendsto z₀))).trans_isBigO hFst
  have hSpace := (hSpatial.isLittleO.comp_tendsto (continuous_snd.tendsto z₀)).trans_isBigO hSnd
  have hCont : Tendsto (fun z : ℝ × E => F₁ (into z.2)-F₁ x₀) ℓ (𝓝 0) := by
    have hEval : Tendsto (fun z : ℝ × E => F₁ (into z.2)) ℓ (𝓝 (F₁ x₀)) :=
      (F₁.continuous.tendsto x₀).comp (hInto.comp (continuous_snd.tendsto z₀))
    have hConst : Tendsto (fun _ : ℝ × E => F₁ x₀) ℓ (𝓝 (F₁ x₀)) := tendsto_const_nhds
    simpa only [sub_self] using hEval.sub hConst
  have hCont' : (fun z : ℝ × E => F₁ (into z.2)-F₁ x₀) =o[ℓ] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr hCont
  have hCross : (fun z : ℝ × E => (z.1-t₀) • (F₁ (into z.2)-F₁ x₀)) =o[ℓ] (fun z => z-z₀) := by
    simpa only [smul_eq_mul, mul_one, isLittleO_norm_right] using hFst.norm_right.smul_isLittleO hCont'
  apply hasFDerivAt_iff_isLittleO.mpr
  refine ((hTime.add hSpace).add hCross).congr' ?_ EventuallyEq.rfl
  filter_upwards [(continuous_snd.tendsto z₀).eventually hmem] with z hz
  simp [ContinuousLinearMap.smulRight_apply, hF, into, hz, smul_sub]
  abel

end

end GarrenBoozer
