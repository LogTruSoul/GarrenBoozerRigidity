import GarrenBoozer.Vacuum.ZeroPitchFromQA
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open NearAxis Geometry Matrix

private theorem generator_on_vertical (r : ℝ) :
    poloidalGenerator (r • transverseBasis 1) = (-r) • transverseBasis 0 := by
  ext i
  fin_cases i <;> simp [poloidalGenerator,transverseBasis]

/-- First-order QA of a reference scalar transported by a Boozer
direction suffices to force zero pitch on the circular axis when the
linear radial slope is nonzero. The reference scalar may vary away from
the axis in its Boozer angular coordinate. -/
theorem referencePitch_atAxis_eq_zero_of_firstOrderQA
    {b : Transverse × ℝ → ℝ} {rate : ℝ → ℝ}
    (hb : ContDiffAt ℝ 2 b (0,0)) (hr : DifferentiableAt ℝ rate 0)
    (hSlope : fderiv ℝ (fun w : Transverse => b (w,0)) 0 (transverseBasis 0) ≠ 0)
    (hQA : ∀ t : ℝ, fderiv ℝ (fun w : Transverse => b (w,t)) 0 (transverseBasis 1) =
      fderiv ℝ (fun w : Transverse => b (w,0)) 0 (transverseBasis 1))
    (hStationary : ∀ᶠ w : Transverse in 𝓝 0,
      fderiv ℝ b (w,0) (rate (w 0^2+w 1^2) • poloidalGenerator w,1) = 0) :
    rate 0 = 0 := by
  let eu : Transverse × ℝ := (transverseBasis 0,0)
  let ev : Transverse × ℝ := (transverseBasis 1,0)
  let et : Transverse × ℝ := (0,1)
  let Bu := fun q => fderiv ℝ b q eu
  let Bv := fun q => fderiv ℝ b q ev
  let Bt := fun q => fderiv ℝ b q et
  let V := fun r : ℝ => (r • transverseBasis 1,(0 : ℝ))
  let T := fun t : ℝ => ((0 : Transverse),t)
  have hV : HasDerivAt V ev 0 := by
    simpa only [one_smul,id_eq,V,ev] using ((hasDerivAt_id (0 : ℝ)).smul_const (transverseBasis 1)).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hT : HasDerivAt T et 0 := by
    exact (hasDerivAt_const (0 : ℝ) (0 : Transverse)).prodMk (hasDerivAt_id (0 : ℝ))
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ b) (0,0) :=
    (hb.fderiv_right (show (1 : WithTop ℕ∞)+1 ≤ 2 by norm_num)).differentiableAt (by norm_num)
  have hQA' : Bv ∘ T =ᶠ[𝓝 0] fun _ => Bv (0,0) := by
    have hSlice (t : ℝ) : HasFDerivAt (fun w : Transverse => (w,t))
        (ContinuousLinearMap.inl ℝ Transverse ℝ) 0 := by
      simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
        (ContinuousLinearMap.inl ℝ Transverse ℝ).hasFDerivAt.add_const ((0 : Transverse),t)
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ b (0,t) := by
      have hN : ∀ᶠ p : Transverse × ℝ in 𝓝 (0,0), ContDiffAt ℝ 2 b p := hb.eventually (by norm_num)
      exact (hT.continuousAt.tendsto.eventually hN).mono (fun _ h => h.differentiableAt (by norm_num))
    filter_upwards [hn] with t ht
    have hl := (ht.hasFDerivAt.comp (0 : Transverse) (hSlice t)).fderiv
    have hr' := ((hb.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : Transverse) (hSlice 0)).fderiv
    have h := hQA t
    change fderiv ℝ (b ∘ fun w : Transverse => (w,t)) 0 (transverseBasis 1) =
      fderiv ℝ (b ∘ fun w : Transverse => (w,0)) 0 (transverseBasis 1) at h
    rw [hl,hr'] at h
    simpa only [Bv,T,Function.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply,ev] using h
  have hFφ := hfderiv.hasFDerivAt.comp_hasDerivAt 0 hT
  have hDφ := (ContinuousLinearMap.apply ℝ ℝ ev).hasFDerivAt.comp_hasDerivAt 0 hFφ
  have hMixed : fderiv ℝ (fderiv ℝ b) (0,0) et ev = 0 := by
    have he : HasDerivAt (Bv ∘ T) (fderiv ℝ (fderiv ℝ b) (0,0) et ev) 0 := hDφ
    exact (he.congr_of_eventuallyEq hQA'.symm).unique (hasDerivAt_const _ _)
  have hSym := (hb.isSymmSndFDerivAt (by norm_num)).eq ev et
  have hFt : HasDerivAt (fderiv ℝ b ∘ V) (fderiv ℝ (fderiv ℝ b) (0,0) ev) 0 :=
    hfderiv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hV (by simp [V])
  have hDt' := (ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp_hasDerivAt 0 hFt
  have hDt : HasDerivAt (Bt ∘ V) 0 0 := by
    have he : HasDerivAt (Bt ∘ V) (fderiv ℝ (fderiv ℝ b) (0,0) ev et) 0 := hDt'
    rw [hSym,hMixed] at he
    exact he
  have hU := (ContinuousLinearMap.apply ℝ ℝ eu).hasFDerivAt.comp_hasDerivAt 0 hFt
  have hRate : HasDerivAt (fun r : ℝ => rate (r^2)) 0 0 := by
    have hSq : HasDerivAt (fun r : ℝ => r^2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    simpa [Function.comp_def] using hr.hasDerivAt.comp_of_eq 0 hSq (by norm_num)
  have hProd := ((hRate.mul hU).mul (hasDerivAt_neg (0 : ℝ))).add hDt
  have hSome : HasDerivAt (fun r : ℝ => rate (r^2) * (Bu ∘ V) r * (-r) + (Bt ∘ V) r)
      (-(rate 0 * Bu (0,0))) 0 := by
    convert hProd using 1
    · rfl
    · simp [V,Bu,Function.comp_apply]
  have hZero : (fun r : ℝ => rate (r^2) * (Bu ∘ V) r * (-r) + (Bt ∘ V) r) =ᶠ[𝓝 0] fun _ => 0 := by
    have hW : Tendsto (fun r : ℝ => r • transverseBasis 1) (𝓝 0) (𝓝 0) := by
      have h := (hV.continuousAt.fst).tendsto
      simpa [V] using h
    filter_upwards [hW.eventually hStationary] with r hR
    have hCoord : (r • transverseBasis 1) 0 ^ 2 + (r • transverseBasis 1) 1 ^ 2 = r^2 := by
      simp [transverseBasis]
    rw [hCoord,generator_on_vertical] at hR
    have hVec : (rate (r^2) • (-r) • transverseBasis 0,(1 : ℝ)) = (rate (r^2) * (-r)) • eu + et := by
      simp [eu,et,smul_smul]
    rw [hVec,map_add,map_smul] at hR
    dsimp [Bu,Bt,V,Function.comp_apply]
    exact (by simpa [smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using hR)
  have hRateMul := (hSome.congr_of_eventuallyEq hZero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hNZ : Bu (0,0) ≠ 0 := by
    have hSlice : HasFDerivAt (fun w : Transverse => (w,(0 : ℝ)))
        (ContinuousLinearMap.inl ℝ Transverse ℝ) 0 := (ContinuousLinearMap.inl ℝ Transverse ℝ).hasFDerivAt
    have eq := ((hb.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : Transverse) hSlice).fderiv
    change fderiv ℝ (b ∘ fun w : Transverse => (w,0)) 0 (transverseBasis 0) ≠ 0 at hSlope
    simpa only [eq,Bu,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,eu] using hSlope
  exact (mul_eq_zero.mp (neg_eq_zero.mp hRateMul)).resolve_right hNZ

set_option maxHeartbeats 450000 in
/-- Integer reference pitch follows locally from the return of an
exact toroidal field line and injectivity of the regular chart near
the original section. The hypothesis is only a neighborhood of the
axis, and the complete line stays on its original transverse circle. -/
theorem referencePitch_eventually_integer_of_toroidalChart
    {chart : Transverse × ℝ → Vec3 ℝ} {rate : ℝ → ℝ}
    (hPeriod : ∀ w : Transverse, Function.Periodic (fun t => chart (w,t)) (2*Real.pi))
    (hInjective : ∃ s ∈ 𝓝 (0 : Transverse), InjOn (fun w => chart (w,0)) s)
    (hRotation : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, DifferentiableAt ℝ chart (w,t) ∧
      fderiv ℝ chart (w,t) (rate (w 0^2+w 1^2) • poloidalGenerator w,1) =
        ![-chart (w,t) 1,chart (w,t) 0,0]) :
    ∀ᶠ w : Transverse in 𝓝 0, w ≠ 0 → ∃ k : ℤ, rate (w 0^2+w 1^2) = k := by
  obtain ⟨s,hs,hInj⟩ := hInjective
  have hs' : ∀ᶠ w in 𝓝 (0 : Transverse), w ∈ s := hs
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hs'.and hRotation)
  let ρ : Transverse → ℝ := fun w => w 0^2+w 1^2
  have hSmall : ∀ᶠ w in 𝓝 (0 : Transverse), ρ w < ε^2 := by
    have hC : Continuous ρ := by dsimp [ρ]; fun_prop
    have h0 : ρ 0 < ε^2 := by simpa [ρ] using (sq_pos_of_pos hε)
    exact hC.continuousAt.eventually (gt_mem_nhds h0)
  have hMem (w : Transverse) (hw : ρ w < ε^2) : w ∈ Metric.ball 0 ε := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
    intro i
    rw [Real.norm_eq_abs,abs_lt]
    fin_cases i <;> dsimp [ρ] at hw ⊢ <;> constructor <;> nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
  filter_upwards [hSmall] with w hw hOff
  let p := rate (ρ w)
  let a := boozerLineCoordinates (w 0) (w 1) p 0
  let u : ℝ → Transverse := fun t => ![a t 0,a t 1]
  have hρ (t : ℝ) : ρ (u t) = ρ w := by
    have hF := boozerLineCoordinates_flux 2 (w 0) (w 1) p 0 t
    unfold diskPsi at hF
    dsimp [u,ρ]
    linear_combination hF
  have hS (t : ℝ) : u t ∈ s ∧ ∀ θ : ℝ, DifferentiableAt ℝ chart (u t,θ) ∧
      fderiv ℝ chart (u t,θ) (p • poloidalGenerator (u t),1) =
        ![-chart (u t,θ) 1,chart (u t,θ) 0,0] := by
    have hM := hBall (hMem (u t) (by rwa [hρ]))
    exact ⟨hM.1,fun θ => by simpa only [p,← hρ t] using hM.2 θ⟩
  have hU (t : ℝ) : HasDerivAt u (p • poloidalGenerator (u t)) t := by
    rw [hasDerivAt_pi]
    have hA := hasDerivAt_pi.mp (hasDerivAt_boozerLineCoordinates (w 0) (w 1) p 0 t)
    intro i
    fin_cases i
    · simpa [u,a,poloidalGenerator,transverseBasis] using hA 0
    · simpa [u,a,poloidalGenerator,transverseBasis] using hA 1
  let q : ℝ → Vec3 ℝ := fun t => chart (u t,t)
  have hQ (t : ℝ) : HasDerivAt q ![-q t 1,q t 0,0] t := by
    have hLine : HasDerivAt (fun t => (u t,t)) (p • poloidalGenerator (u t),1) t :=
      (hU t).prodMk (hasDerivAt_id t)
    have hDerivChart : HasFDerivAt chart (fderiv ℝ chart (u t,t)) (u t,t) :=
      ((hS t).2 t).1.hasFDerivAt
    have hComp : HasDerivAt q (fderiv ℝ chart (u t,t) (p • poloidalGenerator (u t),1)) t :=
      hDerivChart.comp_hasDerivAt t (f := fun t => (u t,t)) hLine
    rw [((hS t).2 t).2] at hComp
    exact hComp
  have hInit : u 0 = w := by
    ext i
    fin_cases i <;> simp [u,a,boozerLineCoordinates]
  have hReturn : chart (u (2*Real.pi),0) = chart (w,0) := by
    have hR := pureToroidalReferenceLine_periodic hQ 0
    change chart (u (0+2*Real.pi),0+2*Real.pi) = chart (u 0,0) at hR
    have hP : chart (u (2*Real.pi),2*Real.pi) = chart (u (2*Real.pi),0) := by
      simpa only [zero_add] using hPeriod (u (2*Real.pi)) 0
    rw [hInit,zero_add,hP] at hR
    exact hR
  have hLabels := hInj (hS _).1 (hInit ▸ (hS 0).1) hReturn
  have hw' : w 0^2+w 1^2 ≠ 0 := by
    intro hZ
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0)]
    exact hOff (by ext i; fin_cases i <;> assumption)
  apply boozerLine_rate_integer_of_return (anchor := 0) hw'
  · simpa [u,a] using congrArg (fun z : Transverse => z 0) hLabels
  · simpa [u,a] using congrArg (fun z : Transverse => z 1) hLabels

/-- Continuity at zero and integral pitch on a punctured disk extend
the vanishing reference pitch from the axis to nearby surfaces. -/
theorem referencePitch_eventually_zero_of_integer {rate : ℝ → ℝ}
    (hRate : ContinuousAt rate 0) (hZero : rate 0 = 0)
    (hInteger : ∀ᶠ w : Transverse in 𝓝 0, w ≠ 0 → ∃ k : ℤ, rate (w 0^2+w 1^2) = k) :
    ∀ᶠ w : Transverse in 𝓝 0, rate (w 0^2+w 1^2) = 0 := by
  have hC : ContinuousAt (fun w : Transverse => rate (w 0^2+w 1^2)) 0 := by
    have hs : Continuous (fun w : Transverse => w 0^2+w 1^2) := by fun_prop
    exact ContinuousAt.comp (by simpa using hRate) hs.continuousAt
  have hN : ∀ᶠ w : Transverse in 𝓝 0, |rate (w 0^2+w 1^2)| < 1 := by
    have hOpen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    have hMem : rate ((0 : Transverse) 0^2+(0 : Transverse) 1^2) ∈ {y : ℝ | |y| < 1} := by
      simp [hZero]
    exact hC.eventually (hOpen.mem_nhds hMem)
  filter_upwards [hInteger,hN] with w hInt hw
  by_cases hz : w = 0
  · simpa [hz] using hZero
  · obtain ⟨k,hk⟩ := hInt hz
    rw [hk,abs_lt] at hw
    have h0 : (-1 : ℤ) < k := by exact_mod_cast hw.1
    have h1 : k < (1 : ℤ) := by exact_mod_cast hw.2
    simpa [show k = 0 by omega] using hk

/-- Regularity of the original chart supplies local injectivity on its
reference section, as required by the exact toroidal return argument. -/
theorem referenceSection_locallyInjective {chart : Transverse × ℝ → Vec3 ℝ}
    (hC : ContDiffAt ℝ 1 chart (0,0)) (hInv : (fderiv ℝ chart (0,0)).IsInvertible) :
    ∃ s ∈ 𝓝 (0 : Transverse), InjOn (fun w => chart (w,0)) s := by
  obtain ⟨D,hD⟩ := hInv
  have hChart : HasFDerivAt chart D.toContinuousLinearMap (0,0) := by
    rw [hD]
    exact (hC.differentiableAt (by norm_num)).hasFDerivAt
  have hStrict := hC.hasStrictFDerivAt hChart (by norm_num)
  let inv := hStrict.localInverse chart
  have hLeft : ∀ᶠ p : Transverse × ℝ in 𝓝 (0,0), inv (chart p) = p :=
    hStrict.eventually_left_inverse
  have hSlice : Tendsto (fun w : Transverse => (w,(0 : ℝ))) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨{w | inv (chart (w,0)) = (w,0)},hSlice.eventually hLeft,?_⟩
  intro u hu v hv he
  have hu' : inv (chart (u,0)) = (u,0) := hu
  have hv' : inv (chart (v,0)) = (v,0) := hv
  exact congrArg Prod.fst (hu'.symm.trans ((congrArg inv he).trans hv'))

/-- The original pulled-back strength of the strict toroidal reference
when its chart is written in the real angle lift. -/
noncomputable def toroidalReferenceStrength (chart : Transverse × ℝ → Vec3 ℝ)
    (p : Transverse × ℝ) : ℝ :=
  (Real.sqrt (diskPsi 2 (chart p)))⁻¹

private theorem toroidalReferenceStrength_hasFDerivAt {chart : Transverse × ℝ → Vec3 ℝ}
    {a : Transverse × ℝ} (hc : DifferentiableAt ℝ chart a) (hR : 0 < diskPsi 2 (chart a)) :
    ∃ A : ℝ →L[ℝ] ℝ, HasFDerivAt (toroidalReferenceStrength chart)
      (A.comp ((fderiv ℝ (diskPsi 2) (chart a)).comp (fderiv ℝ chart a))) a := by
  let U := fun r : ℝ => (Real.sqrt r)⁻¹
  have hU : DifferentiableAt ℝ U (diskPsi 2 (chart a)) := by
    have hD : ContDiffAt ℝ 1 U (diskPsi 2 (chart a)) :=
      (contDiff_id.contDiffAt.sqrt hR.ne').inv (Real.sqrt_ne_zero'.mpr hR)
    exact hD.differentiableAt (by norm_num)
  have hPsi := (contDiff_diskPsi 2).contDiffAt.differentiableAt (by norm_num) (x := chart a)
  change ∃ A : ℝ →L[ℝ] ℝ, HasFDerivAt (U ∘ (diskPsi 2 ∘ chart))
    (A.comp ((fderiv ℝ (diskPsi 2) (chart a)).comp (fderiv ℝ chart a))) a
  exact ⟨fderiv ℝ U _,hU.hasFDerivAt.comp a (hPsi.hasFDerivAt.comp a hc.hasFDerivAt)⟩

private theorem toroidalReferenceStrength_stationary {chart : Transverse × ℝ → Vec3 ℝ}
    {a : Transverse × ℝ} {v : Transverse × ℝ} (hc : DifferentiableAt ℝ chart a)
    (hR : 0 < diskPsi 2 (chart a))
    (hv : fderiv ℝ chart a v = ![-chart a 1,chart a 0,0]) :
    fderiv ℝ (toroidalReferenceStrength chart) a v = 0 := by
  obtain ⟨A,hA⟩ := toroidalReferenceStrength_hasFDerivAt hc hR
  rw [hA.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hv,fderiv_diskPsi]
  have hRhs : (2 : ℝ) * ((chart a 0) * (-(chart a 1)) + (chart a 1) * (chart a 0)) = 0 := by ring
  exact (congrArg A hRhs).trans A.map_zero

/-- Actual first-degree QA at the circular reference implies the full
reference strength is angularly constant on a smaller disk. The proof
uses finite derivatives and the exact period of the toroidal field. -/
theorem toroidalReferenceStrength_eventually_angularIndependent_of_firstOrderQA
    {chart : Transverse × ℝ → Vec3 ℝ} {rate : ℝ → ℝ}
    (hC : ContDiffAt ℝ 2 chart (0,0)) (hInv : (fderiv ℝ chart (0,0)).IsInvertible)
    (hRate : DifferentiableAt ℝ rate 0)
    (hPeriod : ∀ w : Transverse, Function.Periodic (fun t => chart (w,t)) (2*Real.pi))
    (hRotation : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, DifferentiableAt ℝ chart (w,t) ∧
      0 < diskPsi 2 (chart (w,t)) ∧
      fderiv ℝ chart (w,t) (rate (w 0^2+w 1^2) • poloidalGenerator w,1) =
        ![-chart (w,t) 1,chart (w,t) 0,0])
    (hSlope : fderiv ℝ (fun w : Transverse => toroidalReferenceStrength chart (w,0)) 0 (transverseBasis 0) ≠ 0)
    (hQA : ∀ t : ℝ, fderiv ℝ (fun w : Transverse => toroidalReferenceStrength chart (w,t)) 0
      (transverseBasis 1) = fderiv ℝ (fun w : Transverse => toroidalReferenceStrength chart (w,0)) 0 (transverseBasis 1)) :
    ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      toroidalReferenceStrength chart (w,t) = toroidalReferenceStrength chart (w,0) := by
  have hR := (hRotation.self_of_nhds 0).2.1
  have hPsi : ContDiffAt ℝ 2 (diskPsi 2 ∘ chart) (0,0) := (contDiff_diskPsi 2).contDiffAt.comp _ hC
  have hStrength : ContDiffAt ℝ 2 (toroidalReferenceStrength chart) (0,0) :=
    (hPsi.sqrt hR.ne').inv (Real.sqrt_ne_zero'.mpr hR)
  have hStationary : ∀ᶠ w : Transverse in 𝓝 0,
      fderiv ℝ (toroidalReferenceStrength chart) (w,0) (rate (w 0^2+w 1^2) • poloidalGenerator w,1) = 0 := by
    filter_upwards [hRotation] with w hw
    exact toroidalReferenceStrength_stationary (hw 0).1 (hw 0).2.1 (hw 0).2.2
  have hAxis := referencePitch_atAxis_eq_zero_of_firstOrderQA hStrength hRate hSlope hQA hStationary
  have hRot' : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, DifferentiableAt ℝ chart (w,t) ∧
      fderiv ℝ chart (w,t) (rate (w 0^2+w 1^2) • poloidalGenerator w,1) =
        ![-chart (w,t) 1,chart (w,t) 0,0] := hRotation.mono (fun _ hw t => ⟨(hw t).1,(hw t).2.2⟩)
  have hInteger := referencePitch_eventually_integer_of_toroidalChart hPeriod
    (referenceSection_locallyInjective (hC.of_le (by norm_num)) hInv) hRot'
  have hZero := referencePitch_eventually_zero_of_integer hRate.continuousAt hAxis hInteger
  filter_upwards [hZero,hRotation] with w hz hw
  have hDiff (t : ℝ) : HasDerivAt (fun θ => toroidalReferenceStrength chart (w,θ)) 0 t := by
    obtain ⟨hd,hr,hv⟩ := hw t
    rw [hz,zero_smul] at hv
    obtain ⟨A,hA⟩ := toroidalReferenceStrength_hasFDerivAt hd hr
    have hCurve : HasDerivAt (fun θ => (w,θ)) (0,1) t :=
      (hasDerivAt_const t w).prodMk (hasDerivAt_id t)
    have h := (hA.fderiv ▸ hA).comp_hasDerivAt t hCurve
    rw [toroidalReferenceStrength_stationary hd hr hv] at h
    exact h
  exact fun t => is_const_of_deriv_eq_zero (fun θ => (hDiff θ).differentiableAt)
    (fun θ => (hDiff θ).deriv) t 0

end GarrenBoozer.Vacuum
