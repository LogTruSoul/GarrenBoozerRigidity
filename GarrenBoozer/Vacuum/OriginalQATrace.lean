import GarrenBoozer.Vacuum.BoozerBoundWitness
import GarrenBoozer.Vacuum.PeriodicTraceRegularity
import GarrenBoozer.Foundations.CompactSpatialDerivativeTraces

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis AddCircle Matrix

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The actual pulled-back Euclidean strength on the original disk. -/
noncomputable def pulledBackStrength (B X : ℝ × Vec3 ℝ → Vec3 ℝ) (δ : ℝ) (p : Vec3 ℝ) : ℝ :=
  let field := B (δ,X (δ,p))
  Real.sqrt (field ⬝ᵥ field)

private theorem fixedBoozerStrength_eq_pullback (B X : ℝ × Vec3 ℝ → Vec3 ℝ)
    (w : Transverse) (p : ℝ × ℝ) :
    fixedBoozerStrength B X w p = pulledBackStrength B X p.1 (transverseSlice p.2 w) := rfl

private theorem transverseSlice_joint_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : Transverse × ℝ => transverseSlice p.2 p.1) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp only [transverseSlice_coordinates]
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.comp contDiff_fst
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.comp contDiff_fst
  · exact contDiff_snd

/-- A periodic function with the manuscript's spatial norm regularity
gives a (C^4) uniform angular trace of its true first strength variation. -/
theorem fixedBoozerVariation_periodicTrace (B X : ℝ × Vec3 ℝ → Vec3 ℝ)
    {s : Set Transverse} (hs : IsOpen s)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (hPeriod : ∀ w ∈ s, ∀ᶠ δ : ℝ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi)) :
    ∃ A : Transverse → ToroidalTrace, ContDiffOn ℝ 4 A s ∧
      ∀ w ∈ s, ∀ t : ℝ, A w (t : AddCircle (2*Real.pi)) =
        Complex.ofReal (familyVariation (fixedBoozerStrength B X w) t) := by
  let F : Transverse × ℝ → ℂ := fun p =>
    Complex.ofReal (deriv (fun δ => pulledBackStrength B X δ (transverseSlice p.2 p.1)) 0)
  have hF : ContDiffOn ℝ (4 : ℕ) F (s ×ˢ (univ : Set ℝ)) := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    have hV := (hStrength p.1 hp.1 p.2).contDiffAt_parameterVariation
    have hSlice := (transverseSlice_joint_contDiff (n := 4)).contDiffAt (x := p)
    have hComp : ContDiffAt ℝ 4 (fun p : Transverse × ℝ =>
        deriv (fun δ => pulledBackStrength B X δ (transverseSlice p.2 p.1)) 0) p :=
      hV.comp (g := fun a => deriv (fun δ => pulledBackStrength B X δ a) 0) p hSlice
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p hComp
  have hl (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      DifferentiableAt ℝ (fixedBoozerStrength B X w) (0,t) := by
    have h := (hStrength w hw t).contDiffAt_joint_two (by decide)
    have hS : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => transverseSlice p.2 w) (0,t) := by
      exact (transverseSlice_joint_contDiff (n := 2)).contDiffAt.comp (0,t)
        (contDiffAt_const.prodMk contDiff_snd.contDiffAt)
    exact (h.comp (0,t) (contDiff_fst.contDiffAt.prodMk hS)).differentiableAt (by norm_num)
  have hEq (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      F (w,t) = Complex.ofReal (familyVariation (fixedBoozerStrength B X w) t) :=
    congrArg Complex.ofReal (hasDerivAt_familyVariation (hl w hw t)).deriv
  have hLift (w : s) : ∃ A : ToroidalTrace, ∀ t : ℝ,
      A (t : AddCircle (2*Real.pi)) = F (w,t) := by
    have hP : Function.Periodic (fun t => F (w,t)) (2*Real.pi) := by
      intro t
      change F (w,t+2*Real.pi) = F (w,t)
      rw [hEq w w.2,hEq w w.2,familyVariation_periodic (hl w w.2) (hPeriod w w.2) t]
    apply continuousTrace_of_periodic (by positivity) ?_ hP
    exact hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨w.2,mem_univ _⟩)
  classical
  choose A hA using hLift
  let T : Transverse → ToroidalTrace := fun w => if hw : w ∈ s then A ⟨w,hw⟩ else 0
  have hT (w : Transverse) (hw : w ∈ s) (t : ℝ) :
      T w (t : AddCircle (2*Real.pi)) = F (w,t) := by
    simpa only [T,dite_eq_left hw] using hA ⟨w,hw⟩ t
  exact ⟨T,contDiffOn_periodicTrace hs hF hT,fun w hw t => (hT w hw t).trans (hEq w hw t)⟩

/-- The original finite spatial norm assumption gives (C^4) for the
genuine first-variation Fourier coefficient in the original disk labels. -/
theorem fixedBoozerStrengthMode_contDiffAt_of_compactTraces (m : ℤ)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} (hs : IsOpen s) (h0s : 0 ∈ s)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (hPeriod : ∀ w ∈ s, ∀ᶠ δ : ℝ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi)) :
    ContDiffAt ℝ 4 (fixedBoozerStrengthMode m B X) 0 := by
  obtain ⟨A,hA,hLift⟩ := fixedBoozerVariation_periodicTrace B X hs hStrength hPeriod
  let L := (fourierCoefficientCLM m : ToroidalTrace →L[ℂ] ℂ).restrictScalars ℝ
  have h0 := hs.mem_nhds h0s
  apply (L.contDiff.contDiffAt.comp (0 : Transverse) (hA.contDiffAt h0)).congr_of_eventuallyEq
  filter_upwards [h0] with w hw
  exact (traceMode_eq_geometricAngularMode m (hLift w hw)).symm

/-- If a transverse derivative of the real first strength variation is
angle-independent, its actual Fourier coefficient vanishes in that
nonzero mode. Differentiation commutes with the compact angular trace
evaluations and the bounded Fourier functional. -/
theorem fixedBoozerStrengthMode_iteratedFDeriv_zero_of_angleIndependent (m : ℤ) (hm : m ≠ 0)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} (hs : IsOpen s) (h0s : 0 ∈ s)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (hPeriod : ∀ w ∈ s, ∀ᶠ δ : ℝ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi))
    {k : ℕ} (hk : k ≤ 4)
    (hQA : ∀ t : ℝ, iteratedFDeriv ℝ k (fun w : Transverse =>
      familyVariation (fixedBoozerStrength B X w) t) 0 =
      iteratedFDeriv ℝ k (fun w : Transverse =>
        familyVariation (fixedBoozerStrength B X w) 0) 0) :
    iteratedFDeriv ℝ k (fixedBoozerStrengthMode m B X) 0 = 0 := by
  obtain ⟨A,hA,hLift⟩ := fixedBoozerVariation_periodicTrace B X hs hStrength hPeriod
  let L := (fourierCoefficientCLM m : ToroidalTrace →L[ℂ] ℂ).restrictScalars ℝ
  have h0 := hs.mem_nhds h0s
  have hReg := hA.contDiffAt h0
  have hMode : fixedBoozerStrengthMode m B X =ᶠ[𝓝 0] L ∘ A := by
    filter_upwards [h0] with w hw
    exact (traceMode_eq_geometricAngularMode m (hLift w hw)).symm
  rw [(hMode.iteratedFDeriv ℝ k).eq_of_nhds,
    L.iteratedFDeriv_comp_left hReg (by exact_mod_cast hk)]
  apply ContinuousMultilinearMap.ext
  intro v
  let trace := iteratedFDeriv ℝ k A 0 v
  have hConst (t : ℝ) : trace (t : AddCircle (2*Real.pi)) = trace ((0 : ℝ) : AddCircle (2*Real.pi)) := by
    let ev (θ : ℝ) : ToroidalTrace →L[ℝ] ℂ :=
      ContinuousMap.evalCLM ℝ (θ : AddCircle (2*Real.pi))
    have hEval (θ : ℝ) : iteratedFDeriv ℝ k (ev θ ∘ A) 0 =
        iteratedFDeriv ℝ k (Complex.ofRealCLM ∘ (fun w : Transverse =>
          familyVariation (fixedBoozerStrength B X w) θ)) 0 := by
      have hEq : ev θ ∘ A =ᶠ[𝓝 0] Complex.ofRealCLM ∘ (fun w : Transverse =>
          familyVariation (fixedBoozerStrength B X w) θ) := by
        filter_upwards [h0] with w hw
        exact hLift w hw θ
      exact (hEq.iteratedFDeriv ℝ k).eq_of_nhds
    have hReal (θ : ℝ) : ContDiffAt ℝ 4
        (fun w : Transverse => familyVariation (fixedBoozerStrength B X w) θ) 0 := by
      have hEq : (fun w : Transverse => familyVariation (fixedBoozerStrength B X w) θ) =ᶠ[𝓝 0]
          Complex.reCLM ∘ ev θ ∘ A := by
        filter_upwards [h0] with w hw
        exact (congrArg Complex.re (hLift w hw θ)).symm
      exact (Complex.reCLM.contDiff.contDiffAt.comp (0 : Transverse)
        ((ev θ).contDiff.contDiffAt.comp (0 : Transverse) hReg)).congr_of_eventuallyEq hEq
    simp_rw [(ev _).iteratedFDeriv_comp_left hReg (by exact_mod_cast hk),
      Complex.ofRealCLM.iteratedFDeriv_comp_left (hReal _) (by exact_mod_cast hk)] at hEval
    have hEval0 := hEval 0
    have hEvalt := hEval t
    rw [hQA t] at hEvalt
    exact congrArg (fun p : Transverse [×k]→L[ℝ] ℂ => p v) (hEvalt.trans hEval0.symm)
  have hTrace : (trace : AddCircle (2*Real.pi) → ℂ) =
      fun _ => trace ((0 : ℝ) : AddCircle (2*Real.pi)) := by
    funext θ
    obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico θ
    exact hConst t
  change fourierCoefficientCLM m trace = 0
  rw [fourierCoefficientCLM_apply,hTrace,fourierCoeff_const]
  simp [hm]

end GarrenBoozer.Vacuum
