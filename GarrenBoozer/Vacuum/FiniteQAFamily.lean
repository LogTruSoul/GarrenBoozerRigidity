import GarrenBoozer.Vacuum.OriginalQATrace
import GarrenBoozer.NearAxis.DiskTaylorInjective

open Filter Topology Set

namespace GarrenBoozer.Vacuum

open Geometry NearAxis MvPolynomial

private theorem ContinuousLinearMap.iteratedFDeriv_comp_right_at
    {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : G} {k : ℕ} (g : G →L[ℝ] E) (hf : ContDiffAt ℝ k f (g x)) :
    iteratedFDeriv ℝ k (f ∘ g) x =
      (iteratedFDeriv ℝ k f (g x)).compContinuousLinearMap (fun _ => g) := by
  obtain ⟨u,hu,hxu,hs⟩ := hf.contDiffOn' le_rfl (by norm_num)
  have hu' : IsOpen (g ⁻¹' u) := hu.preimage g.continuous
  have hs' : ContDiffOn ℝ k f u := by simpa using hs
  have h := g.iteratedFDerivWithin_comp_right hs' hu.uniqueDiffOn hu'.uniqueDiffOn hxu le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu'.uniqueDiffOn (hf.comp x g.contDiff.contDiffAt) hxu,
    iteratedFDerivWithin_eq_iteratedFDeriv hu.uniqueDiffOn hf hxu] at h
  exact h

private theorem transverseSlice_affine (t : ℝ) (w : Transverse) :
    transverseSlice t w = transverseInclusion w + transverseSlice t 0 := by
  simp [transverseSlice]

private theorem iteratedFDeriv_transverseSlice {f : Vec3 ℝ → ℝ} {k : ℕ} {t : ℝ}
    (hf : ContDiffAt ℝ k f (transverseSlice t 0)) :
    iteratedFDeriv ℝ k (fun w : Transverse => f (transverseSlice t w)) 0 =
      (iteratedFDeriv ℝ k f (transverseSlice t 0)).compContinuousLinearMap
        (fun _ => transverseInclusion) := by
  have hAdd : ContDiffAt ℝ k (fun z : Vec3 ℝ => f (z + transverseSlice t 0)) (transverseInclusion 0) := by
    have hF : ContDiffAt ℝ k f (transverseInclusion 0 + transverseSlice t 0) := by
      simpa only [map_zero,zero_add] using hf
    have hShift : ContDiffAt ℝ k (fun z : Vec3 ℝ => z + transverseSlice t 0) (transverseInclusion 0) :=
      contDiffAt_id.add contDiffAt_const
    exact hF.comp (transverseInclusion 0) hShift
  rw [show (fun w : Transverse => f (transverseSlice t w)) =
      ((fun z : Vec3 ℝ => f (z + transverseSlice t 0)) ∘ transverseInclusion) from
    funext fun w => congrArg f (transverseSlice_affine t w)]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right_at transverseInclusion hAdd,
    iteratedFDeriv_comp_add_right,map_zero,zero_add]

private theorem fixedStrength_transverse_derivatives_commute
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {t : ℝ} {k : ℕ} (hk : k ≤ 4)
    (h : CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t 0)) :
    HasDerivAt (fun δ : ℝ => iteratedFDeriv ℝ k (fun w : Transverse =>
      fixedBoozerStrength B X w (δ,t)) 0)
      (iteratedFDeriv ℝ k (fun w : Transverse =>
        deriv (fun δ => fixedBoozerStrength B X w (δ,t)) 0) 0) 0 := by
  let f := pulledBackStrength B X
  let C : (Vec3 ℝ [×k]→L[ℝ] ℝ) →L[ℝ] (Transverse [×k]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => transverseInclusion)
  have hd := h.hasDerivAt_iteratedFDeriv k hk
  have hCL := hasDerivAt_linear_comp (F := Vec3 ℝ [×k]→L[ℝ] ℝ)
    (G := Transverse [×k]→L[ℝ] ℝ) (f := fun δ => iteratedFDeriv ℝ k (f δ) (transverseSlice t 0))
    (δ := 0) C hd
  rw [show C (iteratedFDeriv ℝ k (fun p => deriv (fun δ => f δ p) 0) (transverseSlice t 0)) =
      iteratedFDeriv ℝ k (fun w : Transverse => deriv (fun δ => fixedBoozerStrength B X w (δ,t)) 0) 0
    from (iteratedFDeriv_transverseSlice (h.contDiffAt_parameterVariation.of_le (by exact_mod_cast hk))).symm] at hCL
  apply hCL.congr_of_eventuallyEq
  filter_upwards [h.parameterOpen.mem_nhds h.parameterMember] with δ hδ
  let : CompactSpace h.spatialDomain := h.spatialCompact
  have hₛ := h.data.spatialRegular δ hδ _ (mem_of_mem_nhds h.spatialNeighborhood)
  exact iteratedFDeriv_transverseSlice (hₛ.of_le (by exact_mod_cast hk))

/-- Finite QA imposed on the actual family of transverse strength jets,
before taking a parameter variation. -/
def OriginalBoozerQAThrough (n : ℕ) (B X : ℝ × Vec3 ℝ → Vec3 ℝ) : Prop :=
  ∀ k ≤ n, ∀ t : ℝ, ∀ᶠ δ : ℝ in 𝓝 0,
    iteratedFDeriv ℝ k (fun w : Transverse => fixedBoozerStrength B X w (δ,t)) 0 =
      iteratedFDeriv ℝ k (fun w : Transverse => fixedBoozerStrength B X w (δ,0)) 0

/-- The actual finite QA assumption is equivalent to angular independence
of the ordinary transverse Taylor polynomial in the original labels. -/
theorem originalBoozerQAThrough_iff_diskTaylor {n : ℕ} (hn : n ≤ 4)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ}
    (hStrength : ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t 0)) :
    OriginalBoozerQAThrough n B X ↔
      ∀ t : ℝ, ∀ᶠ δ : ℝ in 𝓝 0,
        diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (δ,t)) n =
          diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (δ,0)) n := by
  constructor
  · intro h t
    have hAll : ∀ᶠ δ : ℝ in 𝓝 0, ∀ k ∈ Finset.range (n+1),
        iteratedFDeriv ℝ k (fun w : Transverse => fixedBoozerStrength B X w (δ,t)) 0 =
          iteratedFDeriv ℝ k (fun w : Transverse => fixedBoozerStrength B X w (δ,0)) 0 :=
      (Filter.eventually_all_finset _).mpr (fun k hk =>
        h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) t)
    filter_upwards [hAll] with δ hd
    unfold diskTaylor
    apply Finset.sum_congr rfl
    intro k hk
    rw [hd k hk]
  · intro h k hk t
    have hSmooth (θ : ℝ) : ∀ᶠ δ : ℝ in 𝓝 0,
        ContDiffAt ℝ n (fun w : Transverse => fixedBoozerStrength B X w (δ,θ)) 0 := by
      let ht := hStrength θ
      let : CompactSpace ht.spatialDomain := ht.spatialCompact
      have hNear : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ ht.parameterDomain :=
        ht.parameterOpen.mem_nhds ht.parameterMember
      filter_upwards [hNear] with δ hδ
      have hsp := ht.data.spatialRegular δ hδ _ (mem_of_mem_nhds ht.spatialNeighborhood)
      have hSlice : ContDiffAt ℝ n (fun w : Transverse => transverseSlice θ w) 0 := by
        exact transverseInclusion.contDiff.contDiffAt.add contDiffAt_const
      exact (hsp.of_le (by exact_mod_cast hn)).comp (g := pulledBackStrength B X δ) 0 hSlice
    filter_upwards [h t,hSmooth t,hSmooth 0] with δ hδ ht h0
    exact diskTaylor_iteratedFDeriv_eq ht h0 hδ hk

/-- Angular independence of the actual first-degree strength jet gives
the reference derivative premise of the original physical witness. -/
theorem OriginalBoozerQAThrough.firstReferenceDerivative {n : ℕ}
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} (h : OriginalBoozerQAThrough n B X)
    (hn : 1 ≤ n) (t : ℝ) (v : Transverse) :
    fderiv ℝ (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 0 v =
      fderiv ℝ (fun w : Transverse => fixedBoozerStrength B X w (0,0)) 0 v := by
  have hEq : ∀ᶠ δ : ℝ in 𝓝 0,
      iteratedFDeriv ℝ 1 (fun w : Transverse => fixedBoozerStrength B X w (δ,t)) 0 =
        iteratedFDeriv ℝ 1 (fun w : Transverse => fixedBoozerStrength B X w (δ,0)) 0 :=
    h 1 hn t
  simpa only [iteratedFDeriv_one_apply] using
    congrArg (fun A : Transverse [×1]→L[ℝ] ℝ => A (fun _ => v)) hEq.self_of_nhds

/-- Exact quasi-axisymmetry on a reference neighborhood supplies the
actual finite pre-variation QA jets of every order. -/
theorem OriginalBoozerQAThrough.of_exact {n : ℕ} {B X : ℝ × Vec3 ℝ → Vec3 ℝ}
    (h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ t : ℝ,
      (fun w : Transverse => fixedBoozerStrength B X w (δ,t)) =ᶠ[𝓝 0]
        (fun w : Transverse => fixedBoozerStrength B X w (δ,0))) :
    OriginalBoozerQAThrough n B X := by
  intro k _ t
  filter_upwards [h] with δ hd
  exact ((hd t).iteratedFDeriv ℝ k).eq_of_nhds

theorem fixedBoozerStrength_periodic_of_chart {B X : ℝ × Vec3 ℝ → Vec3 ℝ}
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (w : Transverse) (δ : ℝ) :
    Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi) := by
  intro t
  have hEq : X (δ,transverseSlice (t+2*Real.pi) w) = X (δ,transverseSlice t w) :=
    hPeriodic (δ,w) t
  dsimp [fixedBoozerStrength]
  rw [hEq]

private theorem firstBoozerVariation_eq_deriv {B X : ℝ × Vec3 ℝ → Vec3 ℝ}
    {s : Set Transverse} (hs : IsOpen s) (h0s : 0 ∈ s)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (t : ℝ) :
    (fun w : Transverse => familyVariation (fixedBoozerStrength B X w) t) =ᶠ[𝓝 0]
      fun w : Transverse => deriv (fun δ => fixedBoozerStrength B X w (δ,t)) 0 := by
  filter_upwards [hs.mem_nhds h0s] with w hw
  have h := (hStrength w hw t).contDiffAt_joint_two (by decide)
  have hS : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => transverseSlice p.2 w) (0,t) := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i <;> simp only [transverseSlice_coordinates]
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiff_snd.contDiffAt
  have hB : DifferentiableAt ℝ (fixedBoozerStrength B X w) (0,t) := by
    let f : ℝ × Vec3 ℝ → ℝ := fun p => pulledBackStrength B X p.1 p.2
    change DifferentiableAt ℝ (f ∘ (fun p : ℝ × ℝ => (p.1,transverseSlice p.2 w))) (0,t)
    exact (h.comp (0,t) (g := f) (contDiff_fst.contDiffAt.prodMk hS)).differentiableAt (by norm_num)
  exact (hasDerivAt_familyVariation hB).deriv.symm

/-- The first variation of the actual finite QA jet has no nonzero
toroidal modes. No estimate or formal coefficient is a premise. -/
theorem fixedBoozerStrengthMode_iteratedFDeriv_zero_of_finite_QA (m : ℤ) (hm : m ≠ 0)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} (hs : IsOpen s) (h0s : 0 ∈ s)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (hPeriod : ∀ w ∈ s, ∀ᶠ δ : ℝ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi))
    {n k : ℕ} (hn : n ≤ 4) (hk : k ≤ n) (hQA : OriginalBoozerQAThrough n B X) :
    iteratedFDeriv ℝ k (fixedBoozerStrengthMode m B X) 0 = 0 := by
  apply fixedBoozerStrengthMode_iteratedFDeriv_zero_of_angleIndependent m hm hs h0s hStrength hPeriod (hk.trans hn)
  intro t
  rw [((firstBoozerVariation_eq_deriv hs h0s hStrength t).iteratedFDeriv ℝ k).eq_of_nhds,
    ((firstBoozerVariation_eq_deriv hs h0s hStrength 0).iteratedFDeriv ℝ k).eq_of_nhds]
  have ht := fixedStrength_transverse_derivatives_commute (hk.trans hn) (hStrength 0 h0s t)
  have h0 := fixedStrength_transverse_derivatives_commute (hk.trans hn) (hStrength 0 h0s 0)
  have hQ : (fun δ : ℝ => iteratedFDeriv ℝ k (fun w : Transverse =>
    fixedBoozerStrength B X w (δ,t)) 0) =ᶠ[𝓝 0] fun δ =>
      iteratedFDeriv ℝ k (fun w : Transverse => fixedBoozerStrength B X w (δ,0)) 0 := hQA k hk t
  exact (ht.congr_of_eventuallyEq hQ.symm).unique h0

/-- Vacuum rigidity with the actual pre-variation finite quasi-axisymmetry
assumption and the spatial strength norm used in the manuscript. -/
theorem VacuumBoozerModeWitness.rigidity_of_finite_QA {m : ℤ} (hm : 2 ≤ m.natAbs)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (h : VacuumBoozerModeWitness m B X relabel phase)
    {s : Set Transverse} (hs : IsOpen s) (h0s : 0 ∈ s)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (hPeriod : ∀ w ∈ s, ∀ᶠ δ : ℝ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi))
    (hQA : OriginalBoozerQAThrough 3 B X) :
    geometricAngularMode m (familyVariation (relabeledGeometricRadius X relabel phase 0)) = 0 ∧
      geometricAngularMode m (familyVariation (relabeledGeometricHeight X relabel phase 0)) = 0 := by
  have hm' : m ≠ 0 := by intro he; simp [he] at hm
  exact h.rigidity hm ((fixedBoozerStrengthMode_contDiffAt_of_compactTraces
    m hs h0s hStrength hPeriod).of_le (by norm_num))
    (fun k hk => fixedBoozerStrengthMode_iteratedFDeriv_zero_of_finite_QA
      m hm' hs h0s hStrength hPeriod (by decide) hk hQA)

private theorem diskTaylor_coeff_eq_of_degree_le (f : Transverse → ℝ) {m n : ℕ}
    {d : Fin 2 →₀ ℕ} (hm : d.degree ≤ m) (hn : d.degree ≤ n) :
    (diskTaylor f m).coeff d = (diskTaylor f n).coeff d := by
  have hCoeff (N : ℕ) (hN : d.degree ≤ N) : (diskTaylor f N).coeff d =
      (C ((d.degree.factorial : ℝ)⁻¹) *
        multilinearDiagonalPolynomial d.degree (iteratedFDeriv ℝ d.degree f 0)).coeff d := by
    rw [diskTaylor,coeff_sum]
    refine Finset.sum_eq_single d.degree (fun k _ hk => ?_) (fun h => ?_)
    · exact ((multilinearDiagonalPolynomial_homogeneous k _).C_mul _).coeff_eq_zero (Ne.symm hk)
    · exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))).elim
  exact (hCoeff m hm).trans (hCoeff n hn).symm

private theorem complexDiskTaylor_coeff_eq_of_degree_le (f : Transverse → ℂ) {m n : ℕ}
    {d : Fin 2 →₀ ℕ} (hm : d.degree ≤ m) (hn : d.degree ≤ n) :
    (complexDiskTaylor f m).coeff d = (complexDiskTaylor f n).coeff d := by
  change (map Complex.ofRealHom (diskTaylor (Complex.reCLM ∘ f) m) +
      C Complex.I * map Complex.ofRealHom (diskTaylor (Complex.imCLM ∘ f) m)).coeff d =
    (map Complex.ofRealHom (diskTaylor (Complex.reCLM ∘ f) n) +
      C Complex.I * map Complex.ofRealHom (diskTaylor (Complex.imCLM ∘ f) n)).coeff d
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul,coeff_map,
    diskTaylor_coeff_eq_of_degree_le (Complex.reCLM ∘ f) hm hn,
    diskTaylor_coeff_eq_of_degree_le (Complex.imCLM ∘ f) hm hn]

/-- Low-order vanishing in the original Boozer labels supplies the
three lower-order constraints in the exact circular meridional metric. -/
theorem VacuumBoozerModeWitness.lower_of_original_variation
    {m : ℤ} {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (h : VacuumBoozerModeWitness m B X relabel phase)
    (hReg : ContDiffAt ℝ 1 (fixedBoozerStrengthMode m B X) 0)
    (hLow : ∀ k ≤ 1, iteratedFDeriv ℝ k (fixedBoozerStrengthMode m B X) 0 = 0) :
    let f := chartStrengthMode m B (relabeledGeometricRadius X relabel phase) (relabeledGeometricHeight X relabel phase)
    let P := complexDiskTaylor f 3
    diskCoeff P 0 0 = 0 ∧ diskCoeff P 1 0 = 0 ∧ diskCoeff P 0 1 = 0 := by
  let f := chartStrengthMode m B (relabeledGeometricRadius X relabel phase) (relabeledGeometricHeight X relabel phase)
  have hEq : complexDiskTaylor f 1 = 0 :=
    (complexDiskTaylor_congr h.relabeledModeEq 1).trans
      (fixedBoozerStrengthTaylor_zero_under_relabeling m 1 h.axisLabel (h.labelRegular.of_le (by norm_num))
        (h.phaseRegular.of_le (by norm_num)) hReg hLow h.originalStrengthRegular h.originalStrengthPeriodic)
  have hc (d : Fin 2 →₀ ℕ) (hD : d.degree ≤ 1) : (complexDiskTaylor f 3).coeff d = 0 := by
    rw [complexDiskTaylor_coeff_eq_of_degree_le f (hD.trans (by decide)) hD,hEq]
    simp
  refine ⟨hc _ ?_,hc _ ?_,hc _ ?_⟩ <;>
    norm_num [meridionalExponent]

/-- The manuscript’s degree-zero and degree-one conditions on the
strength give the lower-order assumptions of the physical estimates. -/
theorem VacuumBoozerModeWitness.lower_of_finite_QA
    {m : ℤ} (hm : m ≠ 0)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (h : VacuumBoozerModeWitness m B X relabel phase)
    {s : Set Transverse} (hs : IsOpen s) (h0s : 0 ∈ s)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (hPeriod : ∀ w ∈ s, ∀ᶠ δ : ℝ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi))
    (hQA : OriginalBoozerQAThrough 1 B X) :
    let f := chartStrengthMode m B (relabeledGeometricRadius X relabel phase) (relabeledGeometricHeight X relabel phase)
    let P := complexDiskTaylor f 3
    diskCoeff P 0 0 = 0 ∧ diskCoeff P 1 0 = 0 ∧ diskCoeff P 0 1 = 0 :=
  h.lower_of_original_variation ((fixedBoozerStrengthMode_contDiffAt_of_compactTraces
    m hs h0s hStrength hPeriod).of_le (by norm_num))
    (fun k hk => fixedBoozerStrengthMode_iteratedFDeriv_zero_of_finite_QA
      m hm hs h0s hStrength hPeriod (by decide) hk hQA)

/-- The three estimates measured in the actual circular meridional
metric, with original-label degree-zero and degree-one QA data. -/
theorem VacuumBoozerModeWitness.bounds_of_finite_QA
    {m : ℤ} (hm : m ≠ 0)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (h : VacuumBoozerModeWitness m B X relabel phase)
    {s : Set Transverse} (hs : IsOpen s) (h0s : 0 ∈ s)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (hPeriod : ∀ w ∈ s, ∀ᶠ δ : ℝ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi))
    (hQA : OriginalBoozerQAThrough 1 B X) :
    let R := relabeledGeometricRadius X relabel phase
    let Z := relabeledGeometricHeight X relabel phase
    let x := (m : ℝ)^2
    let F := geometricAngularMode m (familyVariation (R 0))
    let G := geometricAngularMode m (familyVariation (Z 0))
    let g := diskStrengthJet (complexDiskTaylor (chartStrengthMode m B R Z) 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
    (g.g11 = 0 → x*(x-1)*‖G‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
    optimalSq x F G ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) := by
  obtain ⟨h0,h1,h2⟩ := h.lower_of_finite_QA hm hs h0s hStrength hPeriod hQA
  exact h.bounds h0 h1 h2

/-- Lower bound on the actual joint RMS of any unit displacement in a
nonrigid integer mode, in the circular meridional metric. -/
theorem VacuumBoozerModeWitness.unit_joint_bound
    {m : ℤ} (hm : 2 ≤ m.natAbs)
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (h : VacuumBoozerModeWitness m B X relabel phase) :
    let R := relabeledGeometricRadius X relabel phase
    let Z := relabeledGeometricHeight X relabel phase
    let P := complexDiskTaylor (chartStrengthMode m B R Z) 3
    diskCoeff P 0 0 = 0 → diskCoeff P 1 0 = 0 → diskCoeff P 0 1 = 0 →
    let F := geometricAngularMode m (familyVariation (R 0))
    let G := geometricAngularMode m (familyVariation (Z 0))
    let g := diskStrengthJet P
    Complex.normSq F + Complex.normSq G = 1 →
      12 / Real.sqrt 34 ≤ Real.sqrt (rmsSq (quadraticTrace g) + rmsSq (cubicTrace g)) := by
  intro R Z P h0 h1 h2 F G g hUnit
  have hxZ : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hm)
  have hx : 4 ≤ (m : ℝ)^2 := by
    norm_num at hxZ
    exact_mod_cast hxZ
  have hu := all_modes_bound ((m : ℝ)^2) hx F G
  rw [hUnit,mul_one] at hu
  have hBound := Real.sqrt_le_sqrt (hu.trans (h.bounds h0 h1 h2).2.2)
  rwa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 144),show (144 : ℝ) = 12^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)] at hBound

end GarrenBoozer.Vacuum
