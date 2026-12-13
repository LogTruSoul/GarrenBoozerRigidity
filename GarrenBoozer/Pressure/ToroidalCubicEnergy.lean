import GarrenBoozer.NearAxis.FourierSupport
import GarrenBoozer.NearAxis.WeakTaylor
import GarrenBoozer.Pressure.SharpCubic
import Mathlib.Analysis.Calculus.Taylor

namespace GarrenBoozer.Pressure

open MeasureTheory AddCircle NearAxis Filter
open scoped ComplexConjugate BigOperators Topology

noncomputable section

/-- The contribution from a nonzero conjugate frequency pair to Parseval
for a real-valued continuous signal. Haar measure has mass one. -/
theorem twice_sq_fourierCoeff_le_real_energy {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (hf : ∀ θ, conj (f θ) = f θ) (m : ℤ) (hm : m ≠ 0) :
    2 * ‖fourierCoeff (f : AddCircle T → ℂ) m‖^2 ≤
      ∫ θ, ‖f θ‖^2 ∂haarAddCircle := by
  have hLp : MemLp (f : AddCircle T → ℂ) 2 haarAddCircle :=
    f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhas : HasSum (fun n : ℤ => ‖fourierCoeff (f : AddCircle T → ℂ) n‖^2)
      (∫ θ, ‖f θ‖^2 ∂haarAddCircle) := by
    have hsum := hasSum_sq_fourierCoeff hLp.toLp
    have hc (n : ℤ) : fourierCoeff hLp.toLp n = fourierCoeff (f : AddCircle T → ℂ) n :=
      congrFun (fourierCoeff_congr_ae hLp.coeFn_toLp) _
    simp only [hc] at hsum
    convert hsum using 1
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with θ hθ
    rw [hθ]
  have hdiff : -m ≠ m := by omega
  have hle := hhas.summable.sum_le_tsum ({-m,m} : Finset ℤ)
    (fun i _ => sq_nonneg ‖fourierCoeff (f : AddCircle T → ℂ) i‖)
  rw [hhas.tsum_eq, Finset.sum_insert (by simpa using hdiff), Finset.sum_singleton,
    fourierCoeff_neg_of_real _ hf, Complex.norm_conj] at hle
  linarith

/-- Squared toroidal energy of four real Gram coordinates in the
single-positive-coefficient normalization of the pressure bound. -/
def toroidalCubicGramEnergy {T : ℝ} [Fact (0 < T)]
    (g : Fin 4 → C(AddCircle T, ℂ)) : ℝ :=
  (∑ j, ∫ θ, ‖g j θ‖^2 ∂haarAddCircle)/32

theorem toroidalCubicGramEnergy_eq_half_strength {T : ℝ} [Fact (0 < T)]
    (g : Fin 4 → C(AddCircle T, ℂ)) (z : AddCircle T → Coefficients)
    (hg : ∀ j θ, g j θ = cubicCoordinates (z θ) j) :
    toroidalCubicGramEnergy g = (∫ θ, strengthSq (z θ) ∂haarAddCircle)/2 := by
  have hi (j : Fin 4) : Integrable (fun θ => ‖g j θ‖^2) (haarAddCircle (T := T)) :=
    ((g j).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (θ : AddCircle T) :
      ∑ j, ‖g j θ‖^2 = 16*strengthSq (z θ) := by
    simp only [hg]
    rw [← EuclideanSpace.norm_sq_eq, strengthSq_coordinates]
    ring
  rw [toroidalCubicGramEnergy, ← integral_finsetSum Finset.univ (fun j _ => hi j)]
  simp_rw [he]
  rw [integral_const_mul]
  ring

theorem cubicGram_mode_sq_le_total {T : ℝ} [Fact (0 < T)]
    (g : Fin 4 → C(AddCircle T, ℂ)) (hg : ∀ j φ, conj (g j φ) = g j φ)
    (n : ℤ) (hn : n ≠ 0) :
    ‖(WithLp.toLp 2 (fun j => fourierCoeff (g j : AddCircle T → ℂ) n) :
      EuclideanSpace ℂ (Fin 4))‖^2/16 ≤ toroidalCubicGramEnergy g := by
  rw [EuclideanSpace.norm_sq_eq, toroidalCubicGramEnergy]
  change (∑ j, ‖fourierCoeff (g j : AddCircle T → ℂ) n‖^2)/16 ≤ _
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => twice_sq_fourierCoeff_le_real_energy (g j) (hg j) n hn)
  rw [← Finset.mul_sum] at h
  linarith

def cubicGramModeSq {T : ℝ} [Fact (0 < T)] (g : Fin 4 → C(AddCircle T, ℂ)) (n : ℤ) : ℝ :=
  ‖(WithLp.toLp 2 (fun j => fourierCoeff (g j : AddCircle T → ℂ) n) :
    EuclideanSpace ℂ (Fin 4))‖^2/16

theorem cubicGramModeSq_eq_strength {T : ℝ} [Fact (0 < T)]
    (g z : Fin 4 → C(AddCircle T, ℂ))
    (hg : ∀ j θ, g j θ = cubicCoordinates (fun i => z i θ) j) (n : ℤ) :
    cubicGramModeSq g n = strengthSq (fun j => fourierCoeff (z j : AddCircle T → ℂ) n) := by
  let a (j : Fin 4) := fourierCoeff (z j : AddCircle T → ℂ) n
  have hi (j : Fin 4) : Integrable (z j : AddCircle T → ℂ) haarAddCircle :=
    (z j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₀ : ⇑(g 0) = fun θ => 2*z 0 θ := by
    funext θ
    simpa [cubicCoordinates] using hg 0 θ
  have h₁ : ⇑(g 1) = (z 0 : AddCircle T → ℂ) + z 2 := by
    funext θ
    simpa [cubicCoordinates] using hg 1 θ
  have h₂ : ⇑(g 2) = (z 1 : AddCircle T → ℂ) + z 3 := by
    funext θ
    simpa [cubicCoordinates] using hg 2 θ
  have h₃ : ⇑(g 3) = fun θ => 2*z 3 θ := by
    funext θ
    simpa [cubicCoordinates] using hg 3 θ
  have h : (WithLp.toLp 2 (fun j => fourierCoeff (g j : AddCircle T → ℂ) n) :
      EuclideanSpace ℂ (Fin 4)) = cubicCoordinates a := by
    ext j
    fin_cases j <;> simp [a, cubicCoordinates, h₀,h₁,h₂,h₃, fourierCoeff.const_mul,
      fourierCoeff.add (hi 0) (hi 2), fourierCoeff.add (hi 1) (hi 3)]
  rw [cubicGramModeSq, h, strengthSq_coordinates]

theorem cubicGram_angleConstant_of_zero_modes {T : ℝ} [Fact (0 < T)]
    (g : Fin 4 → C(AddCircle T, ℂ)) (h : ∀ n ≠ 0, cubicGramModeSq g n = 0) :
    ∀ j θ, g j θ = g j 0 := by
  have hz (j : Fin 4) (n : ℤ) (hn : n ∉ ({0} : Finset ℤ)) :
      fourierCoeff (g j : AddCircle T → ℂ) n = 0 := by
    have he := h n (by simpa using hn)
    let v : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2
      (fun i => fourierCoeff (g i : AddCircle T → ℂ) n)
    change ‖v‖^2/16 = 0 at he
    have hnorm : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    have hv : v = 0 := norm_eq_zero.mp hnorm
    have hj := congrArg (fun w : EuclideanSpace ℂ (Fin 4) => w j) hv
    simpa [v] using hj
  intro j θ
  have hconst (x : AddCircle T) : g j x = fourierCoeff (g j : AddCircle T → ℂ) 0 := by
    simpa using reconstruct_of_fourier_support (g j) {0} (hz j) x
  exact (hconst θ).trans (hconst 0).symm

/-- A first-order nonzero mode dominates any finite quadratic lower bound.
When the first mode energies vanish, the quadratic estimate on one
specified mode yields the same lower bound for the total energy. -/
theorem totalCubicEnergy_eventually_lower {T : ℝ} [Fact (0 < T)]
    (g : ℝ → Fin 4 → C(AddCircle T, ℂ)) (hg : ∀ δ j φ, conj (g δ j φ) = g δ j φ)
    (n : ℤ) (hn : n ≠ 0) (v : ℤ → ℝ) (hv : ∀ j, 0 ≤ v j) (q C : ℝ)
    (hLinear : ∀ j ≠ 0, Tendsto (fun δ => cubicGramModeSq (g δ) j / δ^2)
      (𝓝[≠] 0) (𝓝 (v j)))
    (hQuadratic : (∀ j ≠ 0, v j = 0) → Tendsto
      (fun δ => cubicGramModeSq (g δ) n / δ^4) (𝓝[≠] 0) (𝓝 q))
    (hBound : (∀ j ≠ 0, v j = 0) → C ≤ q) :
    ∀ c < C, ∀ᶠ δ in 𝓝[≠] 0, c*δ^4 ≤ toroidalCubicGramEnergy (g δ) := by
  intro c hc
  have hne : ∀ᶠ δ : ℝ in 𝓝[≠] 0, δ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with δ hδ
    simpa using hδ
  by_cases hV : ∀ j ≠ 0, v j = 0
  · have hnear := (tendsto_order.mp (hQuadratic hV)).1 c (hc.trans_le (hBound hV))
    filter_upwards [hne, hnear] with δ hδ hnear
    have hpos : 0 < δ^4 := by positivity
    exact ((lt_div_iff₀ hpos).mp hnear).le.trans
      (cubicGram_mode_sq_le_total (g δ) (hg δ) n hn)
  · push Not at hV
    obtain ⟨j,hj,hvj⟩ := hV
    have hmode δ : cubicGramModeSq (g δ) j ≤ toroidalCubicGramEnergy (g δ) :=
      cubicGram_mode_sq_le_total (g δ) (hg δ) j hj
    have hnonneg δ : 0 ≤ cubicGramModeSq (g δ) j := by
      unfold cubicGramModeSq
      positivity
    by_cases hc₀ : 0 < c
    · have hp : 0 < v j := lt_of_le_of_ne (hv j) hvj.symm
      have hnear := (tendsto_order.mp (hLinear j hj)).1 (v j/2) (by linarith)
      have hsmall : ∀ᶠ δ : ℝ in 𝓝[≠] 0, δ^2 < v j/(2*c) := by
        have hpow : Tendsto (fun δ : ℝ => δ^2) (𝓝[≠] 0) (𝓝 0) := by
          simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
        exact (tendsto_order.mp hpow).2 _ (by positivity)
      filter_upwards [hne,hnear,hsmall] with δ hδ hnear hsmall
      have hpos : 0 < δ^2 := by positivity
      have hmul := (lt_div_iff₀ (by positivity : 0 < 2*c)).mp hsmall
      have hscale : c*δ^2 < v j/2 := by linarith
      have hlt := (mul_lt_mul_of_pos_right hscale hpos).trans ((lt_div_iff₀ hpos).mp hnear)
      have hEq : c*δ^2*δ^2 = c*δ^4 := by ring
      exact (hEq ▸ hlt.le).trans (hmode δ)
    · exact Eventually.of_forall fun δ => (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc₀)
        (by positivity)).trans ((hnonneg δ).trans (hmode δ))

theorem totalCubicEnergy_eventually_lower_of_variations {T : ℝ} [Fact (0 < T)]
    (g : ℝ → Fin 4 → C(AddCircle T, ℂ)) (hg : ∀ δ j φ, conj (g δ j φ) = g δ j φ)
    (g₁ g₂ : Fin 4 → C(AddCircle T, ℂ)) (n : ℤ) (hn : n ≠ 0) (C : ℝ)
    (hLinear : ∀ j ≠ 0, Tendsto (fun δ => cubicGramModeSq (g δ) j / δ^2)
      (𝓝[≠] 0) (𝓝 (cubicGramModeSq g₁ j)))
    (hQuadratic : (∀ j θ, g₁ j θ = g₁ j 0) → Tendsto
      (fun δ => cubicGramModeSq (g δ) n / δ^4) (𝓝[≠] 0) (𝓝 (cubicGramModeSq g₂ n)))
    (hBound : (∀ j θ, g₁ j θ = g₁ j 0) → C ≤ cubicGramModeSq g₂ n) :
    ∀ c < C, ∀ᶠ δ in 𝓝[≠] 0, c*δ^4 ≤ toroidalCubicGramEnergy (g δ) := by
  apply totalCubicEnergy_eventually_lower g hg n hn (cubicGramModeSq g₁)
    (fun j => by unfold cubicGramModeSq; positivity) _ C hLinear
  · exact fun h => hQuadratic (cubicGram_angleConstant_of_zero_modes g₁ h)
  · exact fun h => hBound (cubicGram_angleConstant_of_zero_modes g₁ h)

private theorem tendsto_scaled_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0) :
    Tendsto (fun δ : ℝ => (δ^2)⁻¹ • f δ) (𝓝[≠] 0)
      (𝓝 ((1/2 : ℝ) • iteratedDeriv 2 f 0)) := by
  obtain ⟨s, hs, hsDiff⟩ := hf.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let u := Metric.ball (0 : ℝ) r
  have hu : IsOpen u := Metric.isOpen_ball
  have hmem : 0 ∈ u := Metric.mem_ball_self hr
  have hD := taylor_tendsto (convex_ball (0 : ℝ) r) hmem (hsDiff.mono hsub)
  rw [hu.nhdsWithin_eq hmem] at hD
  have hTaylor (δ : ℝ) : taylorWithinEval f 2 u 0 δ =
      δ^2 • ((1/2 : ℝ) • iteratedDeriv 2 f 0) := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0]
    rw [iteratedDerivWithin_of_isOpen hu hmem, iteratedDerivWithin_of_isOpen hu hmem]
    norm_num [h₀,h₁, iteratedDeriv_one, smul_smul, mul_comm]
  have hne : ∀ᶠ δ : ℝ in 𝓝[≠] 0, δ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with δ hδ
    simpa using hδ
  let w := (1/2 : ℝ) • iteratedDeriv 2 f 0
  have hD' : Tendsto (fun δ : ℝ => (δ^2)⁻¹ • (f δ - taylorWithinEval f 2 u 0 δ))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_zero] using hD.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hr' := hD'.add (tendsto_const_nhds (x := w))
  rw [zero_add] at hr'
  apply hr'.congr'
  filter_upwards [hne] with δ hδ
  have hscale : (δ^2)⁻¹ * (δ^2 * (1/2 : ℝ)) = 1/2 := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ), one_mul]
  simp only [hTaylor, smul_sub, smul_smul, w, hscale, sub_add_cancel]

private theorem cubicGramModeSq_limit_scaled {T : ℝ} [Fact (0 < T)]
    {g : ℝ → Fin 4 → C(AddCircle T, ℂ)} {a : Fin 4 → C(AddCircle T, ℂ)}
    (n : ℤ) (k : ℕ)
    (h : ∀ j, Tendsto (fun δ : ℝ => (δ^k)⁻¹ • g δ j) (𝓝[≠] 0) (𝓝 (a j))) :
    Tendsto (fun δ : ℝ => cubicGramModeSq (g δ) n / δ^(k*2))
      (𝓝[≠] 0) (𝓝 (cubicGramModeSq a n)) := by
  let L := (fourierCoefficientCLM (T := T) n).restrictScalars ℝ
  have hl (j : Fin 4) : Tendsto (fun δ : ℝ => (δ^k)⁻¹ • L (g δ j))
      (𝓝[≠] 0) (𝓝 (L (a j))) := by
    simpa only [Function.comp_def, map_smul] using (L.continuous.tendsto _).comp (h j)
  have hlim := (tendsto_finsetSum (s := Finset.univ)
    (fun j _ => (hl j).norm.pow 2)).div_const (16 : ℝ)
  have henergy (u : Fin 4 → C(AddCircle T, ℂ)) :
      cubicGramModeSq u n = (∑ j, ‖L (u j)‖^2)/16 := by
    rw [cubicGramModeSq, EuclideanSpace.norm_sq_eq]
    simp [L, fourierCoefficientCLM_apply]
  rw [henergy a]
  apply hlim.congr
  intro δ
  have hscale : |(δ^k)⁻¹|^2 = (δ^(k*2))⁻¹ := by
    rw [abs_inv, inv_pow, sq_abs, pow_mul]
  simp only [henergy, norm_smul, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs, hscale]
  ring

/-- A C² centered Gram trace satisfies the total energy bound whenever the
selected quadratic mode has that bound in the case of zero first variation. -/
theorem totalCubicEnergy_eventually_lower_of_contDiffAt {T : ℝ} [Fact (0 < T)]
    (g : ℝ → Fin 4 → C(AddCircle T, ℂ)) (hg : ∀ δ j φ, conj (g δ j φ) = g δ j φ)
    (hReg : ∀ j, ContDiffAt ℝ 2 (fun δ => g δ j) 0)
    (hRef : ∀ j, g 0 j = 0) (n : ℤ) (hn : n ≠ 0) (C : ℝ)
    (hFirstMean : ∀ j, fourierCoeff (⇑(deriv (fun δ => g δ j) 0)) 0 = 0)
    (hBound : (∀ j, deriv (fun δ => g δ j) 0 = 0) →
      C ≤ cubicGramModeSq (fun j => (1/2 : ℝ) • iteratedDeriv 2 (fun δ => g δ j) 0) n) :
    ∀ c < C, ∀ᶠ δ in 𝓝[≠] 0, c*δ^4 ≤ toroidalCubicGramEnergy (g δ) := by
  let g₁ (j : Fin 4) := deriv (fun δ => g δ j) 0
  let g₂ (j : Fin 4) := (1/2 : ℝ) • iteratedDeriv 2 (fun δ => g δ j) 0
  have hfirst (j : Fin 4) : Tendsto (fun δ : ℝ => (δ^1)⁻¹ • g δ j) (𝓝[≠] 0) (𝓝 (g₁ j)) := by
    have hd := ((hReg j).differentiableAt (by norm_num)).hasDerivAt.tendsto_slope
    refine hd.congr ?_
    intro δ
    simp [slope_def_module, hRef j]
  have hzero (h : ∀ j θ, g₁ j θ = g₁ j 0) (j : Fin 4) : g₁ j = 0 := by
    have he : ⇑(g₁ j) = fun _ => g₁ j 0 := funext (h j)
    have hh := hFirstMean j
    change fourierCoeff (g₁ j : AddCircle T → ℂ) 0 = 0 at hh
    rw [he] at hh
    simp [fourierCoeff] at hh
    ext θ
    exact (h j θ).trans hh
  apply totalCubicEnergy_eventually_lower_of_variations g hg g₁ g₂ n hn C
  · intro j _
    simpa using cubicGramModeSq_limit_scaled j 1 hfirst
  · intro h
    exact cubicGramModeSq_limit_scaled n 2 (fun j => tendsto_scaled_second (hReg j) (hRef j) (hzero h j))
  · intro h
    exact hBound (hzero h)

end

end GarrenBoozer.Pressure
