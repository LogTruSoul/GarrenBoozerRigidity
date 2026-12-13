import GarrenBoozer.Pressure.AsymptoticCostCertificate
import GarrenBoozer.Pressure.PolarizationLimits
import Mathlib.Topology.Algebra.Order.Field

namespace GarrenBoozer.Pressure

open Filter Set
open scoped Topology

noncomputable section

def highPressureCost (i : Fin 4) (ε : ℝ) : ℝ :=
  Real.sqrt (pressureUnitSquaredCost (highResonanceRoot i (1/ε^2)) (1/ε^2))

private theorem sqrt_normalized_limit {ι : Type*} {l : Filter ι}
    (cost e : ι → ℝ) (n : ℕ) (c : ℝ)
    (hc : Tendsto (fun t => (e t)^(2*n)*cost t) l (𝓝 c))
    (he : ∀ᶠ t in l, 0 ≤ e t) :
    Tendsto (fun t => (e t)^n*Real.sqrt (cost t)) l (𝓝 (Real.sqrt c)) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hc
  apply h.congr'
  filter_upwards [he] with t ht
  change Real.sqrt ((e t)^(2*n)*cost t) = _
  rw [mul_comm 2 n, pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg ht _)]

private theorem eventually_on_high_branches (i : Fin 4) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 49 ≤ 1/ε^2 ∧
      resonanceQuartic (highResonanceRoot i (1/ε^2)) (1/ε^2) = 0 := by
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1/14 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hpos,hsmall] with ε he hnear
  have hx : 49 ≤ 1/ε^2 := by
    apply (le_div_iff₀ (pow_pos he 2)).mpr
    have h : ε^2 ≤ (1/14:ℝ)^2 := by gcongr
    linarith
  exact ⟨he,hx,(highResonanceRoot_mem i (1/ε^2) hx).2⟩

private theorem small_squared_limit (i : Fin 4) (r : ℝ)
    (hr : Tendsto (fun ε : ℝ => ε*highResonanceRoot i (1/ε^2)) (𝓝[>] (0 : ℝ)) (𝓝 r)) :
    Tendsto (fun ε : ℝ => ε^14*pressureUnitSquaredCost (highResonanceRoot i (1/ε^2)) (1/ε^2))
      (𝓝[>] (0 : ℝ)) (𝓝 (1000/49)) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := smallAsymptoticNumerator_continuous.continuousAt.tendsto.comp (hr.prodMk_nhds he)
  have hd := smallAsymptoticDenominator_continuous.continuousAt.tendsto.comp (hr.prodMk_nhds he)
  rw [smallAsymptoticNumerator_zero] at hn
  rw [smallAsymptoticDenominator_zero] at hd
  have hs := asymptoticScaleOne_pos.ne'
  have hlim := hn.div hd (mul_ne_zero (by norm_num) hs)
  rw [mul_div_mul_right _ _ hs] at hlim
  apply hlim.congr'
  filter_upwards [eventually_on_high_branches i] with ε ⟨hε,_,hq⟩
  let c := highResonanceRoot i (1/ε^2)
  have hc : (ε*c)/ε = c := mul_div_cancel_left₀ _ hε.ne'
  have h0 : smallScale (ε*c) ε = 0 := by
    rw [smallScale_eq _ _ hε.ne', hc, hq, mul_zero]
  change smallAsymptoticNumerator (ε*c) ε / smallAsymptoticDenominator (ε*c) ε =
    ε^14*pressureUnitSquaredCost c (1/ε^2)
  have h := pressure_unit_squared_small_scaling (ε*c) ε hε.ne' h0
  rw [hc] at h
  exact h.symm

private theorem large_squared_limit (i : Fin 4) (r : ℝ) (hquad : 24*r^2+4*r-1 = 0)
    (hr : Tendsto (fun ε : ℝ => ε^2*highResonanceRoot i (1/ε^2)) (𝓝[>] (0 : ℝ)) (𝓝 r)) :
    Tendsto (fun ε : ℝ => ε^16*pressureUnitSquaredCost (highResonanceRoot i (1/ε^2)) (1/ε^2))
      (𝓝[>] (0 : ℝ)) (𝓝 (9/8)) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := largeAsymptoticNumerator_continuous.continuousAt.tendsto.comp (hr.prodMk_nhds he)
  have hd := largeAsymptoticDenominator_continuous.continuousAt.tendsto.comp (hr.prodMk_nhds he)
  rw [largeAsymptoticNumerator_zero r hquad] at hn
  rw [largeAsymptoticDenominator_zero r hquad] at hd
  have hs := (asymptoticScaleTwo_pos r hquad).ne'
  have hlim := hn.div hd (mul_ne_zero (by norm_num) hs)
  rw [mul_div_mul_right _ _ hs] at hlim
  apply hlim.congr'
  filter_upwards [eventually_on_high_branches i] with ε ⟨hε,_,_⟩
  let c := highResonanceRoot i (1/ε^2)
  have hc : (ε^2*c)/ε^2 = c := mul_div_cancel_left₀ _ (pow_ne_zero _ hε.ne')
  change largeAsymptoticNumerator (ε^2*c) ε / largeAsymptoticDenominator (ε^2*c) ε =
    ε^16*pressureUnitSquaredCost c (1/ε^2)
  have h := pressure_unit_squared_large_scaling (ε^2*c) ε hε.ne'
  rw [hc] at h
  exact h.symm

/-- The two linear-in-mode resonance branches have the same seventh-order
coefficient in the cubic breaking cost. -/
theorem small_branch_cost_asymptotic (i : Fin 4) (hi : i = 1 ∨ i = 2) :
    Tendsto (fun ε : ℝ => ε^7*highPressureCost i ε) (𝓝[>] (0 : ℝ))
      (𝓝 (10*Real.sqrt 10/7)) := by
  have h : Tendsto (fun ε : ℝ => ε^14*pressureUnitSquaredCost (highResonanceRoot i (1/ε^2)) (1/ε^2))
      (𝓝[>] (0 : ℝ)) (𝓝 (1000/49)) := by
    rcases hi with rfl | rfl
    · exact small_squared_limit _ _ negative_small_branch_limit
    · exact small_squared_limit _ _ positive_small_branch_limit
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ε :=
    (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).mono fun _ hx => hx.le
  have hs : Real.sqrt (1000/49 : ℝ) = 10*Real.sqrt 10/7 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  simpa only [highPressureCost,hs,id_eq] using sqrt_normalized_limit
    (fun ε : ℝ => pressureUnitSquaredCost (highResonanceRoot i (1/ε^2)) (1/ε^2)) id 7 (1000/49) h hpos

/-- The two quadratic-in-mode branches have the same eighth-order coefficient. -/
theorem large_branch_cost_asymptotic (i : Fin 4) (hi : i = 0 ∨ i = 3) :
    Tendsto (fun ε : ℝ => ε^8*highPressureCost i ε) (𝓝[>] (0 : ℝ))
      (𝓝 (3*Real.sqrt 2/4)) := by
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have h : Tendsto (fun ε : ℝ => ε^16*pressureUnitSquaredCost (highResonanceRoot i (1/ε^2)) (1/ε^2))
      (𝓝[>] (0 : ℝ)) (𝓝 (9/8)) := by
    rcases hi with rfl | rfl
    · exact large_squared_limit _ _ (by nlinarith only [ht]) negative_large_branch_limit
    · exact large_squared_limit _ _ (by nlinarith only [ht]) positive_large_branch_limit
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ε :=
    (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).mono fun _ hx => hx.le
  have hs : Real.sqrt (9/8 : ℝ) = 3*Real.sqrt 2/4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simpa only [highPressureCost,hs,id_eq] using sqrt_normalized_limit
    (fun ε : ℝ => pressureUnitSquaredCost (highResonanceRoot i (1/ε^2)) (1/ε^2)) id 8 (9/8) h hpos

private theorem natural_mode_scaling (f : ℝ → ℝ) (k : ℕ) (a : ℝ)
    (h : Tendsto (fun ε : ℝ => ε^k*f (1/ε^2)) (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    Tendsto (fun M : ℕ => f ((M : ℝ)^2)/(M : ℝ)^k) atTop (𝓝 a) := by
  have hnum : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp hnum
  simpa [Function.comp_def, one_div, inv_pow, div_eq_mul_inv, mul_comm] using h.comp he

/-- Proposition 2's two breaking costs, sampled at every large absolute integer mode. -/
theorem small_branch_cost_natural_modes (i : Fin 4) (hi : i = 1 ∨ i = 2) :
    Tendsto (fun M : ℕ =>
      Real.sqrt (pressureUnitSquaredCost (highResonanceRoot i ((M : ℝ)^2)) ((M : ℝ)^2))/(M : ℝ)^7)
      atTop (𝓝 (10*Real.sqrt 10/7)) := by
  apply natural_mode_scaling (fun x => Real.sqrt (pressureUnitSquaredCost (highResonanceRoot i x) x)) 7
  simpa only [highPressureCost] using small_branch_cost_asymptotic i hi

theorem large_branch_cost_natural_modes (i : Fin 4) (hi : i = 0 ∨ i = 3) :
    Tendsto (fun M : ℕ =>
      Real.sqrt (pressureUnitSquaredCost (highResonanceRoot i ((M : ℝ)^2)) ((M : ℝ)^2))/(M : ℝ)^8)
      atTop (𝓝 (3*Real.sqrt 2/4)) := by
  apply natural_mode_scaling (fun x => Real.sqrt (pressureUnitSquaredCost (highResonanceRoot i x) x)) 8
  simpa only [highPressureCost] using large_branch_cost_asymptotic i hi

theorem resonance_parameters_natural_modes :
    Tendsto (fun M : ℕ => highResonanceRoot 1 ((M : ℝ)^2)/(M : ℝ)) atTop (𝓝 (-1/4)) ∧
    Tendsto (fun M : ℕ => highResonanceRoot 2 ((M : ℝ)^2)/(M : ℝ)) atTop (𝓝 (1/4)) ∧
    Tendsto (fun M : ℕ => highResonanceRoot 0 ((M : ℝ)^2)/(M : ℝ)^2)
      atTop (𝓝 ((-1-Real.sqrt 7)/12)) ∧
    Tendsto (fun M : ℕ => highResonanceRoot 3 ((M : ℝ)^2)/(M : ℝ)^2)
      atTop (𝓝 ((-1+Real.sqrt 7)/12)) := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := natural_mode_scaling (highResonanceRoot 1) 1 (-1/4)
      (by simpa only [pow_one] using negative_small_branch_limit)
    simpa only [pow_one] using h
  · have h := natural_mode_scaling (highResonanceRoot 2) 1 (1/4)
      (by simpa only [pow_one] using positive_small_branch_limit)
    simpa only [pow_one] using h
  · exact natural_mode_scaling (highResonanceRoot 0) 2 _ negative_large_branch_limit
  · exact natural_mode_scaling (highResonanceRoot 3) 2 _ positive_large_branch_limit

end
end GarrenBoozer.Pressure
