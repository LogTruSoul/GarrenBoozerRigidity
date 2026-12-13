import GarrenBoozer.Pressure.GlobalComparison
import GarrenBoozer.Pressure.PolarizationLimits
import Mathlib.Analysis.Real.Sqrt

namespace GarrenBoozer.Pressure

open Filter
open scoped Topology

noncomputable section

def pressureUnitCost (c x : ℝ) : ℝ := Real.sqrt (pressureUnitSquaredCost c x)
def pressureRadialCost (c x : ℝ) : ℝ := Real.sqrt (pressureRadialSquaredCost c x)

theorem pressure_costs_integer_modes (c : ℝ) (m : ℤ)
    (hm : 3 ≤ m.natAbs) (hp : resonanceQuartic c ((m : ℝ)^2) = 0) :
    116 < pressureUnitCost c ((m : ℝ)^2) ∧
      pressureUnitCost c ((m : ℝ)^2) ≤ pressureRadialCost c ((m : ℝ)^2) := by
  have h := pressureUnitSquaredCost_integer_modes_gt_level c m hm hp
  have hx : 4 ≤ (m : ℝ)^2 := by
    have hn : 2 ≤ m.natAbs := by omega
    have hn' : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hn)
    exact_mod_cast hn'
  have hs := pressurePolarizationSize_ge_one c ((m : ℝ)^2) hx hp
  have hsq : 1 ≤ (pressurePolarizationSize c ((m : ℝ)^2))^2 := by
    nlinarith [sq_nonneg (pressurePolarizationSize c ((m : ℝ)^2)-1)]
  have hpos : 0 ≤ pressureUnitSquaredCost c ((m : ℝ)^2) := by linarith
  exact ⟨Real.lt_sqrt_of_sq_lt h, Real.sqrt_le_sqrt (le_mul_of_one_le_right hpos hsq)⟩

theorem pressure_cost_global_minima_at_opposite_mode_two_roots :
    ∃ a b : ℝ, a < b ∧ resonanceQuartic a 4 = 0 ∧ resonanceQuartic b 4 = 0 ∧
      115.547260 < pressureRadialCost a 4 ∧ pressureRadialCost a 4 < 115.547261 ∧
      24.669679 < pressureUnitCost b 4 ∧ pressureUnitCost b 4 < 24.669680 ∧
      ∀ (m : ℤ) (c : ℝ), 2 ≤ m.natAbs → resonanceQuartic c ((m : ℝ)^2) = 0 →
        pressureRadialCost a 4 ≤ pressureRadialCost c ((m : ℝ)^2) ∧
        pressureUnitCost b 4 ≤ pressureUnitCost c ((m : ℝ)^2) := by
  obtain ⟨a,b,hab,ha,hb,hal,hau,hbl,hbu,hmin⟩ :=
    pressure_squared_cost_global_minima_at_opposite_mode_two_roots
  have ha₀ : 0 ≤ pressureRadialSquaredCost a 4 := by linarith
  have hb₀ : 0 ≤ pressureUnitSquaredCost b 4 := by linarith
  refine ⟨a,b,hab,ha,hb,Real.lt_sqrt_of_sq_lt hal,(Real.sqrt_lt ha₀ (by norm_num)).2 hau,
    Real.lt_sqrt_of_sq_lt hbl,(Real.sqrt_lt hb₀ (by norm_num)).2 hbu,?_⟩
  intro m c hm hc
  obtain ⟨hf,hu⟩ := hmin m c hm hc
  exact ⟨Real.sqrt_le_sqrt hf,Real.sqrt_le_sqrt hu⟩

theorem pressure_cost_ratio (c x : ℝ) (hx : 4 ≤ x) (hp : resonanceQuartic c x = 0)
    (hU : 0 < pressureUnitSquaredCost c x) :
    pressureRadialCost c x / pressureUnitCost c x = polarizationCostRatio c x := by
  have hP : 0 ≤ pressurePolarizationSize c x :=
    (by norm_num : (0:ℝ) ≤ 1).trans (pressurePolarizationSize_ge_one c x hx hp)
  have hB : torsionEntry c ≠ 0 := by simpa [torsionEntry] using pressure_torsion_coefficient_ne_zero c x hx hp
  have hX : x ≠ 0 := by linarith
  unfold pressureRadialCost pressureRadialSquaredCost pressureUnitCost
  rw [Real.sqrt_mul hU.le, Real.sqrt_sq hP, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hU).ne']
  change (x*(torsionEntry c)^2+(radialEntry c x)^2)/(x*(torsionEntry c)^2) =
    1+(radialEntry c x)^2/(x*(torsionEntry c)^2)
  rw [add_div, div_self (mul_ne_zero hX (pow_ne_zero _ hB))]

/-- The actual ratio of the two staged RMS costs along each of the four
resonant branches, sampled at all sufficiently large absolute integer modes. -/
theorem pressure_cost_ratio_natural_modes (i : Fin 4) :
    Tendsto (fun M : ℕ =>
      let x := (M : ℝ)^2
      let c := highResonanceRoot i x
      pressureRadialCost c x / pressureUnitCost c x) atTop
      (𝓝 (if i = 1 ∨ i = 2 then 2 else 1)) := by
  have he : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun ε : ℝ => polarizationCostRatio (highResonanceRoot i (1/ε^2)) (1/ε^2))
      (𝓝[>] (0 : ℝ)) (𝓝 (if i = 1 ∨ i = 2 then 2 else 1)) := by
    by_cases h : i = 1 ∨ i = 2
    · simpa [h] using small_polarization_ratio_limit i h
    · have hl : i = 0 ∨ i = 3 := by fin_cases i <;> simp_all
      simpa [h] using large_polarization_ratio_limit i hl
  have hNat : Tendsto (fun M : ℕ => polarizationCostRatio
      (highResonanceRoot i ((M : ℝ)^2)) ((M : ℝ)^2)) atTop
      (𝓝 (if i = 1 ∨ i = 2 then 2 else 1)) := by
    simpa [Function.comp_def, one_div, inv_pow] using hlim.comp he
  apply Tendsto.congr' _ hNat
  filter_upwards [eventually_ge_atTop (7 : ℕ)] with M hM
  let x := (M : ℝ)^2
  let c := highResonanceRoot i x
  have h7 : (7 : ℝ) ≤ M := by exact_mod_cast hM
  have hx : 49 ≤ x := by dsimp [x]; nlinarith
  have hp : resonanceQuartic c x = 0 := (highResonanceRoot_mem i x hx).2
  have hM₃ : (3 : ℕ) ≤ (M : ℤ).natAbs := by simpa using (show 3 ≤ M by omega)
  have hU := pressureUnitSquaredCost_integer_modes_gt_level c (M : ℤ) hM₃
    (by simpa only [Int.cast_natCast] using hp)
  rw [Int.cast_natCast] at hU
  exact (pressure_cost_ratio c x (by linarith) hp (by linarith [hU])).symm

end
end GarrenBoozer.Pressure
