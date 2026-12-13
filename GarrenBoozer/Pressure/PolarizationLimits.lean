import GarrenBoozer.Pressure.AsymptoticBranches
import Mathlib.Topology.Algebra.Field

namespace GarrenBoozer.Pressure

open Filter Set
open scoped Topology

noncomputable section

/-- The two entries of eq. (pressure-linear-row), after replacing (d^2=-x). -/
def radialEntry (c x : ℝ) : ℝ := -2*(84*c+63*x+79)/21
def torsionEntry (c : ℝ) : ℝ := 2*(84*c+43)/7

def polarizationCostRatio (c x : ℝ) : ℝ :=
  1+(radialEntry c x)^2/(x*(torsionEntry c)^2)

private def smallRatio (p : ℝ × ℝ) : ℝ :=
  1+(-2*(84*p.1*p.2+63+79*p.1^2)/21)^2/(2*(84*p.2+43*p.1)/7)^2

private def largeRatio (p : ℝ × ℝ) : ℝ :=
  1+p.1^2*(-2*(84*p.2+63+79*p.1^2)/21)^2/(2*(84*p.2+43*p.1^2)/7)^2

private theorem smallRatio_identity (ε c : ℝ) (he : ε ≠ 0) :
    smallRatio (ε,ε*c) = polarizationCostRatio c (1/ε^2) := by
  have ha : -2*(84*ε*(ε*c)+63+79*ε^2)/21 = ε^2*radialEntry c (1/ε^2) := by
    unfold radialEntry
    field_simp
  have hb : 2*(84*(ε*c)+43*ε)/7 = ε*torsionEntry c := by unfold torsionEntry; ring
  unfold smallRatio polarizationCostRatio
  dsimp
  rw [ha,hb]
  by_cases h : torsionEntry c = 0
  · simp [h]
  field_simp

private theorem largeRatio_identity (ε c : ℝ) (he : ε ≠ 0) :
    largeRatio (ε,ε^2*c) = polarizationCostRatio c (1/ε^2) := by
  have ha : -2*(84*(ε^2*c)+63+79*ε^2)/21 = ε^2*radialEntry c (1/ε^2) := by
    unfold radialEntry
    field_simp
  have hb : 2*(84*(ε^2*c)+43*ε^2)/7 = ε^2*torsionEntry c := by unfold torsionEntry; ring
  unfold largeRatio polarizationCostRatio
  dsimp
  rw [ha,hb]
  by_cases h : torsionEntry c = 0
  · simp [h]
  field_simp

private theorem small_ratio_limit (c : ℝ → ℝ) (r : ℝ) (hr : r = -1/4 ∨ r = 1/4)
    (hc : Tendsto (fun ε => ε*c ε) (𝓝[>] (0 : ℝ)) (𝓝 r)) :
    Tendsto (fun ε => polarizationCostRatio (c ε) (1/ε^2)) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn : (2*(84*r+43*0)/7 : ℝ)^2 ≠ 0 := by
    rcases hr with rfl | rfl <;> norm_num
  have hcont : ContinuousAt smallRatio (0,r) := by
    unfold smallRatio
    have ha : ContinuousAt (fun p : ℝ × ℝ => (-2*(84*p.1*p.2+63+79*p.1^2)/21)^2)
        ((0:ℝ),r) := by fun_prop
    have hb : ContinuousAt (fun p : ℝ × ℝ => (2*(84*p.2+43*p.1)/7)^2)
        ((0:ℝ),r) := by fun_prop
    exact continuousAt_const.add (ha.div hb hn)
  have hlim : smallRatio (0,r) = 2 := by
    rcases hr with rfl | rfl <;> norm_num [smallRatio]
  have ht := hcont.tendsto.comp (he.prodMk_nhds hc)
  rw [hlim] at ht
  apply Tendsto.congr' _ ht
  filter_upwards [show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin] with ε hε
  exact smallRatio_identity ε (c ε) hε.ne'

private theorem large_ratio_limit (c : ℝ → ℝ) (r : ℝ) (hr : r ≠ 0)
    (hc : Tendsto (fun ε => ε^2*c ε) (𝓝[>] (0 : ℝ)) (𝓝 r)) :
    Tendsto (fun ε => polarizationCostRatio (c ε) (1/ε^2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn : (2*(84*r+43*0^2)/7 : ℝ)^2 ≠ 0 := by
    exact pow_ne_zero _ (by intro h; apply hr; linarith)
  have hcont : ContinuousAt largeRatio (0,r) := by
    unfold largeRatio
    have ha : ContinuousAt (fun p : ℝ × ℝ => p.1^2*(-2*(84*p.2+63+79*p.1^2)/21)^2)
        ((0:ℝ),r) := by fun_prop
    have hb : ContinuousAt (fun p : ℝ × ℝ => (2*(84*p.2+43*p.1^2)/7)^2)
        ((0:ℝ),r) := by fun_prop
    exact continuousAt_const.add (ha.div hb hn)
  have hlim : largeRatio (0,r) = 1 := by simp [largeRatio]
  have ht := hcont.tendsto.comp (he.prodMk_nhds hc)
  rw [hlim] at ht
  apply Tendsto.congr' _ ht
  filter_upwards [show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin] with ε hε
  exact largeRatio_identity ε (c ε) hε.ne'

theorem small_polarization_ratio_limit :
    (∀ i : Fin 4, i = 1 ∨ i = 2 →
      Tendsto (fun ε : ℝ => polarizationCostRatio (highResonanceRoot i (1/ε^2)) (1/ε^2))
        (𝓝[>] (0 : ℝ)) (𝓝 2)) := by
  intro i hi
  rcases hi with rfl | rfl
  · exact small_ratio_limit _ _ (Or.inl rfl) negative_small_branch_limit
  · exact small_ratio_limit _ _ (Or.inr rfl) positive_small_branch_limit

theorem large_polarization_ratio_limit :
    (∀ i : Fin 4, i = 0 ∨ i = 3 →
      Tendsto (fun ε : ℝ => polarizationCostRatio (highResonanceRoot i (1/ε^2)) (1/ε^2))
        (𝓝[>] (0 : ℝ)) (𝓝 1)) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have hp : 1 < Real.sqrt 7 := by nlinarith only [Real.sqrt_nonneg 7,h]
  intro i hi
  rcases hi with rfl | rfl
  · exact large_ratio_limit _ _ (by linarith) negative_large_branch_limit
  · exact large_ratio_limit _ _ (by linarith) positive_large_branch_limit

end
end GarrenBoozer.Pressure
