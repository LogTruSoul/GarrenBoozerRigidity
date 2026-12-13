import GarrenBoozer.Pressure.ObstructionCertificate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

namespace GarrenBoozer.Pressure

open Filter Set Topology

noncomputable section

/-- The first weighted scaling, with (c=y/ε) and (x=1/ε²). -/
def smallScale (y ε : ℝ) : ℝ :=
  -18670176*y^2 + 1166886 +
  ε*(74680704*y^3+1555848*y) +
  ε^2*(448084224*y^4+143138016*y^2+4244184) +
  ε^3*(1059754752*y^3+72306360*y) +
  ε^4*(866293344*y^2+6728862) +
  ε^5*278609520*y+ε^6*26094521

/-- The second weighted scaling, with (c=y/ε²) and (x=1/ε²). -/
def largeScale (y ε : ℝ) : ℝ :=
  448084224*y^4+74680704*y^3-18670176*y^2 +
  ε^2*(1059754752*y^3+143138016*y^2+1555848*y+1166886) +
  ε^4*(866293344*y^2+72306360*y+4244184) +
  ε^6*(278609520*y+6728862)+ε^8*26094521

theorem smallScale_eq (y ε : ℝ) (hε : ε ≠ 0) :
    smallScale y ε = ε^6*resonanceQuartic (y/ε) (1/ε^2) := by
  rw [resonanceQuartic_formula]
  unfold smallScale
  field_simp
  ring

theorem largeScale_eq (y ε : ℝ) (hε : ε ≠ 0) :
    largeScale y ε = ε^8*resonanceQuartic (y/ε^2) (1/ε^2) := by
  rw [resonanceQuartic_formula]
  unfold largeScale
  field_simp
  ring

theorem smallScale_zero (y : ℝ) :
    smallScale y 0 = 1166886*(1-16*y^2) := by
  unfold smallScale
  ring

theorem largeScale_zero (y : ℝ) :
    largeScale y 0 = 18670176*y^2*(24*y^2+4*y-1) := by
  unfold largeScale
  ring

theorem smallScale_limit_roots (y : ℝ) :
    smallScale y 0 = 0 ↔ y = -1/4 ∨ y = 1/4 := by
  rw [smallScale_zero]
  have h : (1166886 : ℝ)*(1-16*y^2) = (-18670176)*(y+1/4)*(y-1/4) := by ring
  rw [h]
  norm_num [mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, neg_div]

theorem largeScale_limit_roots (y : ℝ) :
    largeScale y 0 = 0 ↔
      y = 0 ∨ y = (-1-Real.sqrt 7)/12 ∨ y = (-1+Real.sqrt 7)/12 := by
  rw [largeScale_zero]
  have h : 24*y^2+4*y-1 =
      24*(y-(-1-Real.sqrt 7)/12)*(y-(-1+Real.sqrt 7)/12) := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)]
  rw [h]
  simp [mul_eq_zero, sub_eq_zero]

theorem smallScale_continuous : Continuous (fun p : ℝ × ℝ => smallScale p.1 p.2) := by
  unfold smallScale
  fun_prop

theorem largeScale_continuous : Continuous (fun p : ℝ × ℝ => largeScale p.1 p.2) := by
  unfold largeScale
  fun_prop

/-- A simple factor of the limiting polynomial gives real zeros of the
perturbed polynomial arbitrarily close to that root, for all small parameters. -/
theorem nearby_roots_of_simple_factor (P : ℝ → ℝ → ℝ)
    (hP : Continuous (fun p : ℝ × ℝ => P p.1 p.2))
    (r : ℝ) (A : ℝ → ℝ) (hc : Continuous A) (hA : A r ≠ 0)
    (factor : ∀ y, P y 0 = (y-r)*A y) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ y, |y-r| < η ∧ P y ε = 0 := by
  have hprod : Continuous (fun y : ℝ => A y * A r) := hc.mul continuous_const
  have hpos : 0 < A r*A r := mul_self_pos.mpr hA
  have hev : ∀ᶠ y in 𝓝 r, 0 < A y*A r :=
    hprod.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp hev
  let w := min (δ/2) (η/2)
  have hw : 0 < w := lt_min (by linarith) (by linarith)
  have hwδ : w < δ := (min_le_left _ _).trans_lt (by linarith)
  have hwη : w < η := (min_le_right _ _).trans_lt (by linarith)
  have hlo : 0 < A (r-w)*A r := by
    apply hs
    rw [Real.dist_eq, show r-w-r = -w by ring, abs_neg, abs_of_pos hw]
    exact hwδ
  have hhi : 0 < A (r+w)*A r := by
    apply hs
    rw [Real.dist_eq, show r+w-r = w by ring, abs_of_pos hw]
    exact hwδ
  have hh : 0 < A (r-w)*A (r+w) := by
    rcases lt_or_gt_of_ne hA with hn | hp
    · have hn₁ := neg_of_mul_pos_left hlo hn.le
      have hn₂ := neg_of_mul_pos_left hhi hn.le
      exact mul_pos_of_neg_of_neg hn₁ hn₂
    · exact mul_pos (pos_of_mul_pos_left hlo hp.le) (pos_of_mul_pos_left hhi hp.le)
  have hcross : P (r-w) 0 * P (r+w) 0 < 0 := by
    rw [factor, factor, show r-w-r = -w by ring, show r+w-r = w by ring]
    calc
      _ = -(w*w)*(A (r-w)*A (r+w)) := by ring
      _ < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hw hw)) hh
  have hcε (y : ℝ) : Continuous (P y) :=
    hP.comp (continuous_const.prodMk continuous_id)
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ), P (r-w) ε * P (r+w) ε < 0 :=
    ((hcε (r-w)).mul (hcε (r+w))).continuousAt.preimage_mem_nhds (Iio_mem_nhds hcross)
  filter_upwards [he] with ε he
  have hp : ContinuousOn (fun y => P y ε) (Set.Icc (r-w) (r+w)) :=
    (hP.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hab : r-w ≤ r+w := by linarith
  have hz : (0:ℝ) ∈ (fun y => P y ε) '' Set.Icc (r-w) (r+w) := by
    rcases mul_neg_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact intermediate_value_Icc' hab hp ⟨h₂.le,h₁.le⟩
    · exact intermediate_value_Icc hab hp ⟨h₁.le,h₂.le⟩
  obtain ⟨y,hy,hz⟩ := hz
  exact ⟨y,abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩,hz⟩

theorem smallScale_nearby_roots (r : ℝ) (hr : r = -1/4 ∨ r = 1/4)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ y, |y-r| < η ∧ smallScale y ε = 0 := by
  apply nearby_roots_of_simple_factor smallScale smallScale_continuous r
    (fun y => -18670176*(y+r)) (by fun_prop) _ _ η hη
  · rcases hr with rfl | rfl <;> norm_num
  · intro y
    rw [smallScale_zero]
    rcases hr with rfl | rfl <;> ring

theorem largeScale_nearby_roots (r : ℝ)
    (hr : r = (-1-Real.sqrt 7)/12 ∨ r = (-1+Real.sqrt 7)/12)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ y, |y-r| < η ∧ largeScale y ε = 0 := by
  let s := -1/6-r
  have h₀ := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have hp : 1 < Real.sqrt 7 := by nlinarith only [Real.sqrt_nonneg 7,h₀]
  have hr₀ : r ≠ 0 := by rcases hr with rfl | rfl <;> linarith
  have hrs : r-s ≠ 0 := by dsimp [s]; rcases hr with rfl | rfl <;> linarith
  apply nearby_roots_of_simple_factor largeScale largeScale_continuous r
    (fun y => (18670176*24)*y^2*(y-s)) (by fun_prop) _ _ η hη
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hr₀)) hrs
  · intro y
    rw [largeScale_zero]
    dsimp [s]
    rcases hr with rfl | rfl <;> nlinarith only [congrArg (fun a : ℝ => a*y^2) h₀]

end
end GarrenBoozer.Pressure
