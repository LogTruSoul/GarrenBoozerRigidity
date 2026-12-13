import GarrenBoozer.Pressure.AsymptoticPolynomials
import GarrenBoozer.Pressure.RootContinuity

namespace GarrenBoozer.Pressure

open Filter Set
open scoped Topology

private theorem scaledRoot_limit (i : Fin 4) (k : ℕ) (r δ : ℝ) (hδ : 0 < δ)
    (P : ℝ → ℝ → ℝ)
    (hl : ∀ η > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ y, |y-r| < η ∧ P y ε = 0)
    (hroot : ∀ y ε : ℝ, ε ≠ 0 → P y ε = 0 → resonanceQuartic (y/ε^k) (1/ε^2) = 0)
    (hbr : ∀ y ε : ℝ, 0 < ε → ε < 1/14 → |y-r| < δ →
      y/ε^k ∈ Ioo (highBracketLower i (1/ε^2)) (highBracketUpper i (1/ε^2))) :
    Tendsto (fun ε : ℝ => ε^k*highResonanceRoot i (1/ε^2)) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have he₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have he₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1/14 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have he₃ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y, |y-r| < min η δ ∧ P y ε = 0 :=
    (hl (min η δ) (lt_min hη hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he₁,he₂,he₃] with ε he hsmall ⟨y,hy,hp⟩
  have hx : 49 ≤ 1/ε^2 := by
    apply (le_div_iff₀ (pow_pos he 2)).mpr
    have hh : ε^2 ≤ (1/14:ℝ)^2 := by gcongr
    linarith
  have hq := hroot y ε he.ne' hp
  have hc := highResonanceRoot_unique i (1/ε^2) (y/ε^k) hx
    (hbr y ε he hsmall (hy.trans_le (min_le_right _ _))) hq
  rw [Real.dist_eq, ← hc, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ he.ne')]
  exact hy.trans_le (min_le_left _ _)

private theorem smallScale_root (y ε : ℝ) (he : ε ≠ 0) (h : smallScale y ε = 0) :
    resonanceQuartic (y/ε^1) (1/ε^2) = 0 := by
  rw [smallScale_eq y ε he] at h
  simpa using (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ he)

private theorem largeScale_root (y ε : ℝ) (he : ε ≠ 0) (h : largeScale y ε = 0) :
    resonanceQuartic (y/ε^2) (1/ε^2) = 0 := by
  rw [largeScale_eq y ε he] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ he)

theorem negative_small_branch_limit :
    Tendsto (fun ε : ℝ => ε*highResonanceRoot 1 (1/ε^2)) (𝓝[>] (0 : ℝ)) (𝓝 (-1/4)) := by
  simpa only [pow_one] using scaledRoot_limit 1 1 (-1/4) (1/8) (by norm_num) smallScale
    (smallScale_nearby_roots _ (Or.inl rfl)) smallScale_root (by
      intro y ε he hsmall hy
      change -(1/ε^2)/4 < y/ε^1 ∧ y/ε^1 < 0
      have h := abs_lt.mp hy
      have hy₁ : -(1/2:ℝ) < y := by linarith [h.1]
      have hy₂ : y < 0 := by linarith [h.2]
      rw [pow_one]
      refine ⟨?_,div_neg_of_neg_of_pos hy₂ he⟩
      have hp : -(1/4:ℝ) < y*ε := by
        calc
          _ < -(1/2:ℝ)*ε := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hy₁.le he.le
      have hdiv := div_lt_div_of_pos_right ((div_lt_iff₀ he).mpr hp) he
      convert hdiv using 1
      ring)

theorem positive_small_branch_limit :
    Tendsto (fun ε : ℝ => ε*highResonanceRoot 2 (1/ε^2)) (𝓝[>] (0 : ℝ)) (𝓝 (1/4)) := by
  simpa only [pow_one] using scaledRoot_limit 2 1 (1/4) (1/8) (by norm_num) smallScale
    (smallScale_nearby_roots _ (Or.inr rfl)) smallScale_root (by
      intro y ε he hsmall hy
      change 0 < y/ε^1 ∧ y/ε^1 < (1/ε^2)/14
      have h := abs_lt.mp hy
      have hy₁ : 0 < y := by linarith [h.1]
      have hy₂ : y < 1/2 := by linarith [h.2]
      rw [pow_one]
      refine ⟨div_pos hy₁ he,?_⟩
      have hp : y*ε < 1/14 := by
        calc
          _ ≤ (1/2:ℝ)*ε := mul_le_mul_of_nonneg_right hy₂.le he.le
          _ < _ := by linarith
      have hdiv := div_lt_div_of_pos_right ((lt_div_iff₀ he).mpr hp) he
      convert hdiv using 1
      ring)

private theorem sqrt_seven_bounds : (5/2:ℝ) < Real.sqrt 7 ∧ Real.sqrt 7 < 3 := by
  have hq := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have hnn := Real.sqrt_nonneg (7:ℝ)
  constructor
  · by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5/2+Real.sqrt 7 by linarith)
    nlinarith only [hp,hq]
  · by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 7+3 by linarith)
    nlinarith only [hp,hq]

theorem negative_large_branch_limit :
    Tendsto (fun ε : ℝ => ε^2*highResonanceRoot 0 (1/ε^2)) (𝓝[>] (0 : ℝ))
      (𝓝 ((-1-Real.sqrt 7)/12)) := by
  apply scaledRoot_limit 0 2 ((-1-Real.sqrt 7)/12) (1/48) (by norm_num) largeScale
    (largeScale_nearby_roots _ (Or.inl rfl)) largeScale_root
  intro y ε he _ hy
  change -(1/ε^2) < y/ε^2 ∧ y/ε^2 < -(1/ε^2)/4
  have h := abs_lt.mp hy
  have hy₁ : (-1 : ℝ) < y := by linarith [sqrt_seven_bounds.2,h.1]
  have hy₂ : y < -1/4 := by linarith [sqrt_seven_bounds.1,h.2]
  have hε := pow_pos he 2
  constructor
  · simpa only [neg_div] using div_lt_div_of_pos_right hy₁ hε
  · convert div_lt_div_of_pos_right hy₂ hε using 1
    ring

theorem positive_large_branch_limit :
    Tendsto (fun ε : ℝ => ε^2*highResonanceRoot 3 (1/ε^2)) (𝓝[>] (0 : ℝ))
      (𝓝 ((-1+Real.sqrt 7)/12)) := by
  apply scaledRoot_limit 3 2 ((-1+Real.sqrt 7)/12) (1/48) (by norm_num) largeScale
    (largeScale_nearby_roots _ (Or.inr rfl)) largeScale_root
  intro y ε he _ hy
  change (1/ε^2)/14 < y/ε^2 ∧ y/ε^2 < 1/ε^2
  have h := abs_lt.mp hy
  have hy₁ : (1/14 : ℝ) < y := by linarith [sqrt_seven_bounds.1,h.1]
  have hy₂ : y < 1 := by linarith [sqrt_seven_bounds.2,h.2]
  have hε := pow_pos he 2
  refine ⟨?_,div_lt_div_of_pos_right hy₂ hε⟩
  convert div_lt_div_of_pos_right hy₁ hε using 1
  ring

end GarrenBoozer.Pressure
