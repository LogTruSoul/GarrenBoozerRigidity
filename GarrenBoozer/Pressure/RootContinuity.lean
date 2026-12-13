import GarrenBoozer.Pressure.ResonanceRoots
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FunProp

/-! Continuity of the unique root between continuously varying strict brackets. -/

namespace GarrenBoozer.Pressure

open Polynomial Set Filter
open scoped Topology

theorem continuousOn_unique_bracketed_root (p : ℝ → ℝ[X]) (L U r : ℝ → ℝ) (s : Set ℝ)
    (hL : Continuous L) (hU : Continuous U) (hp : ∀ c, Continuous (fun x => (p x).eval c))
    (hcross : ∀ x ∈ s, (p x).eval (L x) < 0 ∧ 0 < (p x).eval (U x))
    (hr : ∀ x ∈ s, r x ∈ Ioo (L x) (U x) ∧ (p x).eval (r x) = 0)
    (huniq : ∀ x ∈ s, ∀ z ∈ Ioo (L x) (U x), (p x).eval z = 0 → z = r x) :
    ContinuousOn r s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨⟨hrL, hrU⟩, hroot⟩ := hr x hx
  obtain ⟨hsL, hsU⟩ := hcross x hx
  obtain ⟨a, ha1, ha2⟩ := exists_between (show max (L x) (r x-ε) < r x from max_lt hrL (by linarith))
  obtain ⟨b, hb1, hb2⟩ := exists_between (show r x < min (U x) (r x+ε) from lt_min hrU (by linarith))
  have haL : L x < a := (le_max_left _ _).trans_lt ha1
  have hbU : b < U x := hb2.trans_le (min_le_left _ _)
  have ha : (p x).eval a < 0 := by
    by_contra! h
    rcases eq_or_lt_of_le h with he | ht
    · exact ha2.ne (huniq x hx a ⟨haL, ha2.trans hrU⟩ he.symm)
    obtain ⟨z, hz, hz0⟩ := interval_root haL (Or.inl ⟨hsL, ht⟩)
    have hzr := huniq x hx z ⟨hz.1, hz.2.trans (ha2.trans hrU)⟩ hz0
    exact (hz.2.trans ha2).ne hzr
  have hb : 0 < (p x).eval b := by
    by_contra! h
    rcases eq_or_lt_of_le h with he | ht
    · exact hb1.ne (huniq x hx b ⟨hrL.trans hb1, hbU⟩ he).symm
    obtain ⟨z, hz, hz0⟩ := interval_root hbU (Or.inl ⟨ht, hsU⟩)
    have hzr := huniq x hx z ⟨(hrL.trans hb1).trans hz.1, hz.2⟩ hz0
    exact (hb1.trans hz.1).ne hzr.symm
  have hnearL : ∀ᶠ y in 𝓝 x, L y < a := hL.continuousAt.eventually_lt continuousAt_const haL
  have hnearU : ∀ᶠ y in 𝓝 x, b < U y := continuousAt_const.eventually_lt hU.continuousAt hbU
  have hnearA : ∀ᶠ y in 𝓝 x, (p y).eval a < 0 := (hp a).continuousAt.eventually_lt continuousAt_const ha
  have hnearB : ∀ᶠ y in 𝓝 x, 0 < (p y).eval b := continuousAt_const.eventually_lt (hp b).continuousAt hb
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp (hnearL.and (hnearU.and (hnearA.and hnearB)))
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  obtain ⟨hyL, hyU, hyA, hyB⟩ := hlocal hdist
  obtain ⟨z, hz, hz0⟩ := interval_root (ha2.trans hb1) (Or.inl ⟨hyA, hyB⟩)
  have hzy := huniq y hy z ⟨hyL.trans hz.1, hz.2.trans hyU⟩ hz0
  rw [← hzy, Real.dist_eq, abs_lt]
  have ha' : r x-ε < z := ((le_max_right _ _).trans_lt ha1).trans hz.1
  have hb' : z < r x+ε := hz.2.trans (hb2.trans_le (min_le_right _ _))
  constructor <;> linarith

theorem highResonanceRoot_continuousOn (i : Fin 4) : ContinuousOn (highResonanceRoot i) (Ici 49) := by
  let p (x : ℝ) := C (highBracketOrientation i) * resonancePolynomial x
  have hp (x c : ℝ) : (p x).eval c = highBracketOrientation i * resonanceQuartic c x := by
    simp [p, eval_resonancePolynomial]
  refine continuousOn_unique_bracketed_root p (highBracketLower i) (highBracketUpper i)
    (highResonanceRoot i) (Ici 49) ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases i
    · change Continuous (fun x : ℝ => -x)
      fun_prop
    · change Continuous (fun x : ℝ => -x/4)
      fun_prop
    · change Continuous (fun _ : ℝ => (0 : ℝ))
      fun_prop
    · change Continuous (fun x : ℝ => x/14)
      fun_prop
  · fin_cases i
    · change Continuous (fun x : ℝ => -x/4)
      fun_prop
    · change Continuous (fun _ : ℝ => (0 : ℝ))
      fun_prop
    · change Continuous (fun x : ℝ => x/14)
      fun_prop
    · change Continuous (fun x : ℝ => x)
      fun_prop
  · intro c
    simp only [hp, resonanceQuartic_formula]
    fun_prop
  · intro x hx
    rw [hp, hp]
    exact high_brackets_cross_oriented i x hx
  · intro x hx
    have h := highResonanceRoot_mem i x hx
    exact ⟨h.1, (hp _ _).trans (by rw [h.2, mul_zero])⟩
  · intro x hx z hz h0
    rw [hp] at h0
    exact highResonanceRoot_unique i x z hx hz
      ((mul_eq_zero.mp h0).resolve_left (highBracketOrientation_ne_zero i))

end GarrenBoozer.Pressure
