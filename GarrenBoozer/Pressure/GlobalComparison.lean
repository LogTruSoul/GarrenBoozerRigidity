import GarrenBoozer.Pressure.ExactCostIntervals
import GarrenBoozer.Pressure.RootContinuity
import GarrenBoozer.Pressure.DenominatorCertificate

/-! Sign transport for the degree-102 pressure comparison polynomial. -/

namespace GarrenBoozer.Pressure

open Set

private theorem continuousOn_evalInt (s : Set ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f s) (p : List ℤ) :
    ContinuousOn (fun x => evalInt (f x) p) s := by
  induction p with
  | nil => exact continuousOn_const
  | cons a as ih => exact continuousOn_const.add (hf.mul ih)

private theorem continuousOn_evalBivariate (s : Set ℝ) (f g : ℝ → ℝ)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (p : List (List ℤ)) :
    ContinuousOn (fun x => evalBivariate (f x) (g x) p) s := by
  induction p with
  | nil => exact continuousOn_const
  | cons a as ih => exact (continuousOn_evalInt s g hg a).add (hf.mul ih)

private theorem positive_at_high_resonances (poly : List (List ℤ))
    (hinit : ∀ c : ℝ, resonanceQuartic c 49 = 0 → 0 < evalBivariate c 49 poly)
    (hnozero : ∀ c x : ℝ, 49 ≤ x → resonanceQuartic c x = 0 → evalBivariate c x poly ≠ 0)
    (c x : ℝ) (hx : 49 ≤ x) (hp : resonanceQuartic c x = 0) : 0 < evalBivariate c x poly := by
  obtain ⟨i, rfl⟩ := highResonanceRoot_exhausts x c hx hp
  let f (y : ℝ) := evalBivariate (highResonanceRoot i y) y poly
  change 0 < f x
  have hroot49 := (highResonanceRoot_mem i 49 le_rfl).2
  have h49 : 0 < f 49 := hinit _ hroot49
  have hf : ContinuousOn f (Ici 49) :=
    continuousOn_evalBivariate _ _ _ (highResonanceRoot_continuousOn i) continuousOn_id _
  by_contra! hx0
  have hb : (0 : ℝ) ∈ f '' Icc 49 x :=
    intermediate_value_Icc' hx (hf.mono fun _ h => h.1) ⟨hx0, h49.le⟩
  obtain ⟨y, hy, hy0⟩ := hb
  have hpy := (highResonanceRoot_mem i y hy.1).2
  exact hnozero (highResonanceRoot i y) y hy.1 hpy hy0

theorem comparisonRemainder_positive_for_high_frequencies (c x : ℝ) (hx : 49 ≤ x)
    (hp : resonanceQuartic c x = 0) : 0 < comparisonRemainderEval c x := by
  refine positive_at_high_resonances ComparisonData.comparisonRemainder ?_ ?_ c x hx hp
  · intro z hz
    have h := (pressure_comparison_at_anchors z 49 (by norm_num) (by simpa using hz)).1
    simpa [comparisonRemainderEval] using h
  · intro z y hy hz
    exact pressure_comparison_remainder_nonzero z y ((by norm_num : (9 : ℝ) ≤ 49).trans hy) hz

theorem pressure_denominator_positive_for_high_frequencies (c x : ℝ) (hx : 49 ≤ x)
    (hp : resonanceQuartic c x = 0) : 0 < pressureRatioDenominator c x := by
  refine positive_at_high_resonances ComparisonData.ratioDenominator ?_ ?_ c x hx hp
  · intro z hz
    have h := (pressure_comparison_at_anchors z 49 (by norm_num) (by simpa using hz)).2
    simpa [pressureRatioDenominator] using h
  · exact pressure_denominator_ne_zero_at_high_frequencies

private theorem mode_square_anchor_or_high (m : ℤ) (hm : 3 ≤ m.natAbs) :
    (m^2 = 9 ∨ m^2 = 16 ∨ m^2 = 25 ∨ m^2 = 36 ∨ m^2 = 49) ∨ 49 ≤ (m : ℝ)^2 := by
  have hi : (m.natAbs : ℤ)^2 = m^2 := Int.natAbs_eq_iff_sq_eq.mp (Int.natAbs_natCast m.natAbs)
  by_cases h : m.natAbs ≤ 6
  · have hsmall : m.natAbs = 3 ∨ m.natAbs = 4 ∨ m.natAbs = 5 ∨ m.natAbs = 6 := by omega
    left
    rw [← hi]
    rcases hsmall with he | he | he | he <;> rw [he] <;> norm_num
  · have hn : 7 ≤ m.natAbs := by omega
    right
    have hm2 : (7 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hn)
    exact_mod_cast hm2

theorem comparisonRemainder_positive_for_integer_modes (c : ℝ) (m : ℤ) (hm : 3 ≤ m.natAbs)
    (hp : resonanceQuartic c ((m : ℝ)^2) = 0) : 0 < comparisonRemainderEval c ((m : ℝ)^2) := by
  rcases mode_square_anchor_or_high m hm with hx | hx
  · have h := (pressure_comparison_at_anchors c (m^2) hx (by simpa using hp)).1
    simpa using h
  · exact comparisonRemainder_positive_for_high_frequencies c _ hx hp

theorem pressure_denominator_positive_for_integer_modes (c : ℝ) (m : ℤ) (hm : 3 ≤ m.natAbs)
    (hp : resonanceQuartic c ((m : ℝ)^2) = 0) : 0 < pressureRatioDenominator c ((m : ℝ)^2) := by
  rcases mode_square_anchor_or_high m hm with hx | hx
  · have h := (pressure_comparison_at_anchors c (m^2) hx (by simpa using hp)).2
    simpa using h
  · exact pressure_denominator_positive_for_high_frequencies c _ hx hp

theorem pressureUnitSquaredCost_integer_modes_gt_level (c : ℝ) (m : ℤ)
    (hm : 3 ≤ m.natAbs) (hp : resonanceQuartic c ((m : ℝ)^2) = 0) :
    116^2 < pressureUnitSquaredCost c ((m : ℝ)^2) := by
  have hden := pressure_denominator_positive_for_integer_modes c m hm hp
  have hscale : (0 : ℝ) < ComparisonData.comparisonScale := by norm_num [ComparisonData.comparisonScale]
  have h := mul_pos hscale (comparisonRemainder_positive_for_integer_modes c m hm hp)
  rw [← comparison_remainder_matches_level] at h
  apply (lt_div_iff₀ hden).2
  linarith

theorem pressureRadialSquaredCost_integer_modes_gt_level (c : ℝ) (m : ℤ)
    (hm : 3 ≤ m.natAbs) (hp : resonanceQuartic c ((m : ℝ)^2) = 0) :
    116^2 < pressureRadialSquaredCost c ((m : ℝ)^2) := by
  have hunit := pressureUnitSquaredCost_integer_modes_gt_level c m hm hp
  have hx : 4 ≤ (m : ℝ)^2 := by
    have hn : 2 ≤ m.natAbs := by omega
    have hn' : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hn)
    exact_mod_cast hn'
  have hsize := pressurePolarizationSize_ge_one c ((m : ℝ)^2) hx hp
  have hone : 1 ≤ (pressurePolarizationSize c ((m : ℝ)^2))^2 := by
    nlinarith [sq_nonneg (pressurePolarizationSize c ((m : ℝ)^2)-1)]
  have hnonneg : 0 ≤ pressureUnitSquaredCost c ((m : ℝ)^2) := by linarith
  exact hunit.trans_le (le_mul_of_one_le_right hnonneg hone)

private theorem all_mode_two_roots (a b c : ℝ) (hab : a ≠ b) (ha : resonanceQuartic a 4 = 0)
    (hb : resonanceQuartic b 4 = 0) (hc : resonanceQuartic c 4 = 0) : c = a ∨ c = b := by
  classical
  let p := resonancePolynomial 4
  have hcount : p.roots.toFinset.card = 2 :=
    (resonancePolynomial_low_frequency_two_simple_roots 4 (Or.inl rfl)).1
  have hp : p ≠ 0 := by
    intro hz
    rw [hz] at hcount
    simp at hcount
  have hroot (z : ℝ) (hz : resonanceQuartic z 4 = 0) : z ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    exact (eval_resonancePolynomial z 4).trans hz
  have hsubset : {a,b} ⊆ p.roots.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hza | hzb
    · rw [hza]
      exact hroot a ha
    · rw [hzb]
      exact hroot b hb
  have heq : ({a,b} : Finset ℝ) = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsubset (by rw [hcount]; simp [hab])
  simpa [← heq] using hroot c hc

theorem pressure_squared_cost_global_minima_at_opposite_mode_two_roots :
    ∃ a b : ℝ, a < b ∧ resonanceQuartic a 4 = 0 ∧ resonanceQuartic b 4 = 0 ∧
      (115.547260 : ℝ)^2 < pressureRadialSquaredCost a 4 ∧
      pressureRadialSquaredCost a 4 < (115.547261 : ℝ)^2 ∧
      (24.669679 : ℝ)^2 < pressureUnitSquaredCost b 4 ∧
      pressureUnitSquaredCost b 4 < (24.669680 : ℝ)^2 ∧
      ∀ (m : ℤ) (c : ℝ), 2 ≤ m.natAbs → resonanceQuartic c ((m : ℝ)^2) = 0 →
        pressureRadialSquaredCost a 4 ≤ pressureRadialSquaredCost c ((m : ℝ)^2) ∧
        pressureUnitSquaredCost b 4 ≤ pressureUnitSquaredCost c ((m : ℝ)^2) := by
  obtain ⟨⟨a, ha, ha1, ha2⟩, ⟨b, hb, hb1, hb2⟩⟩ := pressureModeTwo_both_cost_brackets_are_nonempty
  have hab : a < b := by linarith
  have ac := pressureModeTwo_left_squared_cost_intervals a ha1.le ha2
  have bc := pressureModeTwo_right_squared_cost_intervals b hb1.le hb2
  rw [← pressureRadialSquaredCost_mode_two a ha] at ac
  rw [← pressureRadialSquaredCost_mode_two b hb] at bc
  refine ⟨a, b, hab, ha, hb, ac.1, ac.2.1, bc.2.2.1, bc.2.2.2, ?_⟩
  intro m c hm hc
  by_cases hmode : 3 ≤ m.natAbs
  · have hf := pressureRadialSquaredCost_integer_modes_gt_level c m hmode hc
    have hu := pressureUnitSquaredCost_integer_modes_gt_level c m hmode hc
    exact ⟨ac.2.1.le.trans (by linarith), bc.2.2.2.le.trans (by linarith)⟩
  · have htwo : m.natAbs = (2 : ℤ).natAbs := by norm_num; omega
    have hi : m^2 = (2 : ℤ)^2 := Int.natAbs_eq_iff_sq_eq.mp htwo
    have hx : (m : ℝ)^2 = 4 := by exact_mod_cast hi
    rw [hx] at hc ⊢
    rcases all_mode_two_roots a b c hab.ne ha hb hc with rfl | rfl
    · exact ⟨le_rfl, by linarith [bc.2.2.2, ac.2.2.1]⟩
    · exact ⟨by linarith [ac.2.1, bc.1], le_rfl⟩

end GarrenBoozer.Pressure
