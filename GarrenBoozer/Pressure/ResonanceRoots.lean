import GarrenBoozer.Pressure.ObstructionCertificate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Data.Int.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Positivity

/-! Root brackets for the high-frequency pressure resonance quartic. -/

namespace GarrenBoozer.Pressure

open Polynomial Set

/-- The manuscript's `P(c,x)` as a polynomial in `c` at fixed `x`. -/
noncomputable def resonancePolynomial (x : ℝ) : ℝ[X] :=
  C 448084224 * X ^ 4 + C (74680704 * x + 1059754752) * X ^ 3 +
    C (-18670176 * x ^ 2 + 143138016 * x + 866293344) * X ^ 2 +
    C (1555848 * x ^ 2 + 72306360 * x + 278609520) * X +
    C (1166886 * x ^ 3 + 4244184 * x ^ 2 + 6728862 * x + 26094521)

theorem eval_resonancePolynomial (c x : ℝ) :
    (resonancePolynomial x).eval c = resonanceQuartic c x := by
  rw [resonanceQuartic_formula]
  simp [resonancePolynomial]

theorem resonancePolynomial_natDegree (x : ℝ) : (resonancePolynomial x).natDegree = 4 := by
  unfold resonancePolynomial
  compute_degree!

private theorem resonancePolynomial_ne_zero (x : ℝ) : resonancePolynomial x ≠ 0 := by
  intro h
  have hdeg := resonancePolynomial_natDegree x
  rw [h, natDegree_zero] at hdeg
  omega

private theorem resonance_bracket_one {x : ℝ} (hx : 49 ≤ x) :
    0 < resonanceQuartic (-x) x := by
  have hx0 : 0 ≤ x - 49 := sub_nonneg.mpr hx
  have h : resonanceQuartic (-x) x =
      354733344 * (x - 49)^4 + 68610729726 * (x - 49)^3 +
      4976286947226 * (x - 49)^2 + 160408855484136 * (x - 49) + 1938985589837189 := by
    rw [resonanceQuartic_formula]
    ring
  rw [h]
  positivity

private theorem resonance_bracket_two {x : ℝ} (hx : 49 ≤ x) :
    resonanceQuartic (-x / 4) x < 0 := by
  have hx0 : 0 ≤ x - 49 := sub_nonneg.mpr hx
  have h : -resonanceQuartic (-x / 4) x =
      583443 * (x - 49)^4 + 121189446 * (x - 49)^3 +
      9369457776 * (x - 49)^2 + 319908148056 * (x - 49) + 4073789382658 := by
    rw [resonanceQuartic_formula]
    ring
  have hpos : 0 < -resonanceQuartic (-x / 4) x := by rw [h]; positivity
  exact neg_pos.mp hpos

private theorem resonance_bracket_three {x : ℝ} (hx : 49 ≤ x) :
    0 < resonanceQuartic 0 x := by
  have hx0 : 0 ≤ x := by linarith
  rw [resonanceQuartic_formula]
  simp only [zero_pow (by decide : (4 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
  positivity

private theorem resonance_bracket_four {x : ℝ} (hx : 49 ≤ x) :
    resonanceQuartic (x / 14) x < 0 := by
  have hx0 : 0 ≤ x - 49 := sub_nonneg.mpr hx
  have h : -resonanceQuartic (x / 14) x =
      56376 * (x - 49)^4 + 8655174 * (x - 49)^3 +
      446329134 * (x - 49)^2 + 7900727364 * (x - 49) + 8749440331 := by
    rw [resonanceQuartic_formula]
    ring
  have hpos : 0 < -resonanceQuartic (x / 14) x := by rw [h]; positivity
  exact neg_pos.mp hpos

private theorem resonance_bracket_five {x : ℝ} (hx : 49 ≤ x) :
    0 < resonanceQuartic x x := by
  have hx0 : 0 ≤ x - 49 := sub_nonneg.mpr hx
  have h : resonanceQuartic x x =
      504094752 * (x - 49)^4 + 100008186894 * (x - 49)^3 +
      7440157319994 * (x - 49)^2 + 246001706412504 * (x - 49) + 3050123164469477 := by
    rw [resonanceQuartic_formula]
    ring
  rw [h]
  positivity

theorem interval_root {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hcross : (p.eval a < 0 ∧ 0 < p.eval b) ∨ (0 < p.eval a ∧ p.eval b < 0)) :
    ∃ r ∈ Ioo a b, p.eval r = 0 := by
  have hcont : ContinuousOn (fun t => p.eval t) (Icc a b) := p.continuous.continuousOn
  have hz : (0 : ℝ) ∈ (fun t => p.eval t) '' Icc a b := by
    rcases hcross with h | h
    · exact intermediate_value_Icc hab.le hcont ⟨h.1.le, h.2.le⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨h.2.le, h.1.le⟩
  obtain ⟨r, hr, hr0⟩ := hz
  have hra : r ≠ a := by
    intro h
    subst r
    rcases hcross with h | h <;> linarith [h.1]
  have hrb : r ≠ b := by
    intro h
    subst r
    rcases hcross with h | h <;> linarith [h.2]
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (Ne.symm hra), lt_of_le_of_ne hr.2 hrb⟩, hr0⟩

theorem resonancePolynomial_high_frequency_four_simple_roots (x : ℝ) (hx : 49 ≤ x) :
    (resonancePolynomial x).roots.toFinset.card = 4 ∧ (resonancePolynomial x).roots.Nodup := by
  classical
  let p := resonancePolynomial x
  have hp : p ≠ 0 := resonancePolynomial_ne_zero x
  have hs1 : 0 < p.eval (-x) := by simpa [p, eval_resonancePolynomial] using resonance_bracket_one hx
  have hs2 : p.eval (-x / 4) < 0 := by simpa [p, eval_resonancePolynomial] using resonance_bracket_two hx
  have hs3 : 0 < p.eval 0 := by simpa [p, eval_resonancePolynomial] using resonance_bracket_three hx
  have hs4 : p.eval (x / 14) < 0 := by simpa [p, eval_resonancePolynomial] using resonance_bracket_four hx
  have hs5 : 0 < p.eval x := by simpa [p, eval_resonancePolynomial] using resonance_bracket_five hx
  obtain ⟨a, ha, ha0⟩ := interval_root (p := p) (by linarith) (Or.inr ⟨hs1, hs2⟩)
  obtain ⟨b, hb, hb0⟩ := interval_root (p := p) (by linarith) (Or.inl ⟨hs2, hs3⟩)
  obtain ⟨c, hc, hc0⟩ := interval_root (p := p) (by linarith) (Or.inr ⟨hs3, hs4⟩)
  obtain ⟨d, hd, hd0⟩ := interval_root (p := p) (by linarith) (Or.inl ⟨hs4, hs5⟩)
  have hab : a < b := ha.2.trans hb.1
  have hbc : b < c := hb.2.trans hc.1
  have hcd : c < d := hc.2.trans hd.1
  let s : Finset ℝ := {a, b, c, d}
  have hsubset : s ⊆ p.roots.toFinset := by
    intro z hz
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Multiset.mem_toFinset, mem_roots hp]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : s.card = 4 := by
    simp [s, hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne, (hbc.trans hcd).ne,
      (hab.trans (hbc.trans hcd)).ne]
  have h₁ := Finset.card_le_card hsubset
  have h₂ := Multiset.toFinset_card_le p.roots
  have h₃ := Polynomial.card_roots' p
  have hdeg : p.natDegree = 4 := resonancePolynomial_natDegree x
  rw [hcard] at h₁
  rw [hdeg] at h₃
  have h₄ : p.roots.toFinset.card = 4 := by omega
  exact ⟨h₄, Multiset.toFinset_card_eq_card_iff_nodup.mp
    (show p.roots.toFinset.card = p.roots.card from by omega)⟩

private def cubicCoeff (x : ℝ) : ℝ := 74680704 * x + 1059754752
private def quadraticCoeff (x : ℝ) : ℝ := -18670176 * x ^ 2 + 143138016 * x + 866293344
private def linearCoeff (x : ℝ) : ℝ := 1555848 * x ^ 2 + 72306360 * x + 278609520

private def taylorOne (a x : ℝ) : ℝ :=
  linearCoeff x + 2 * quadraticCoeff x * a + 3 * cubicCoeff x * a^2 + 4 * 448084224 * a^3
private def taylorTwo (a x : ℝ) : ℝ := quadraticCoeff x + 3 * cubicCoeff x * a + 6 * 448084224 * a^2
private def taylorThree (a x : ℝ) : ℝ := cubicCoeff x + 4 * 448084224 * a

private def bernsteinOne (a b x : ℝ) : ℝ := 4 * resonanceQuartic a x + (b-a) * taylorOne a x
private def bernsteinTwo (a b x : ℝ) : ℝ :=
  6 * resonanceQuartic a x + 3 * (b-a) * taylorOne a x + (b-a)^2 * taylorTwo a x
private def bernsteinThree (a b x : ℝ) : ℝ :=
  4 * resonanceQuartic a x + 3 * (b-a) * taylorOne a x + 2 * (b-a)^2 * taylorTwo a x +
    (b-a)^3 * taylorThree a x

private theorem resonance_bernstein_expansion (a b x u : ℝ) :
    resonanceQuartic (a + (b-a)*u) x = resonanceQuartic a x * (1-u)^4 +
      bernsteinOne a b x * u * (1-u)^3 + bernsteinTwo a b x * u^2 * (1-u)^2 +
      bernsteinThree a b x * u^3 * (1-u) + resonanceQuartic b x * u^4 := by
  simp only [bernsteinOne, bernsteinTwo, bernsteinThree, taylorOne, taylorTwo, taylorThree,
    cubicCoeff, quadraticCoeff, linearCoeff, resonanceQuartic_formula]
  ring

private theorem resonance_bernstein_pos (a b c x : ℝ) (hab : a < b) (hac : a ≤ c) (hcb : c ≤ b)
    (h0 : 0 < resonanceQuartic a x) (h1 : 0 < bernsteinOne a b x)
    (h2 : 0 < bernsteinTwo a b x) (h3 : 0 < bernsteinThree a b x)
    (h4 : 0 < resonanceQuartic b x) : 0 < resonanceQuartic c x := by
  let u := (c-a)/(b-a)
  have hba : 0 < b-a := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hac) hba.le
  have hu1 : u ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hcb a)
  have hc : c = a + (b-a)*u := by dsimp [u]; field_simp; ring
  have hcross : 0 ≤ 1-u := sub_nonneg.mpr hu1
  rw [hc, resonance_bernstein_expansion]
  by_cases hu0 : u = 0
  · simpa [hu0] using h0
  · have hu' := lt_of_le_of_ne hu (Ne.symm hu0)
    positivity

private theorem low_resonance_pos_of_ge_neg_half (c x : ℝ)
    (hx : x = 4 ∨ x = 9 ∨ x = 16 ∨ x = 25 ∨ x = 36) (hc : -1/2 ≤ c) :
    0 < resonanceQuartic c x := by
  rcases lt_or_ge c 0 with h | h
  · apply resonance_bernstein_pos (-1/2) 0 c x (by norm_num) hc h.le
    all_goals rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [bernsteinOne, bernsteinTwo, bernsteinThree, taylorOne, taylorTwo, taylorThree,
        cubicCoeff, quadraticCoeff, linearCoeff, resonanceQuartic_formula]
  rcases lt_or_ge c 1 with h' | h'
  · apply resonance_bernstein_pos 0 1 c x (by norm_num) h h'.le
    all_goals rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [bernsteinOne, bernsteinTwo, bernsteinThree, taylorOne, taylorTwo, taylorThree,
        cubicCoeff, quadraticCoeff, linearCoeff, resonanceQuartic_formula]
  rcases lt_or_ge c 2 with h'' | h''
  · apply resonance_bernstein_pos 1 2 c x (by norm_num) h' h''.le
    all_goals rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [bernsteinOne, bernsteinTwo, bernsteinThree, taylorOne, taylorTwo, taylorThree,
        cubicCoeff, quadraticCoeff, linearCoeff, resonanceQuartic_formula]
  rcases lt_or_ge c 3 with h''' | h'''
  · apply resonance_bernstein_pos 2 3 c x (by norm_num) h'' h'''.le
    all_goals rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [bernsteinOne, bernsteinTwo, bernsteinThree, taylorOne, taylorTwo, taylorThree,
        cubicCoeff, quadraticCoeff, linearCoeff, resonanceQuartic_formula]
  rcases lt_or_ge c 4 with h'''' | h''''
  · apply resonance_bernstein_pos 3 4 c x (by norm_num) h''' h''''.le
    all_goals rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [bernsteinOne, bernsteinTwo, bernsteinThree, taylorOne, taylorTwo, taylorThree,
        cubicCoeff, quadraticCoeff, linearCoeff, resonanceQuartic_formula]
  have he : resonanceQuartic c x =
      448084224 * (c-4)^4 + taylorThree 4 x * (c-4)^3 + taylorTwo 4 x * (c-4)^2 +
        taylorOne 4 x * (c-4) + resonanceQuartic 4 x := by
    simp only [taylorOne, taylorTwo, taylorThree, cubicCoeff, quadraticCoeff, linearCoeff,
      resonanceQuartic_formula]
    ring
  have hc4 : 0 ≤ c-4 := sub_nonneg.mpr h''''
  have hpositive : 0 < taylorThree 4 x ∧ 0 < taylorTwo 4 x ∧ 0 < taylorOne 4 x ∧
      0 < resonanceQuartic 4 x := by
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [taylorOne, taylorTwo, taylorThree, cubicCoeff, quadraticCoeff, linearCoeff,
        resonanceQuartic_formula]
  obtain ⟨h3, h2, h1, h0⟩ := hpositive
  rw [he]
  positivity

private theorem low_region_derivative_no_two (x a b : ℝ) (hx : 4 ≤ x) (hab : a < b)
    (hb : b < -1 / 2) :
    ¬ ((resonancePolynomial x).derivative.eval a = 0 ∧
       (resonancePolynomial x).derivative.eval b = 0) := by
  let B := 74680704 * x + 163586304
  let C₀ := 18670176 * x^2 - 31116960 * x + 51212448
  let D := 20226024 * x^2 - 14821128 * x - 16909872
  have hB : 0 < B := by dsimp [B]; linarith
  have hC : 0 < C₀ := by dsimp [C₀]; nlinarith [sq_nonneg (x-4)]
  have hD : 0 < D := by dsimp [D]; nlinarith [sq_nonneg (x-4)]
  have hderivative (y : ℝ) :
      (resonancePolynomial x).derivative.eval (-y-1/2) =
        -(4 * 448084224 * y^3 - 3 * B * y^2 - 2 * C₀ * y - D) := by
    simp [resonancePolynomial, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_pow, B, C₀, D]
    ring
  have hn (y : ℝ) (hy : 0 < y) (hroot : (resonancePolynomial x).derivative.eval (-y-1/2) = 0) :
      (4 * 448084224 : ℝ) = 3 * B / y + 2 * C₀ / y^2 + D / y^3 := by
    rw [hderivative] at hroot
    calc
      _ = (3 * B * y^2 + 2 * C₀ * y + D) / y^3 := by
        apply (eq_div_iff (pow_ne_zero 3 hy.ne')).2
        linear_combination -hroot
      _ = _ := by field_simp
  intro h
  let u := -b-1/2
  let v := -a-1/2
  have hu : 0 < u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u, v]; linarith
  have hv : 0 < v := hu.trans huv
  have hbu : -u-1/2 = b := by dsimp [u]; ring
  have hav : -v-1/2 = a := by dsimp [v]; ring
  have hnu := hn u hu (by rw [hbu]; exact h.2)
  have hnv := hn v hv (by rw [hav]; exact h.1)
  have h1 := div_lt_div_of_pos_left (by positivity : 0 < 3*B) hu huv
  have h2 := div_lt_div_of_pos_left (by positivity : 0 < 2*C₀) (pow_pos hu 2)
    (pow_lt_pow_left₀ huv hu.le (by decide : (2 : ℕ) ≠ 0))
  have h3 := div_lt_div_of_pos_left hD (pow_pos hu 3)
    (pow_lt_pow_left₀ huv hu.le (by decide : (3 : ℕ) ≠ 0))
  linarith

private theorem derivative_root_between (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) : ∃ z ∈ Ioo a b, p.derivative.eval z = 0 := by
  obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hab p.continuousOn (ha.trans hb.symm)
  exact ⟨z, hz, by rwa [← p.deriv]⟩

theorem resonancePolynomial_low_frequency_two_simple_roots (x : ℝ)
    (hx : x = 4 ∨ x = 9 ∨ x = 16 ∨ x = 25 ∨ x = 36) :
    (resonancePolynomial x).roots.toFinset.card = 2 ∧ (resonancePolynomial x).roots.Nodup := by
  classical
  let p := resonancePolynomial x
  have hp : p ≠ 0 := resonancePolynomial_ne_zero x
  have hx4 : 4 ≤ x := by rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hs1 : 0 < p.eval (-x) := by
    change 0 < (resonancePolynomial x).eval (-x)
    rw [eval_resonancePolynomial, resonanceQuartic_formula]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hs2 : p.eval (-x/4) < 0 := by
    change (resonancePolynomial x).eval (-x/4) < 0
    rw [eval_resonancePolynomial, resonanceQuartic_formula]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hs3 : 0 < p.eval (-1/2) := by
    change 0 < (resonancePolynomial x).eval (-1/2)
    rw [eval_resonancePolynomial]
    exact low_resonance_pos_of_ge_neg_half _ _ hx le_rfl
  obtain ⟨a, ha, ha0⟩ := interval_root (p := p) (by linarith) (Or.inr ⟨hs1, hs2⟩)
  obtain ⟨b, hb, hb0⟩ := interval_root (p := p) (by linarith) (Or.inl ⟨hs2, hs3⟩)
  have hab : a < b := ha.2.trans hb.1
  have hroot_lt {z : ℝ} (hz : p.eval z = 0) : z < -1/2 := by
    by_contra! h
    change (resonancePolynomial x).eval z = 0 at hz
    rw [eval_resonancePolynomial] at hz
    exact (ne_of_gt (low_resonance_pos_of_ge_neg_half _ _ hx h)) hz
  have hnoThree (s t u : ℝ) (hst : s < t) (htu : t < u) (hs : p.eval s = 0)
      (ht : p.eval t = 0) (hu : p.eval u = 0) : False := by
    obtain ⟨r, hr, hr0⟩ := derivative_root_between p hst hs ht
    obtain ⟨v, hv, hv0⟩ := derivative_root_between p htu ht hu
    exact low_region_derivative_no_two x r v hx4 (hr.2.trans hv.1)
      (hv.2.trans (hroot_lt hu)) ⟨hr0, hv0⟩
  have hroot {z : ℝ} (hz : p.eval z = 0) : z = a ∨ z = b := by
    rcases lt_trichotomy z a with h | h | h
    · exact False.elim (hnoThree z a b h hab hz ha0 hb0)
    · exact Or.inl h
    rcases lt_trichotomy z b with h' | h' | h'
    · exact False.elim (hnoThree a z b h h' ha0 hz hb0)
    · exact Or.inr h'
    · exact False.elim (hnoThree a b z hab h' ha0 hb0 hz)
  have hset : p.roots.toFinset = {a,b} := by
    ext z
    rw [Multiset.mem_toFinset, mem_roots hp]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hroot, fun h => h.elim (fun e => e ▸ ha0) (fun e => e ▸ hb0)⟩
  have hcard : p.roots.toFinset.card = 2 := by rw [hset]; simp [hab.ne]
  refine ⟨hcard, Multiset.nodup_iff_count_eq_one.mpr ?_⟩
  intro z hz
  change p.roots.count z = 1
  have hcount : 0 < p.roots.count z := Multiset.count_pos.mpr hz
  rw [mem_roots hp] at hz
  obtain ⟨r, hr, hr0⟩ := derivative_root_between p hab ha0 hb0
  have hsimple : ¬ 1 < p.roots.count z := by
    rw [count_roots, one_lt_rootMultiplicity_iff_isRoot hp]
    rintro ⟨_, hz'⟩
    rcases hroot hz with hza | hzb
    · rw [hza] at hz'
      exact low_region_derivative_no_two x a r hx4 hr.1 (hr.2.trans hb.2) ⟨hz', hr0⟩
    · rw [hzb] at hz'
      exact low_region_derivative_no_two x r b hx4 hr.2 hb.2 ⟨hr0, hz'⟩
  omega

theorem resonancePolynomial_integer_mode_root_count (m : ℤ) (hm : 2 ≤ m.natAbs) :
    let p := resonancePolynomial ((m : ℝ)^2)
    p.roots.toFinset.card = (if m.natAbs ≤ 6 then 2 else 4) ∧ p.roots.Nodup := by
  have hi : (m.natAbs : ℤ)^2 = m^2 := Int.natAbs_eq_iff_sq_eq.mp (Int.natAbs_natCast m.natAbs)
  have hcast : (m : ℝ)^2 = (m.natAbs : ℝ)^2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℝ)) hi.symm
  dsimp only
  rw [hcast]
  by_cases h : m.natAbs ≤ 6
  · rw [ite_eq_left h]
    apply resonancePolynomial_low_frequency_two_simple_roots
    have hmodes : m.natAbs = 2 ∨ m.natAbs = 3 ∨ m.natAbs = 4 ∨ m.natAbs = 5 ∨ m.natAbs = 6 := by
      omega
    rcases hmodes with he | he | he | he | he <;> rw [he] <;> norm_num
  · rw [ite_eq_right h]
    apply resonancePolynomial_high_frequency_four_simple_roots
    have h7 : 7 ≤ m.natAbs := by omega
    have hr : (7 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast h7
    nlinarith [sq_nonneg ((m.natAbs : ℝ) - 7)]

/-- The same resonance equation as a cubic in the squared toroidal frequency. -/
noncomputable def resonanceFrequencyPolynomial (c : ℝ) : ℝ[X] :=
  C 1166886 * X^3 + C (-18670176*c^2 + 1555848*c + 4244184) * X^2 +
    C (74680704*c^3 + 143138016*c^2 + 72306360*c + 6728862) * X +
    C (448084224*c^4 + 1059754752*c^3 + 866293344*c^2 + 278609520*c + 26094521)

theorem eval_resonanceFrequencyPolynomial (c x : ℝ) :
    (resonanceFrequencyPolynomial c).eval x = resonanceQuartic c x := by
  rw [resonanceQuartic_formula]
  simp [resonanceFrequencyPolynomial]
  ring

theorem resonanceFrequencyPolynomial_natDegree (c : ℝ) :
    (resonanceFrequencyPolynomial c).natDegree = 3 := by
  unfold resonanceFrequencyPolynomial
  compute_degree!

theorem resonance_mode_candidates_finite (c : ℝ) :
    {m : ℕ | resonanceQuartic c ((m : ℝ)^2) = 0}.Finite := by
  classical
  let p := resonanceFrequencyPolynomial c
  have hp : p ≠ 0 := by
    intro h
    have hd : p.natDegree = 3 := resonanceFrequencyPolynomial_natDegree c
    rw [h, natDegree_zero] at hd
    omega
  let freq : ℕ → ℝ := fun m => (m : ℝ)^2
  have hinj : Function.Injective freq := by
    intro a b h
    have e : (a : ℝ) = (b : ℝ) := (sq_eq_sq₀ (by positivity) (by positivity)).mp h
    exact_mod_cast e
  have hpre := p.roots.toFinset.finite_toSet.preimage hinj.injOn
  apply hpre.subset
  intro m hm
  change freq m ∈ p.roots.toFinset
  rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
  change (resonanceFrequencyPolynomial c).eval (freq m) = 0
  rw [eval_resonanceFrequencyPolynomial]
  exact hm

noncomputable def highBracketLower (i : Fin 4) (x : ℝ) : ℝ := ![-x, -x/4, 0, x/14] i

noncomputable def highBracketUpper (i : Fin 4) (x : ℝ) : ℝ := ![-x/4, 0, x/14, x] i

noncomputable def highBracketOrientation (i : Fin 4) : ℝ := ![(-1 : ℝ), 1, -1, 1] i

theorem highBracketOrientation_ne_zero (i : Fin 4) : highBracketOrientation i ≠ 0 := by
  fin_cases i <;> norm_num [highBracketOrientation]

theorem high_brackets_ordered (i j : Fin 4) (x : ℝ) (hx : 49 ≤ x) (hij : i < j) :
    highBracketUpper i x ≤ highBracketLower j x := by
  fin_cases i <;> fin_cases j <;> norm_num [highBracketLower, highBracketUpper] at * <;> linarith

theorem high_brackets_cross (i : Fin 4) (x : ℝ) (hx : 49 ≤ x) :
    (resonanceQuartic (highBracketLower i x) x < 0 ∧ 0 < resonanceQuartic (highBracketUpper i x) x) ∨
    (0 < resonanceQuartic (highBracketLower i x) x ∧ resonanceQuartic (highBracketUpper i x) x < 0) := by
  fin_cases i
  · exact Or.inr ⟨resonance_bracket_one hx, resonance_bracket_two hx⟩
  · exact Or.inl ⟨resonance_bracket_two hx, resonance_bracket_three hx⟩
  · exact Or.inr ⟨resonance_bracket_three hx, resonance_bracket_four hx⟩
  · exact Or.inl ⟨resonance_bracket_four hx, resonance_bracket_five hx⟩

theorem high_brackets_cross_oriented (i : Fin 4) (x : ℝ) (hx : 49 ≤ x) :
    highBracketOrientation i * resonanceQuartic (highBracketLower i x) x < 0 ∧
    0 < highBracketOrientation i * resonanceQuartic (highBracketUpper i x) x := by
  fin_cases i
  · change (-1 : ℝ) * resonanceQuartic (-x) x < 0 ∧ 0 < (-1 : ℝ) * resonanceQuartic (-x/4) x
    constructor <;> linarith [resonance_bracket_one hx, resonance_bracket_two hx]
  · change (1 : ℝ) * resonanceQuartic (-x/4) x < 0 ∧ 0 < (1 : ℝ) * resonanceQuartic 0 x
    constructor <;> linarith [resonance_bracket_two hx, resonance_bracket_three hx]
  · change (-1 : ℝ) * resonanceQuartic 0 x < 0 ∧ 0 < (-1 : ℝ) * resonanceQuartic (x/14) x
    constructor <;> linarith [resonance_bracket_three hx, resonance_bracket_four hx]
  · change (1 : ℝ) * resonanceQuartic (x/14) x < 0 ∧ 0 < (1 : ℝ) * resonanceQuartic x x
    constructor <;> linarith [resonance_bracket_four hx, resonance_bracket_five hx]

private theorem high_bracket_root (i : Fin 4) (x : ℝ) (hx : 49 ≤ x) :
    ∃ r ∈ Ioo (highBracketLower i x) (highBracketUpper i x), resonanceQuartic r x = 0 := by
  have hi : highBracketLower i x < highBracketUpper i x := by
    fin_cases i <;> norm_num [highBracketLower, highBracketUpper] <;> linarith
  obtain ⟨r, hr, hr0⟩ := interval_root (p := resonancePolynomial x) hi
    (by simpa only [eval_resonancePolynomial] using high_brackets_cross i x hx)
  exact ⟨r, hr, by simpa only [eval_resonancePolynomial] using hr0⟩

noncomputable def highResonanceRoot (i : Fin 4) (x : ℝ) : ℝ :=
  if hx : 49 ≤ x then Classical.choose (high_bracket_root i x hx) else 0

theorem highResonanceRoot_mem (i : Fin 4) (x : ℝ) (hx : 49 ≤ x) :
    highResonanceRoot i x ∈ Ioo (highBracketLower i x) (highBracketUpper i x) ∧
    resonanceQuartic (highResonanceRoot i x) x = 0 := by
  rw [highResonanceRoot, dite_eq_left hx]
  exact Classical.choose_spec (high_bracket_root i x hx)

theorem highResonanceRoot_exhausts (x c : ℝ) (hx : 49 ≤ x) (hc : resonanceQuartic c x = 0) :
    ∃ i, c = highResonanceRoot i x := by
  classical
  let p := resonancePolynomial x
  let seen : Finset ℝ := Finset.univ.image (fun i => highResonanceRoot i x)
  have hlt {i j : Fin 4} (hij : i < j) : highResonanceRoot i x < highResonanceRoot j x := by
    have hi := (highResonanceRoot_mem i x hx).1
    have hj := (highResonanceRoot_mem j x hx).1
    exact hi.2.trans ((high_brackets_ordered i j x hx hij).trans_lt hj.1)
  have hinj : Function.Injective (fun i => highResonanceRoot i x) := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((hlt hij).ne he)
    · exact hij
    · exact False.elim ((hlt hij).ne he.symm)
  have hcard : seen.card = 4 := by
    unfold seen
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hp : p ≠ 0 := resonancePolynomial_ne_zero x
  have hsub : seen ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
    exact (eval_resonancePolynomial _ x).trans (highResonanceRoot_mem i x hx).2
  have heq : seen = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsub
    (by rw [hcard]; exact (resonancePolynomial_high_frequency_four_simple_roots x hx).1.le)
  have hm : c ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
    exact (eval_resonancePolynomial _ x).trans hc
  rw [← heq] at hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  exact ⟨i, hi.symm⟩

theorem highResonanceRoot_unique (i : Fin 4) (x c : ℝ) (hx : 49 ≤ x)
    (hb : c ∈ Ioo (highBracketLower i x) (highBracketUpper i x))
    (h : resonanceQuartic c x = 0) : c = highResonanceRoot i x := by
  obtain ⟨j, rfl⟩ := highResonanceRoot_exhausts x c hx h
  have hj := (highResonanceRoot_mem j x hx).1
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hb.2.not_ge ((high_brackets_ordered i j x hx hij).trans hj.1.le))
  · rw [hij]
  · exact False.elim (hj.2.not_ge ((high_brackets_ordered j i x hx hij).trans hb.1.le))

end GarrenBoozer.Pressure
