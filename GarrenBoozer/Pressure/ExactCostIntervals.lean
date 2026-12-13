import GarrenBoozer.Pressure.ComparisonCertificate
import GarrenBoozer.Pressure.ResonanceRoots

/-! Integer interval certificates for the two mode-two cost comparisons. -/

namespace GarrenBoozer.Pressure

open ComparisonData

private def cadd : List ℤ → List ℤ → List ℤ := addCoeffs (· + ·)
private def cmul : List ℤ → List ℤ → List ℤ := mulCoeffs 0 (· + ·) (· * ·)
private def csub (p q : List ℤ) : List ℤ := cadd p (q.map (- ·))

private theorem eval_cadd (x : ℝ) (p q : List ℤ) : evalInt x (cadd p q) = evalInt x p + evalInt x q :=
  evalInt_add x p q

private theorem eval_cmul (x : ℝ) (p q : List ℤ) : evalInt x (cmul p q) = evalInt x p * evalInt x q :=
  evalInt_mul x p q

private theorem eval_csub (x : ℝ) (p q : List ℤ) : evalInt x (csub p q) = evalInt x p - evalInt x q := by
  rw [csub, eval_cadd, evalInt_neg, sub_eq_add_neg]

private theorem eval_int_single (x : ℝ) (a : ℤ) : evalInt x [a] = a := by simp [evalInt, evalCoeffs]

private def homogeneousCompose (num den : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => cadd (cmul [a] (powCoeffs den (as.length + 1))) (cmul num (homogeneousCompose num den as))

private theorem eval_homogeneousCompose (x : ℝ) (p num den : List ℤ) (hden : evalInt x den ≠ 0) :
    evalInt x (homogeneousCompose num den p) =
      (evalInt x den)^p.length * evalInt (evalInt x num / evalInt x den) p := by
  induction p with
  | nil => simp [homogeneousCompose, evalInt, evalCoeffs]
  | cons a p ih =>
    rw [homogeneousCompose, eval_cadd, eval_cmul, eval_cmul, eval_int_single, evalInt_pow, ih]
    simp only [List.length_cons, evalInt, evalCoeffs, Int.coe_castRingHom] at *
    field_simp
    ring

private def intervalPolynomial (low high denom : ℤ) (p : List ℤ) : List ℤ :=
  homogeneousCompose [low, high] [denom, denom] p

private def checkPositive (p : List ℤ) : Bool := !p.isEmpty && p.all (fun a => decide (0 < a))

private theorem interval_positive (p : List ℤ) (c : ℝ) (low high denom : ℤ) (hdenom : 0 < denom)
    (hl : (low : ℝ) ≤ (denom : ℝ)*c) (hh : (denom : ℝ)*c < high)
    (hcheck : checkPositive (intervalPolynomial low high denom p) = true) : 0 < evalInt c p := by
  have hdenomR : (0 : ℝ) < denom := by exact_mod_cast hdenom
  have hright : 0 < (high : ℝ) - (denom : ℝ)*c := sub_pos.mpr hh
  let v := ((denom : ℝ)*c - low)/(high - (denom : ℝ)*c)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hl) hright.le
  have hd : 0 < evalInt v [denom,denom] := by
    simp [evalInt, evalCoeffs]
    positivity
  have heval : evalInt v [low,high] / evalInt v [denom,denom] = c := by
    apply (div_eq_iff hd.ne').2
    simp only [evalInt, evalCoeffs, mul_zero, add_zero]
    dsimp [v]
    field_simp
    ring
  have hn : intervalPolynomial low high denom p ≠ [] := by
    intro hz
    simp [checkPositive, hz] at hcheck
  have hc := (Bool.and_eq_true_iff.mp hcheck).2
  have hpos := positive_int_coeff_eval v hv _ hn hc
  rw [intervalPolynomial, eval_homogeneousCompose v p _ _ hd.ne', heval] at hpos
  exact pos_of_mul_pos_right hpos (pow_nonneg hd.le _)

private theorem specializeAtInt (c : ℝ) (x : ℤ) (p : List (List ℤ)) :
    evalBivariate c (x : ℝ) p = evalInt c (p.map (evalInt x)) := by
  unfold evalBivariate evalInt
  rw [evalCoeffs_map_input]
  congr 1
  funext row
  change evalCoeffs (Int.castRingHom ℝ) (x : ℝ) row =
    (Int.castRingHom ℝ) (evalCoeffs (Int.castRingHom ℤ) x row)
  rw [evalCoeffs_map]
  congr 1

private def num4 : List ℤ := ratioNumerator.map (evalInt (4 : ℤ))
private def den4 : List ℤ := ratioDenominator.map (evalInt (4 : ℤ))

-- The row coefficients A and B scaled by 21, with x=4.
private def a4 : List ℤ := [-662,-168]
private def b4 : List ℤ := [258,504]
private def bweight4 : List ℤ := cmul [4] (powCoeffs b4 2)
private def numF4 : List ℤ := cmul num4 (powCoeffs (cadd bweight4 (powCoeffs a4 2)) 2)
private def denF4 : List ℤ := cmul den4 (powCoeffs bweight4 2)

noncomputable def pressureRadialSquaredCostModeTwo (c : ℝ) : ℝ := evalInt c numF4 / evalInt c denF4

theorem pressureUnitSquaredCost_mode_two (c : ℝ) :
    pressureUnitSquaredCost c 4 = evalInt c num4 / evalInt c den4 := by
  unfold pressureUnitSquaredCost pressureRatioNumerator pressureRatioDenominator num4 den4
  exact congrArg₂ (· / ·) (specializeAtInt c 4 ratioNumerator) (specializeAtInt c 4 ratioDenominator)

theorem pressureRadialSquaredCost_mode_two (c : ℝ) (hc : resonanceQuartic c 4 = 0) :
    pressureRadialSquaredCost c 4 = pressureRadialSquaredCostModeTwo c := by
  rw [pressureRadialSquaredCost, pressureUnitSquaredCost_mode_two]
  unfold pressureRadialSquaredCostModeTwo
  simp only [numF4, denF4, eval_cmul, evalInt_pow, eval_cadd, bweight4, eval_int_single]
  rw [pressurePolarizationSize, div_pow, div_mul_div_comm]
  have hA : evalInt c a4 = 21 * (-2 * (84*c + 63*4 + 79) / 21) := by
    simp [a4, evalInt, evalCoeffs]
    ring
  have hB : evalInt c b4 = 21 * (2 * (84*c + 43) / 7) := by
    simp [b4, evalInt, evalCoeffs]
    ring
  rw [hA, hB]
  have hB0 : 2 * (84 * c + 43) / 7 ≠ 0 := pressure_torsion_coefficient_ne_zero c 4 le_rfl hc
  by_cases hd : evalInt c den4 = 0
  · rw [hd, zero_mul, zero_mul, div_zero, div_zero]
  · field_simp
    ring

private def lowerProbe (num den : List ℤ) (cost : ℤ) : List ℤ :=
  csub (cmul [1000000^2] num) (cmul [cost^2] den)

private def upperProbe (num den : List ℤ) (cost : ℤ) : List ℤ :=
  csub (cmul [(cost+1)^2] den) (cmul [1000000^2] num)

private theorem interval_ratio_bounds (num den : List ℤ) (c : ℝ) (low high denom cost : ℤ)
    (hdenom : 0 < denom) (hl : (low : ℝ) ≤ (denom : ℝ)*c) (hh : (denom : ℝ)*c < high)
    (hD : checkPositive (intervalPolynomial low high denom den) = true)
    (hL : checkPositive (intervalPolynomial low high denom (lowerProbe num den cost)) = true)
    (hU : checkPositive (intervalPolynomial low high denom (upperProbe num den cost)) = true) :
    ((cost : ℝ)/1000000)^2 < evalInt c num / evalInt c den ∧
      evalInt c num / evalInt c den < (((cost : ℝ)+1)/1000000)^2 := by
  have hd := interval_positive den c low high denom hdenom hl hh hD
  have hlow := interval_positive _ c low high denom hdenom hl hh hL
  have hhigh := interval_positive _ c low high denom hdenom hl hh hU
  simp only [lowerProbe, eval_csub, eval_cmul, eval_int_single, Int.cast_pow, Int.cast_ofNat] at hlow
  simp only [upperProbe, eval_csub, eval_cmul, eval_int_single, Int.cast_pow, Int.cast_ofNat,
    Int.cast_add, Int.cast_one] at hhigh
  constructor
  · apply (lt_div_iff₀ hd).2
    linear_combination hlow / (1000000:ℝ)^2
  · apply (div_lt_iff₀ hd).2
    linear_combination hhigh / (1000000:ℝ)^2

set_option maxRecDepth 8192 in
theorem pressureModeTwo_left_squared_cost_intervals (c : ℝ)
    (hl : -205740474697671909103368954 ≤ 100000000000000000000000000*c) (hh : 100000000000000000000000000*c < -205740474697671909103368953) :
    (115.547260 : ℝ)^2 < pressureRadialSquaredCostModeTwo c ∧
      pressureRadialSquaredCostModeTwo c < (115.547261 : ℝ)^2 ∧
      (110.971082 : ℝ)^2 < pressureUnitSquaredCost c 4 ∧
      pressureUnitSquaredCost c 4 < (110.971083 : ℝ)^2 := by
  rw [pressureUnitSquaredCost_mode_two, pressureRadialSquaredCostModeTwo]
  have hr := interval_ratio_bounds numF4 denF4 c (-205740474697671909103368954) (-205740474697671909103368953) 100000000000000000000000000 115547260
    (by decide) (by exact_mod_cast hl) (by exact_mod_cast hh) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := interval_ratio_bounds num4 den4 c (-205740474697671909103368954) (-205740474697671909103368953) 100000000000000000000000000 110971082
    (by decide) (by exact_mod_cast hl) (by exact_mod_cast hh) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hr hu ⊢
  exact ⟨hr.1, hr.2, hu.1, hu.2⟩

set_option maxRecDepth 8192 in
theorem pressureModeTwo_right_squared_cost_intervals (c : ℝ)
    (hl : -64687307268849636360298777 ≤ 100000000000000000000000000*c) (hh : 100000000000000000000000000*c < -64687307268849636360298776) :
    (432.744614 : ℝ)^2 < pressureRadialSquaredCostModeTwo c ∧
      pressureRadialSquaredCostModeTwo c < (432.744615 : ℝ)^2 ∧
      (24.669679 : ℝ)^2 < pressureUnitSquaredCost c 4 ∧
      pressureUnitSquaredCost c 4 < (24.669680 : ℝ)^2 := by
  rw [pressureUnitSquaredCost_mode_two, pressureRadialSquaredCostModeTwo]
  have hr := interval_ratio_bounds numF4 denF4 c (-64687307268849636360298777) (-64687307268849636360298776) 100000000000000000000000000 432744614
    (by decide) (by exact_mod_cast hl) (by exact_mod_cast hh) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := interval_ratio_bounds num4 den4 c (-64687307268849636360298777) (-64687307268849636360298776) 100000000000000000000000000 24669679
    (by decide) (by exact_mod_cast hl) (by exact_mod_cast hh) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hr hu ⊢
  exact ⟨hr.1, hr.2, hu.1, hu.2⟩

open Polynomial Set

private theorem roots_covered_by_intervals {n : ℕ} (p : ℝ[X]) (hp : p ≠ 0)
    (bounds : Fin n → ℝ × ℝ)
    (hordered : ∀ i j, i < j → (bounds i).2 ≤ (bounds j).1)
    (hroot : ∀ i, ∃ r ∈ Ioo (bounds i).1 (bounds i).2, p.eval r = 0)
    (hcount : p.roots.toFinset.card = n) (c : ℝ) (hc : p.eval c = 0) :
    ∃ i, c ∈ Ioo (bounds i).1 (bounds i).2 := by
  classical
  choose r hr hr0 using hroot
  have hinj : Function.Injective r := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((hr i).2.not_ge ((hordered i j hij).trans (he.symm ▸ (hr j).1.le)))
    · exact hij
    · exact False.elim ((hr j).2.not_ge ((hordered j i hij).trans (he ▸ (hr i).1.le)))
  let seen : Finset ℝ := Finset.univ.image r
  have hseen : seen.card = n := by
    unfold seen
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hsub : seen ⊆ p.roots.toFinset := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
    exact hr0 i
  have hsame : seen = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by rw [hcount, hseen])
  have hmem : c ∈ p.roots.toFinset := by rwa [Multiset.mem_toFinset, mem_roots hp, IsRoot]
  rw [← hsame] at hmem
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨i, hr i⟩

private noncomputable def modeTwoBrackets : Fin 2 → ℝ × ℝ :=
  ![((-205740474697671909103368954 : ℝ)/100000000000000000000000000, (-205740474697671909103368953 : ℝ)/100000000000000000000000000),
    ((-64687307268849636360298777 : ℝ)/100000000000000000000000000, (-64687307268849636360298776 : ℝ)/100000000000000000000000000)]

private theorem modeTwoBrackets_contain_roots (i : Fin 2) :
    ∃ r ∈ Ioo (modeTwoBrackets i).1 (modeTwoBrackets i).2, (resonancePolynomial 4).eval r = 0 := by
  fin_cases i
  · apply interval_root (by norm_num [modeTwoBrackets])
    right
    constructor <;> norm_num [modeTwoBrackets, eval_resonancePolynomial, resonanceQuartic_formula]
  · apply interval_root (by norm_num [modeTwoBrackets])
    left
    constructor <;> norm_num [modeTwoBrackets, eval_resonancePolynomial, resonanceQuartic_formula]

theorem pressureModeTwo_root_in_cost_brackets (c : ℝ) (h : resonanceQuartic c 4 = 0) :
    (-205740474697671909103368954 < 100000000000000000000000000*c ∧ 100000000000000000000000000*c < -205740474697671909103368953) ∨
      (-64687307268849636360298777 < 100000000000000000000000000*c ∧ 100000000000000000000000000*c < -64687307268849636360298776) := by
  have hcount := (resonancePolynomial_low_frequency_two_simple_roots 4 (Or.inl rfl)).1
  have hne : resonancePolynomial 4 ≠ 0 := by
    intro hz
    rw [hz] at hcount
    simp at hcount
  have hordered : ∀ i j : Fin 2, i < j → (modeTwoBrackets i).2 ≤ (modeTwoBrackets j).1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [modeTwoBrackets] at *
  obtain ⟨i, hi⟩ := roots_covered_by_intervals _ hne modeTwoBrackets hordered
    modeTwoBrackets_contain_roots hcount c (by rwa [eval_resonancePolynomial])
  fin_cases i
  · left
    have hs : (-205740474697671909103368954 : ℝ)/100000000000000000000000000 < c ∧ c < (-205740474697671909103368953 : ℝ)/100000000000000000000000000 := hi
    constructor <;> linarith [hs.1, hs.2]
  · right
    have hs : (-64687307268849636360298777 : ℝ)/100000000000000000000000000 < c ∧ c < (-64687307268849636360298776 : ℝ)/100000000000000000000000000 := hi
    constructor <;> linarith [hs.1, hs.2]

theorem pressureModeTwo_both_cost_brackets_are_nonempty :
    (∃ c : ℝ, resonanceQuartic c 4 = 0 ∧
      -205740474697671909103368954 < 100000000000000000000000000*c ∧ 100000000000000000000000000*c < -205740474697671909103368953) ∧
    (∃ c : ℝ, resonanceQuartic c 4 = 0 ∧
      -64687307268849636360298777 < 100000000000000000000000000*c ∧ 100000000000000000000000000*c < -64687307268849636360298776) := by
  obtain ⟨a, ha, ha0⟩ := modeTwoBrackets_contain_roots 0
  obtain ⟨b, hb, hb0⟩ := modeTwoBrackets_contain_roots 1
  change (-205740474697671909103368954 : ℝ)/100000000000000000000000000 < a ∧ a < (-205740474697671909103368953 : ℝ)/100000000000000000000000000 at ha
  change (-64687307268849636360298777 : ℝ)/100000000000000000000000000 < b ∧ b < (-64687307268849636360298776 : ℝ)/100000000000000000000000000 at hb
  rw [eval_resonancePolynomial] at ha0 hb0
  exact ⟨⟨a, ha0, by linarith [ha.1], by linarith [ha.2]⟩,
    ⟨b, hb0, by linarith [hb.1], by linarith [hb.2]⟩⟩

private def bracketScale : ℤ := 100000000000000000000000000

private noncomputable def integerBracket (low : ℤ) : ℝ × ℝ :=
  ((low : ℝ) / (bracketScale : ℝ), ((low+1 : ℤ) : ℝ) / (bracketScale : ℝ))

private def signedLowerProbe (x low : ℤ) : Bool :=
  checkPositive (intervalPolynomial low (low+1) bracketScale (comparisonRemainder.map (evalInt x))) &&
    checkPositive (intervalPolynomial low (low+1) bracketScale (ratioDenominator.map (evalInt x)))

private theorem anchoredComparison {n : ℕ} (x : ℤ) (low : Fin n → ℤ) (hn : n ≠ 0)
    (hcount : (resonancePolynomial (x : ℝ)).roots.toFinset.card = n)
    (hord : ∀ i j, i < j → low i + 1 ≤ low j)
    (hsigns : ∀ i, let a := (integerBracket (low i)).1; let b := (integerBracket (low i)).2
      (resonanceQuartic a (x : ℝ) < 0 ∧ 0 < resonanceQuartic b (x : ℝ)) ∨
      (0 < resonanceQuartic a (x : ℝ) ∧ resonanceQuartic b (x : ℝ) < 0))
    (hcheck : ∀ i, signedLowerProbe x (low i) = true)
    (c : ℝ) (hc : resonanceQuartic c (x : ℝ) = 0) :
    0 < comparisonRemainderEval c (x : ℝ) ∧ 0 < pressureRatioDenominator c (x : ℝ) := by
  let p := resonancePolynomial (x : ℝ)
  have hp : p ≠ 0 := by
    intro hz
    change p.roots.toFinset.card = n at hcount
    rw [hz] at hcount
    simp at hcount
    exact hn hcount.symm
  have hD : (0 : ℝ) < (bracketScale : ℝ) := by norm_num [bracketScale]
  have hordered : ∀ i j, i < j → (integerBracket (low i)).2 ≤ (integerBracket (low j)).1 := by
    intro i j hij
    apply (div_le_div_iff_of_pos_right hD).2
    exact_mod_cast hord i j hij
  have hroot : ∀ i, ∃ r ∈ Ioo (integerBracket (low i)).1 (integerBracket (low i)).2, p.eval r = 0 := by
    intro i
    apply interval_root
    · apply (div_lt_div_iff_of_pos_right hD).2
      exact_mod_cast (show low i < low i + 1 by omega)
    · simpa [p, eval_resonancePolynomial] using hsigns i
  obtain ⟨i, hi⟩ := roots_covered_by_intervals p hp (integerBracket ∘ low) hordered hroot hcount c
    (by simpa [p, eval_resonancePolynomial] using hc)
  have hl : (low i : ℝ) ≤ (bracketScale : ℝ)*c := by
    have ht := ((div_lt_iff₀ hD).1 hi.1).le
    simpa [mul_comm] using ht
  have hh : (bracketScale : ℝ)*c < ((low i+1 : ℤ) : ℝ) := by
    have ht := (lt_div_iff₀ hD).1 hi.2
    simpa [mul_comm] using ht
  have hs := Bool.and_eq_true_iff.mp (hcheck i)
  unfold comparisonRemainderEval pressureRatioDenominator
  rw [specializeAtInt, specializeAtInt]
  exact ⟨interval_positive _ c _ _ _ (by decide) hl hh hs.1,
    interval_positive _ c _ _ _ (by decide) hl hh hs.2⟩

private def anchorLowers9 : Fin 2 → ℤ := ![-358657492715965734259670574, -85697816614580835499460841]
private def anchorLowers16 : Fin 2 → ℤ := ![-571869278173204516905980160, -107043478106719157101857380]
private def anchorLowers25 : Fin 2 → ℤ := ![-845600684348825790271924073, -129215942209242301497845007]
private def anchorLowers36 : Fin 2 → ℤ := ![-1179973011607650398460258700, -151997396399174902247780368]
private def anchorLowers49 : Fin 4 → ℤ :=
  ![-1575042805374191311807668980, -175213608432799571856655824,
    304570408610440650738227546, 392511402021947058322922653]

set_option maxRecDepth 4096 in
private theorem pressure_comparison_at_anchor9 (c : ℝ) (hc : resonanceQuartic c 9 = 0) :
    0 < comparisonRemainderEval c 9 ∧ 0 < pressureRatioDenominator c 9 := by
  have hcount := (resonancePolynomial_low_frequency_two_simple_roots 9 (by norm_num)).1
  refine anchoredComparison 9 anchorLowers9 (by decide) (by exact hcount) ?_ ?_ ?_ c hc
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [anchorLowers9] at *
  · intro i
    fin_cases i <;> norm_num [anchorLowers9, integerBracket, bracketScale, resonanceQuartic_formula]
  · intro i
    fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem pressure_comparison_at_anchor16 (c : ℝ) (hc : resonanceQuartic c 16 = 0) :
    0 < comparisonRemainderEval c 16 ∧ 0 < pressureRatioDenominator c 16 := by
  have hcount := (resonancePolynomial_low_frequency_two_simple_roots 16 (by norm_num)).1
  refine anchoredComparison 16 anchorLowers16 (by decide) (by exact hcount) ?_ ?_ ?_ c hc
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [anchorLowers16] at *
  · intro i
    fin_cases i <;> norm_num [anchorLowers16, integerBracket, bracketScale, resonanceQuartic_formula]
  · intro i
    fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem pressure_comparison_at_anchor25 (c : ℝ) (hc : resonanceQuartic c 25 = 0) :
    0 < comparisonRemainderEval c 25 ∧ 0 < pressureRatioDenominator c 25 := by
  have hcount := (resonancePolynomial_low_frequency_two_simple_roots 25 (by norm_num)).1
  refine anchoredComparison 25 anchorLowers25 (by decide) (by exact hcount) ?_ ?_ ?_ c hc
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [anchorLowers25] at *
  · intro i
    fin_cases i <;> norm_num [anchorLowers25, integerBracket, bracketScale, resonanceQuartic_formula]
  · intro i
    fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem pressure_comparison_at_anchor36 (c : ℝ) (hc : resonanceQuartic c 36 = 0) :
    0 < comparisonRemainderEval c 36 ∧ 0 < pressureRatioDenominator c 36 := by
  have hcount := (resonancePolynomial_low_frequency_two_simple_roots 36 (by norm_num)).1
  refine anchoredComparison 36 anchorLowers36 (by decide) (by exact hcount) ?_ ?_ ?_ c hc
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [anchorLowers36] at *
  · intro i
    fin_cases i <;> norm_num [anchorLowers36, integerBracket, bracketScale, resonanceQuartic_formula]
  · intro i
    fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem pressure_comparison_at_anchor49 (c : ℝ) (hc : resonanceQuartic c 49 = 0) :
    0 < comparisonRemainderEval c 49 ∧ 0 < pressureRatioDenominator c 49 := by
  have hcount := (resonancePolynomial_high_frequency_four_simple_roots 49 (by norm_num)).1
  refine anchoredComparison 49 anchorLowers49 (by decide) (by exact hcount) ?_ ?_ ?_ c hc
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [anchorLowers49] at *
  · intro i
    fin_cases i <;> norm_num [anchorLowers49, integerBracket, bracketScale, resonanceQuartic_formula]
  · intro i
    fin_cases i <;> decide +kernel

theorem pressure_comparison_at_anchors (c : ℝ) (x : ℤ)
    (hx : x = 9 ∨ x = 16 ∨ x = 25 ∨ x = 36 ∨ x = 49)
    (hc : resonanceQuartic c (x : ℝ) = 0) :
    0 < comparisonRemainderEval c (x : ℝ) ∧ 0 < pressureRatioDenominator c (x : ℝ) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pressure_comparison_at_anchor9 c hc
  · exact pressure_comparison_at_anchor16 c hc
  · exact pressure_comparison_at_anchor25 c hc
  · exact pressure_comparison_at_anchor36 c hc
  · exact pressure_comparison_at_anchor49 c hc

theorem pressureUnitSquaredCost_at_anchors_gt_level (c : ℝ) (x : ℤ)
    (hx : x = 9 ∨ x = 16 ∨ x = 25 ∨ x = 36 ∨ x = 49)
    (hc : resonanceQuartic c (x : ℝ) = 0) : 116^2 < pressureUnitSquaredCost c (x : ℝ) := by
  have ha := pressure_comparison_at_anchors c x hx hc
  have hscale : (0 : ℝ) < comparisonScale := by norm_num [comparisonScale]
  have h := mul_pos hscale ha.1
  rw [← comparison_remainder_matches_level] at h
  apply (lt_div_iff₀ ha.2).2
  linarith

end GarrenBoozer.Pressure
