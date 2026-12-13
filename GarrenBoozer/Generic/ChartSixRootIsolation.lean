import GarrenBoozer.Generic.CharacteristicZeroWitnesses

namespace GarrenBoozer.Generic

open Polynomial Set WitnessData

noncomputable section

private abbrev leading : ℝ := 359021672840742187500000000000000000000
private abbrev cubic : ℝ := 1487323036751873717899401855468750000000
private abbrev quadratic : ℝ := 2044307413998678502028769162776015625000
private abbrev linear : ℝ := 1590852283643371239293145970448388420000
private abbrev constant : ℝ := 1138670734909858243295432493626299191973

/-- The primitive elimination quartic for the six-dimensional witness. -/
def chartSixWitnessPolynomial : ℝ[X] :=
  C leading * X^4 + C cubic * X^3 + C quadratic * X^2 + C linear * X + C constant

theorem chartSixWitnessPolynomial_eval (x : ℝ) :
    chartSixWitnessPolynomial.eval x = Pressure.evalInt x chart6WitnessQuartic := by
  norm_num [chartSixWitnessPolynomial, chart6WitnessQuartic, Pressure.evalInt,
    Pressure.evalCoeffs, leading, cubic, quadratic, linear, constant]
  ring

private def tailLinear (a b : ℝ) : ℝ := cubic + leading * (a + b)

private def tailConstant (a b : ℝ) : ℝ :=
  quadratic + cubic * (a + b) + leading * (a^2 + a*b + b^2)

private def quadraticTail (a b : ℝ) : ℝ[X] :=
  C leading * X^2 + C (tailLinear a b) * X + C (tailConstant a b)

private theorem quadraticTail_pos {a b : ℝ}
    (ha : a ∈ Ioo (-138/67 : ℝ) (-35/17)) (hb : b ∈ Ioo (-73/41 : ℝ) (-89/50)) (x : ℝ) :
    0 < (quadraticTail a b).eval x := by
  have haBounds : -(207/100 : ℝ) < a ∧ a < -205/100 :=
    ⟨(by norm_num : -(207/100 : ℝ) < -138/67).trans ha.1,
      ha.2.trans (by norm_num)⟩
  have hbBounds : -(179/100 : ℝ) < b ∧ b < -177/100 :=
    ⟨(by norm_num : -(179/100 : ℝ) < -73/41).trans hb.1,
      hb.2.trans (by norm_num)⟩
  have ha' : 0 ≤ -a - 205/100 := by linarith [haBounds.2]
  have hb' : 0 ≤ -b - 177/100 := by linarith [hbBounds.2]
  have haa : (205/100 : ℝ)^2 ≤ a^2 := by
    nlinarith only [ha', mul_nonneg ha' (show 0 ≤ -a + 205/100 by linarith)]
  have hab : (205/100 : ℝ)*(177/100) ≤ a*b := by
    nlinarith only [ha', hb', mul_nonneg ha' hb']
  have hbb : (177/100 : ℝ)^2 ≤ b^2 := by
    nlinarith only [hb', mul_nonneg hb' (show 0 ≤ -b + 177/100 by linarith)]
  have hLinearLower : 0 ≤ tailLinear a b := by
    dsimp [tailLinear, cubic, leading]
    linarith only [haBounds.1, hbBounds.1]
  have hLinearUpper : tailLinear a b ≤ leading := by
    dsimp [tailLinear, cubic, leading]
    linarith only [haBounds.2, hbBounds.2]
  have hConstant : leading / 4 < tailConstant a b := by
    dsimp [tailConstant, quadratic, cubic, leading]
    nlinarith only [haBounds.1, hbBounds.1, haa, hab, hbb]
  have hLeading : 0 ≤ leading := by norm_num [leading]
  simp only [quadraticTail, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  by_cases hx : 0 ≤ x
  · nlinarith only [mul_nonneg hLeading (sq_nonneg x), mul_nonneg hLinearLower hx,
      hConstant, hLeading]
  · have hx' : 0 ≤ -x := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hLinearUpper) hx',
      mul_nonneg hLeading (sq_nonneg (x + 1/2)), hConstant]

/-- Removing two distinct roots leaves the quadratic given by the top coefficients. -/
private theorem chartSixWitnessPolynomial_factor {a b : ℝ} (hab : a ≠ b)
    (ha : chartSixWitnessPolynomial.eval a = 0) (hb : chartSixWitnessPolynomial.eval b = 0) :
    chartSixWitnessPolynomial = (X - C a) * (X - C b) * quadraticTail a b := by
  let u := linear + (a + b) * tailConstant a b - a * b * tailLinear a b
  let v := constant - a * b * tailConstant a b
  have expansion (x : ℝ) : chartSixWitnessPolynomial.eval x =
      (x - a) * (x - b) * (quadraticTail a b).eval x + u*x + v := by
    simp only [chartSixWitnessPolynomial, quadraticTail, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    dsimp [u, v, tailLinear, tailConstant]
    ring
  have hua : u*a + v = 0 := by simpa [ha] using (expansion a).symm
  have hub : u*b + v = 0 := by simpa [hb] using (expansion b).symm
  have huv : u * (a - b) = 0 := by linear_combination hua - hub
  have hu : u = 0 := (mul_eq_zero.mp huv).resolve_right (sub_ne_zero.mpr hab)
  have hv : v = 0 := by simpa [hu] using hua
  apply Polynomial.funext
  intro x
  rw [expansion x]
  simp [hu, hv]

/-- The six-dimensional witness quartic has one simple root in each of
the specified intervals and has no other real roots. -/
theorem chartSix_quartic_two_isolated_simple_roots :
    ∃ a ∈ Ioo (-138/67 : ℝ) (-35/17), ∃ b ∈ Ioo (-73/41 : ℝ) (-89/50),
      (∀ c : ℝ, Pressure.evalInt c chart6WitnessQuartic = 0 ↔ c = a ∨ c = b) ∧
      chartSixWitnessPolynomial.derivative.eval a ≠ 0 ∧ chartSixWitnessPolynomial.derivative.eval b ≠ 0 := by
  obtain ⟨⟨a, ha, ha₀, _⟩, ⟨b, hb, hb₀, _⟩⟩ := chart6_witnesses_in_manuscript_intervals
  have hab : a < b := ha.2.trans ((by norm_num : (-35/17 : ℝ) < -73/41).trans hb.1)
  rw [← chartSixWitnessPolynomial_eval] at ha₀ hb₀
  have hfactor := chartSixWitnessPolynomial_factor hab.ne ha₀ hb₀
  have hpos (c : ℝ) : 0 < (quadraticTail a b).eval c := quadraticTail_pos ha hb c
  refine ⟨a, ha, b, hb, ?_, ?_, ?_⟩
  · intro c
    rw [← chartSixWitnessPolynomial_eval, hfactor]
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, (hpos c).ne', or_false]
  · rw [hfactor]
    simpa only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_one, sub_self, one_mul,
      zero_mul, mul_zero, add_zero] using
      mul_ne_zero (sub_ne_zero.mpr hab.ne) (hpos a).ne'
  · rw [hfactor]
    simpa only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_one, sub_self, one_mul,
      zero_mul, mul_zero, add_zero, zero_add, mul_one] using
      mul_ne_zero (sub_ne_zero.mpr hab.ne') (hpos b).ne'

end

end GarrenBoozer.Generic
