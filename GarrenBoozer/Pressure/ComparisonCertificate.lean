import GarrenBoozer.Pressure.ObstructionCertificate
import GarrenBoozer.Pressure.ComparisonData
import Mathlib.Tactic.Positivity

/-! The exact degree-102 certificate excluding the level `C_unit = 116` at resonances. -/

namespace GarrenBoozer.Pressure

open ComparisonData

def composeIntCoeffs (q : List ℤ) : List ℤ → List ℤ
  | [] => []
  | p :: ps => addCoeffs (· + ·) [p] (mulCoeffs 0 (· + ·) (· * ·) q (composeIntCoeffs q ps))

theorem evalInt_composeIntCoeffs [CommRing R] (x : R) (p q : List ℤ) :
    evalInt x (composeIntCoeffs q p) = evalInt (evalInt x q) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [composeIntCoeffs, evalInt_add, evalInt_mul, ih]
    simp [evalInt, evalCoeffs]

private def rhs102 : List ℤ :=
  mulCoeffs 0 (· + ·) (· * ·)
    (mulCoeffs 0 (· + ·) (· * ·)
      (powCoeffs (composeIntCoeffs [-9,1] comparisonFactor24) 24)
      (powCoeffs (composeIntCoeffs [-9,1] comparisonFactor16) 16))
    (composeIntCoeffs [-9,1] comparisonFactor62)

private def comparisonDifference : List (List ℤ) :=
  addBiv (addBiv (mulBiv comparisonBezoutA Coefficients.quartic)
      (mulBiv comparisonBezoutB comparisonRemainder))
    [(rhs102.map fun a => -comparisonResultantFactor * a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem comparisonDifference_zero :
    comparisonDifference.all (fun row => row.all (· == 0)) = true := by decide +kernel

def comparisonRemainderEval [CommRing R] (c x : R) : R :=
  evalBivariate c x comparisonRemainder

theorem comparison_bezout [CommRing R] (c x : R) :
    evalBivariate c x comparisonBezoutA * resonanceQuartic c x +
      evalBivariate c x comparisonBezoutB * comparisonRemainderEval c x =
      (comparisonResultantFactor : R) *
        (evalInt (x-9) comparisonFactor24)^24 * (evalInt (x-9) comparisonFactor16)^16 *
        evalInt (x-9) comparisonFactor62 := by
  have h := evalBivariate_zero c x comparisonDifference comparisonDifference_zero
  rw [comparisonDifference, evalBivariate_add, evalBivariate_add, evalBivariate_mul,
    evalBivariate_mul] at h
  have hr : evalBivariate c x [rhs102.map (fun a => -comparisonResultantFactor * a)] =
      -(comparisonResultantFactor : R) *
        ((evalInt (x-9) comparisonFactor24)^24 * (evalInt (x-9) comparisonFactor16)^16 *
          evalInt (x-9) comparisonFactor62) := by
    unfold evalBivariate
    simp only [evalCoeffs, mul_zero, add_zero]
    unfold evalInt
    rw [evalCoeffs_map_mul _ _ (· * ·) (map_mul _) (-comparisonResultantFactor)]
    change ((-comparisonResultantFactor : ℤ) : R) * evalInt x rhs102 = _
    rw [Int.cast_neg, rhs102, evalInt_mul, evalInt_mul, evalInt_pow, evalInt_pow]
    simp only [evalInt_composeIntCoeffs]
    have he : evalInt x [-9, 1] = x-9 := by simp [evalInt, evalCoeffs, sub_eq_add_neg, add_comm]
    rw [he]
    rfl
  rw [hr] at h
  unfold resonanceQuartic comparisonRemainderEval
  linear_combination h

private theorem nonnegative_int_coeff_eval (x : ℝ) (hx : 0 ≤ x) (p : List ℤ)
    (h : ∀ a ∈ p, 0 ≤ a) : 0 ≤ evalInt x p := by
  induction p with
  | nil => simp [evalInt, evalCoeffs]
  | cons a as ih =>
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast h a (List.mem_cons_self ..)
    have ht : 0 ≤ evalInt x as := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact add_nonneg ha (mul_nonneg hx ht)

theorem positive_int_coeff_eval (x : ℝ) (hx : 0 ≤ x) (p : List ℤ) (hn : p ≠ [])
    (h : p.all (fun a => decide (0 < a)) = true) : 0 < evalInt x p := by
  cases p with
  | nil => exact (hn rfl).elim
  | cons a p =>
    have ha : (0 : ℝ) < a := by
      exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h a (List.mem_cons_self ..))
    have hp : 0 ≤ evalInt x p := nonnegative_int_coeff_eval x hx p fun b hb =>
      (of_decide_eq_true (List.all_eq_true.mp h b (List.mem_cons_of_mem _ hb)) : 0 < b).le
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg hx hp)

set_option maxRecDepth 4096 in
theorem pressure_comparison_remainder_nonzero (c x : ℝ) (hx : 9 ≤ x)
    (hp : resonanceQuartic c x = 0) : comparisonRemainderEval c x ≠ 0 := by
  intro hu
  have h := comparison_bezout c x
  rw [hp, hu, mul_zero, mul_zero, add_zero] at h
  have hx0 : 0 ≤ x-9 := sub_nonneg.mpr hx
  have h24 : 0 < evalInt (x-9) comparisonFactor24 :=
    positive_int_coeff_eval _ hx0 _ (by decide) (by decide)
  have h16 : 0 < evalInt (x-9) comparisonFactor16 :=
    positive_int_coeff_eval _ hx0 _ (by decide) (by decide)
  have h62 : 0 < evalInt (x-9) comparisonFactor62 :=
    positive_int_coeff_eval _ hx0 _ (by decide +kernel) (by decide +kernel)
  have hcf : (comparisonResultantFactor : ℝ) ≠ 0 := by norm_num [comparisonResultantFactor]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hcf (pow_ne_zero _ h24.ne'))
    (pow_ne_zero _ h16.ne')) h62.ne') h.symm

def pressureRatioNumerator [CommRing R] (c x : R) : R := evalBivariate c x ratioNumerator

def pressureRatioDenominator [CommRing R] (c x : R) : R := evalBivariate c x ratioDenominator

def pressureUnitSquaredCost [Field R] (c x : R) : R :=
  pressureRatioNumerator c x / pressureRatioDenominator c x

/-- Squared displacement norm for a unit radial Fourier coefficient. -/
def pressurePolarizationSize [Field R] (c x : R) : R :=
  let A := -2 * (84*c + 63*x + 79) / 21
  let B := 2 * (84*c + 43) / 7
  (x*B^2 + A^2)/(x*B^2)

def pressureRadialSquaredCost [Field R] (c x : R) : R :=
  pressureUnitSquaredCost c x * (pressurePolarizationSize c x)^2

theorem pressurePolarizationSize_ge_one (c x : ℝ) (hx : 4 ≤ x)
    (hp : resonanceQuartic c x = 0) : 1 ≤ pressurePolarizationSize c x := by
  have hxpos : 0 < x := by linarith
  have hb0 := pressure_torsion_coefficient_ne_zero c x hx hp
  unfold pressurePolarizationSize
  dsimp only
  apply (le_div_iff₀ (mul_pos hxpos (sq_pos_of_ne_zero hb0))).2
  simp [sq_nonneg]

private def levelDifference : List (List ℤ) :=
  subBiv (subBiv ratioNumerator (mulBiv [[116^2]] ratioDenominator))
    (mulBiv [[comparisonScale]] comparisonRemainder)

private theorem levelDifference_zero :
    levelDifference.all (fun row => row.all (· == 0)) = true := by decide +kernel

theorem comparison_remainder_matches_level [CommRing R] (c x : R) :
    pressureRatioNumerator c x - 116^2 * pressureRatioDenominator c x =
      (comparisonScale : R) * comparisonRemainderEval c x := by
  have h := evalBivariate_zero c x levelDifference levelDifference_zero
  rw [levelDifference, evalBivariate_sub, evalBivariate_sub, evalBivariate_mul,
    evalBivariate_mul, sub_eq_zero] at h
  norm_num [pressureRatioNumerator, pressureRatioDenominator, comparisonRemainderEval, evalBivariate,
    evalInt, evalCoeffs] at h ⊢
  exact h

theorem pressureUnitSquaredCost_ne_level (c x : ℝ) (hx : 9 ≤ x)
    (hp : resonanceQuartic c x = 0) (hden : pressureRatioDenominator c x ≠ 0) :
    pressureUnitSquaredCost c x ≠ 116^2 := by
  intro h
  have h' := (div_eq_iff hden).mp h
  have h0 := comparison_remainder_matches_level c x
  rw [h', sub_self] at h0
  have hscale : (comparisonScale : ℝ) ≠ 0 := by norm_num [comparisonScale]
  exact (mul_ne_zero hscale (pressure_comparison_remainder_nonzero c x hx hp)) h0.symm

end GarrenBoozer.Pressure
