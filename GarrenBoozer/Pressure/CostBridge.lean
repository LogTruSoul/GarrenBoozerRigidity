import GarrenBoozer.Pressure.ComparisonCertificate
import GarrenBoozer.Pressure.CostBridgeData

/-! Verify that the reduced pressure ratio is the determinant/dual-Gram ratio on `P=0`. -/

namespace GarrenBoozer.Pressure

open Coefficients ComparisonData CostBridgeData

private def powBiv (p : List (List ℤ)) : ℕ → List (List ℤ)
  | 0 => [[1]]
  | n+1 => mulBiv (powBiv p n) p

private theorem evalBiv_single [CommRing R] (c x : R) (a : ℤ) :
    evalBivariate c x [[a]] = a := by simp [evalBivariate, evalInt, evalCoeffs]

private theorem evalBiv_pow [CommRing R] (c x : R) (p : List (List ℤ)) (n : ℕ) :
    evalBivariate c x (powBiv p n) = evalBivariate c x p ^ n := by
  induction n with
  | zero => simp [powBiv, evalBiv_single]
  | succ n ih => rw [powBiv, evalBivariate_mul, ih, pow_succ]

private def numeratorDifference : List (List ℤ) :=
  subBiv
    (subBiv (mulBiv [[441^2]] ratioNumerator)
      (mulBiv (mulBiv [[ratioPolynomialScale * 4096^2]] (powBiv primitiveRemainder 2))
        (powBiv [[-1,1]] 4)))
    (mulBiv numeratorBridgeQuotient quartic)

set_option maxRecDepth 4096 in
private theorem numeratorDifference_zero :
    numeratorDifference.all (fun row => row.all (· == 0)) = true := by decide +kernel

theorem pressure_ratio_numerator_remainder_identity (c x : ℝ) (hp : resonanceQuartic c x = 0) :
    441^2 * pressureRatioNumerator c x =
      (ratioPolynomialScale : ℝ) * 4096^2 * (obstructionRemainder c x)^2 * (x-1)^4 := by
  have h := evalBivariate_zero c x numeratorDifference numeratorDifference_zero
  change evalBivariate c x quartic = 0 at hp
  rw [numeratorDifference, evalBivariate_sub, evalBivariate_sub, evalBivariate_mul,
    evalBivariate_mul, evalBivariate_mul, evalBivariate_mul, evalBiv_pow, evalBiv_pow,
    evalBiv_single, evalBiv_single, hp, mul_zero, sub_zero, sub_eq_zero] at h
  have hx : evalBivariate c x [[-1,1]] = x-1 := by
    simp [evalBivariate, evalInt, evalCoeffs, sub_eq_add_neg, add_comm]
  rw [hx] at h
  norm_num [pressureRatioNumerator, obstructionRemainder] at h ⊢
  exact h

private def clearedCofactorOne : List (List ℤ) :=
  subBiv (mulBiv (clearedEntry 0 2) (clearedEntry 1 0)) (mulBiv (clearedEntry 0 0) (clearedEntry 1 2))

private def clearedCofactorTwo : List (List ℤ) :=
  subBiv (mulBiv (clearedEntry 0 0) (clearedEntry 1 1)) (mulBiv (clearedEntry 0 1) (clearedEntry 1 0))

private def clearedDualGram : List (List ℤ) :=
  addBiv (addBiv (mulBiv [[1,-27,324]] (powBiv clearedCofactorOne 2))
    (mulBiv [[-2,54]] (mulBiv clearedCofactorOne clearedCofactorTwo)))
    (mulBiv [[1,9]] (powBiv clearedCofactorTwo 2))

private def scaledAxisNorm : List (List ℤ) :=
  addBiv (mulBiv [[0,1]] (powBiv [[258],[504]] 2)) (powBiv [[-158,-126],[-168]] 2)

private def denominatorClearScale : ℤ := 9*21^4*(columnScale 0 * columnScale 1)^2

private def denominatorBridgeDifference : List (List ℤ) :=
  subBiv
    (subBiv (mulBiv [[denominatorClearScale]] ratioDenominator)
      (mulBiv (mulBiv (mulBiv [[128*ratioPolynomialScale]] [[0,0,1]]) (powBiv scaledAxisNorm 2))
        clearedDualGram))
    (mulBiv denominatorBridgeQuotient quartic)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem denominatorBridgeDifference_zero :
    denominatorBridgeDifference.all (fun row => row.all (· == 0)) = true := by decide +kernel

def stagedAxisA [Field R] (c x : R) : R := -2 * (84*c + 63*x + 79) / 21

def stagedAxisB [Field R] (c : R) : R := 2 * (84*c + 43) / 7

def stagedDualGramForm [CommRing R] (x a b : R) : R :=
  (324*x^2-27*x+1)*a^2 + 2*(27*x-1)*a*b + (9*x+1)*b^2

def pressureStagedDual [Field R] (c x : R) : R :=
  let M := stagedDoubledColumns c x (pressureT c x)
  let E1 := pressureTDen c x * (M 0 2 * M 1 0 - M 0 0 * M 1 2)
  let E2 := pressureTDen c x * (M 0 0 * M 1 1 - M 0 1 * M 1 0)
  (128/9) * stagedDualGramForm x E1 E2

theorem pressure_double_determinant_on_resonance (c x : ℝ) (hx : 4 ≤ x)
    (hp : resonanceQuartic c x = 0) :
    (pressureTDen c x)^2 * detThree (stagedDoubledColumns c x (pressureT c x)) =
      (4096/441) * obstructionRemainder c x := by
  have hd : pressureTDen c x ≠ 0 := by rw [pressureTDen_formula]; nlinarith
  have hr := cleared_staged_determinant_remainder c x
  rw [hp, mul_zero, add_zero] at hr
  have he : detThree (fun i j => evalBivariate c x (clearedEntry i j)) =
      ((columnScale 0 : ℝ) * (columnScale 1 : ℝ) * (columnScale 2 : ℝ)) *
        (pressureTDen c x)^3 * detThree (stagedDoubledColumns c x (pressureT c x)) := by
    simp only [evalClearedEntry c x hd, detThree]
    ring
  have hs : (determinantScale : ℝ) =
      ((columnScale 0 : ℝ) * (columnScale 1 : ℝ) * (columnScale 2 : ℝ)) * (4096/441) := by
    norm_num [determinantScale, columnScale, columnScales]
  rw [he, hs] at hr
  have hc : ((columnScale 0 : ℝ) * (columnScale 1 : ℝ) * (columnScale 2 : ℝ)) ≠ 0 := by
    norm_num [columnScale, columnScales]
  apply mul_left_cancel₀ (mul_ne_zero hc hd)
  linear_combination hr

theorem pressure_ratio_denominator_dual_identity (c x : ℝ) (hx : 4 ≤ x)
    (hp : resonanceQuartic c x = 0) :
    pressureRatioDenominator c x = (ratioPolynomialScale : ℝ) * (pressureTDen c x)^2 * x^2 *
      (x*(stagedAxisB c)^2+(stagedAxisA c x)^2)^2 * pressureStagedDual c x := by
  have hd : pressureTDen c x ≠ 0 := by rw [pressureTDen_formula]; nlinarith
  have h := evalBivariate_zero c x denominatorBridgeDifference denominatorBridgeDifference_zero
  change evalBivariate c x quartic = 0 at hp
  simp only [denominatorBridgeDifference, evalBivariate_sub, evalBivariate_mul, evalBiv_pow,
    evalBiv_single, hp, mul_zero, sub_zero, sub_eq_zero] at h
  have hx2 : evalBivariate c x [[0,0,1]] = x^2 := by simp [evalBivariate, evalInt, evalCoeffs, pow_two]
  have ha : evalBivariate c x scaledAxisNorm = 21^2 * (x*(stagedAxisB c)^2+(stagedAxisA c x)^2) := by
    rw [scaledAxisNorm, evalBivariate_add, evalBivariate_mul, evalBiv_pow, evalBiv_pow]
    simp [evalBivariate, evalInt, evalCoeffs, stagedAxisA, stagedAxisB]
    ring
  let M := stagedDoubledColumns c x (pressureT c x)
  let E1 := pressureTDen c x * (M 0 2 * M 1 0 - M 0 0 * M 1 2)
  let E2 := pressureTDen c x * (M 0 0 * M 1 1 - M 0 1 * M 1 0)
  let s := (columnScale 0 : ℝ) * (columnScale 1 : ℝ) * pressureTDen c x
  have hE1 : evalBivariate c x clearedCofactorOne = s*E1 := by
    simp only [clearedCofactorOne, evalBivariate_sub, evalBivariate_mul, evalClearedEntry c x hd, s, E1, M]
    ring
  have hE2 : evalBivariate c x clearedCofactorTwo = s*E2 := by
    simp only [clearedCofactorTwo, evalBivariate_sub, evalBivariate_mul, evalClearedEntry c x hd, s, E2, M]
    ring
  have hG : evalBivariate c x clearedDualGram = s^2 * stagedDualGramForm x E1 E2 := by
    rw [clearedDualGram, evalBivariate_add, evalBivariate_add, evalBivariate_mul, evalBivariate_mul,
      evalBivariate_mul, evalBivariate_mul, evalBiv_pow, evalBiv_pow, hE1, hE2]
    simp [evalBivariate, evalInt, evalCoeffs, stagedDualGramForm]
    ring
  rw [hx2, ha, hG] at h
  have hscale : (denominatorClearScale : ℝ) ≠ 0 := by
    norm_num [denominatorClearScale, columnScale, columnScales]
  apply mul_left_cancel₀ hscale
  change (denominatorClearScale : ℝ) * pressureRatioDenominator c x =
    (denominatorClearScale : ℝ) * ((ratioPolynomialScale : ℝ) * (pressureTDen c x)^2 * x^2 *
      (x*(stagedAxisB c)^2+(stagedAxisA c x)^2)^2 * ((128/9)*stagedDualGramForm x E1 E2))
  simp only [pressureRatioDenominator, denominatorClearScale, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, s] at h ⊢
  linear_combination h

theorem pressure_unit_squared_cost_from_staged_determinant (c x : ℝ) (hx : 4 ≤ x)
    (hp : resonanceQuartic c x = 0) :
    let Dbar := (pressureTDen c x)^2 * detThree (stagedDoubledColumns c x (pressureT c x))
    pressureUnitSquaredCost c x = Dbar^2 * (x-1)^4 /
      ((pressureTDen c x)^2 * x^2 * (x*(stagedAxisB c)^2+(stagedAxisA c x)^2)^2 * pressureStagedDual c x) := by
  intro Dbar
  have hn := pressure_ratio_numerator_remainder_identity c x hp
  have hD : Dbar = (4096/441)*obstructionRemainder c x := pressure_double_determinant_on_resonance c x hx hp
  have hnum : pressureRatioNumerator c x = (ratioPolynomialScale : ℝ) * (Dbar^2 * (x-1)^4) := by
    rw [hD]
    linear_combination hn / 441^2
  have hden := pressure_ratio_denominator_dual_identity c x hx hp
  have hs : (ratioPolynomialScale : ℝ) ≠ 0 := by norm_num [ratioPolynomialScale]
  unfold pressureUnitSquaredCost
  rw [hnum, hden]
  simp only [mul_assoc, mul_div_mul_left _ _ hs]

end GarrenBoozer.Pressure
