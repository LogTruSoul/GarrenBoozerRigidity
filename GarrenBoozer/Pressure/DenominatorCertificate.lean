import GarrenBoozer.Pressure.ComparisonCertificate
import GarrenBoozer.Pressure.DenominatorData

/-! The high-frequency denominator cannot cross zero at a real pressure resonance. -/

namespace GarrenBoozer.Pressure

open DenominatorData ComparisonData

private def shiftedFactor (p : List ℤ) : List ℤ := composeIntCoeffs [-49,1] p

private def rhs72 : List ℤ :=
  mulCoeffs 0 (· + ·) (· * ·)
    (mulCoeffs 0 (· + ·) (· * ·)
      (mulCoeffs 0 (· + ·) (· * ·)
        (powCoeffs (shiftedFactor denFactor24) 24)
        (powCoeffs (shiftedFactor denFactor16) 16))
      (powCoeffs (shiftedFactor denFactor2) 2))
    (shiftedFactor denFactor1)

private def denominatorDifference : List (List ℤ) :=
  addBiv (addBiv (mulBiv denBezoutA Coefficients.quartic) (mulBiv denBezoutB ratioDenominator))
    [(rhs72.map fun a => -denResultantScale * a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem denominatorDifference_zero :
    denominatorDifference.all (fun row => row.all (· == 0)) = true := by decide +kernel

theorem pressure_denominator_bezout [CommRing R] (c x : R) :
    evalBivariate c x denBezoutA * resonanceQuartic c x +
      evalBivariate c x denBezoutB * pressureRatioDenominator c x =
      (denResultantScale : R) *
        (evalInt (x-49) denFactor24)^24 * (evalInt (x-49) denFactor16)^16 *
        (evalInt (x-49) denFactor2)^2 * evalInt (x-49) denFactor1 := by
  have h := evalBivariate_zero c x denominatorDifference denominatorDifference_zero
  rw [denominatorDifference, evalBivariate_add, evalBivariate_add, evalBivariate_mul,
    evalBivariate_mul] at h
  have hr : evalBivariate c x [rhs72.map (fun a => -denResultantScale * a)] =
      -(denResultantScale : R) *
        ((evalInt (x-49) denFactor24)^24 * (evalInt (x-49) denFactor16)^16 *
          (evalInt (x-49) denFactor2)^2 * evalInt (x-49) denFactor1) := by
    unfold evalBivariate
    simp only [evalCoeffs, mul_zero, add_zero]
    unfold evalInt
    rw [evalCoeffs_map_mul _ _ (· * ·) (map_mul _) (-denResultantScale)]
    change ((-denResultantScale : ℤ) : R) * evalInt x rhs72 = _
    rw [Int.cast_neg, rhs72, evalInt_mul, evalInt_mul, evalInt_mul, evalInt_pow, evalInt_pow,
      evalInt_pow]
    simp only [shiftedFactor, evalInt_composeIntCoeffs]
    have he : evalInt x [-49, 1] = x-49 := by simp [evalInt, evalCoeffs, sub_eq_add_neg, add_comm]
    rw [he]
    rfl
  rw [hr] at h
  unfold resonanceQuartic pressureRatioDenominator
  linear_combination h

set_option maxRecDepth 4096 in
theorem pressure_denominator_ne_zero_at_high_frequencies (c x : ℝ) (hx : 49 ≤ x)
    (hp : resonanceQuartic c x = 0) : pressureRatioDenominator c x ≠ 0 := by
  intro hd
  have h := pressure_denominator_bezout c x
  rw [hp, hd, mul_zero, mul_zero, add_zero] at h
  have hx0 : 0 ≤ x-49 := sub_nonneg.mpr hx
  have h24 := positive_int_coeff_eval _ hx0 denFactor24 (by decide) (by decide)
  have h16 := positive_int_coeff_eval _ hx0 denFactor16 (by decide) (by decide)
  have h2 := positive_int_coeff_eval _ hx0 denFactor2 (by decide) (by decide)
  have h1 := positive_int_coeff_eval _ hx0 denFactor1 (by decide) (by decide)
  have hs : (denResultantScale : ℝ) ≠ 0 := by norm_num [denResultantScale]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ h24.ne'))
    (pow_ne_zero _ h16.ne')) (pow_ne_zero _ h2.ne')) h1.ne') h.symm

end GarrenBoozer.Pressure
