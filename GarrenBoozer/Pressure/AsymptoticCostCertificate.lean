import GarrenBoozer.Pressure.AsymptoticPolynomials
import GarrenBoozer.Pressure.ComparisonCertificate
import GarrenBoozer.Pressure.AsymptoticCostData

/-! Weighted polynomial cancellation certifies the pressure cost asymptotics. -/

namespace GarrenBoozer.Pressure

open AsymptoticCostData ComparisonData

private def shiftSingle (a : ℤ) (n : ℕ) : List ℤ := List.replicate n 0 ++ [a]

private def weightRow (n : ℕ) : List ℤ → List ℤ
  | [] => []
  | a::as => addCoeffs (· + ·) (shiftSingle a n) (weightRow (n-2) as)

private def weightBiv (k n : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | a::as => weightRow n a :: weightBiv k (n-k) as

private def rowFits (n : ℕ) : List ℤ → Bool
  | [] => true
  | _::as => as.isEmpty || (decide (2 ≤ n) && rowFits (n-2) as)

private def bivFits (k n : ℕ) : List (List ℤ) → Bool
  | [] => true
  | a::as => rowFits n a && (as.isEmpty || (decide (k ≤ n) && bivFits k (n-k) as))

private theorem eval_shiftSingle (a : ℤ) (ε : ℝ) (n : ℕ) : evalInt ε (shiftSingle a n) = (a : ℝ)*ε^n := by
  induction n with
  | zero => simp [shiftSingle, evalInt, evalCoeffs]
  | succ n ih =>
    rw [shiftSingle, List.replicate_succ, List.cons_append]
    change (0:ℝ) + ε * evalInt ε (shiftSingle a n) = _
    rw [ih, pow_succ]
    ring

private theorem eval_weightRow (ε : ℝ) (he : ε ≠ 0) (p : List ℤ) (n : ℕ) (hfit : rowFits n p = true) :
    evalInt ε (weightRow n p) = ε^n*evalInt (1/ε^2) p := by
  induction p generalizing n with
  | nil => simp [weightRow, evalInt, evalCoeffs]
  | cons a p ih =>
    rw [weightRow, evalInt_add, eval_shiftSingle]
    cases p with
    | nil => simp [weightRow, evalInt, evalCoeffs, mul_comm]
    | cons b p =>
      have hh : 2 ≤ n ∧ rowFits (n-2) (b::p) = true := by
        rw [rowFits] at hfit
        simpa [Bool.and_eq_true_iff] using hfit
      rw [ih _ hh.2]
      have hpow : ε^n = ε^(n-2)*ε^2 := by rw [← pow_add, Nat.sub_add_cancel hh.1]
      change (a : ℝ)*ε^n + ε^(n-2)*evalInt (1/ε^2) (b::p) =
        ε^n*((a : ℝ)+(1/ε^2)*evalInt (1/ε^2) (b::p))
      rw [hpow]
      field_simp

private theorem eval_weightBiv (y ε : ℝ) (he : ε ≠ 0) (p : List (List ℤ)) (k n : ℕ)
    (hfit : bivFits k n p = true) :
    evalBivariate y ε (weightBiv k n p) = ε^n*evalBivariate (y/ε^k) (1/ε^2) p := by
  induction p generalizing n with
  | nil => simp [weightBiv, evalBivariate, evalCoeffs]
  | cons a p ih =>
    rw [bivFits] at hfit
    obtain ⟨ha, hrest⟩ := Bool.and_eq_true_iff.mp hfit
    change evalInt ε (weightRow n a) + y*evalBivariate y ε (weightBiv k (n-k) p) =
      ε^n*(evalInt (1/ε^2) a + (y/ε^k)*evalBivariate (y/ε^k) (1/ε^2) p)
    rw [eval_weightRow ε he a n ha]
    cases p with
    | nil => simp [weightBiv, evalBivariate, evalCoeffs]
    | cons b p =>
      have hh : k ≤ n ∧ bivFits k (n-k) (b::p) = true := by
        simpa [Bool.and_eq_true_iff] using hrest
      rw [ih _ hh.2]
      have hpow : ε^n = ε^(n-k)*ε^k := by rw [← pow_add, Nat.sub_add_cancel hh.1]
      rw [hpow]
      field_simp

private theorem evalBiv_single (y ε : ℝ) (a : ℤ) : evalBivariate y ε [[a]] = a := by
  simp [evalBivariate, evalInt, evalCoeffs]

private def smallScaledQuartic := weightBiv 1 6 Coefficients.quartic

private theorem smallScaledQuartic_eq (y ε : ℝ) (he : ε ≠ 0) :
    evalBivariate y ε smallScaledQuartic = smallScale y ε := by
  rw [smallScaledQuartic, eval_weightBiv y ε he _ _ _ (by decide), smallScale_eq y ε he, pow_one]
  rfl

private def smallNumeratorDifference : List (List ℤ) :=
  subBiv (mulBiv [[smallNumScale]] (weightBiv 1 54 ratioNumerator))
    (addBiv (mulBiv smallNumQuotient smallScaledQuartic)
      (mulBiv [shiftSingle 1 8] smallNumResidual))

private def smallDenominatorDifference : List (List ℤ) :=
  subBiv (mulBiv [[smallDenScale]] (weightBiv 1 38 ratioDenominator))
    (addBiv (mulBiv smallDenQuotient smallScaledQuartic)
      (mulBiv [shiftSingle 1 6] smallDenResidual))

set_option maxRecDepth 8192 in
private theorem smallNumeratorDifference_zero :
    smallNumeratorDifference.all (fun p => p.all (· == 0)) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem smallDenominatorDifference_zero :
    smallDenominatorDifference.all (fun p => p.all (· == 0)) = true := by decide +kernel

noncomputable def smallAsymptoticNumerator (y ε : ℝ) : ℝ :=
  evalBivariate y ε smallNumResidual / (ratioPolynomialScale : ℝ)

noncomputable def smallAsymptoticDenominator (y ε : ℝ) : ℝ :=
  evalBivariate y ε smallDenResidual / (ratioPolynomialScale : ℝ)

private theorem evalBiv_shiftedOne (y ε : ℝ) (n : ℕ) : evalBivariate y ε [shiftSingle 1 n] = ε^n := by
  change evalInt ε (shiftSingle 1 n) + y*0 = _
  rw [eval_shiftSingle]
  simp

set_option maxRecDepth 4096 in
theorem small_pressure_numerator_identity (y ε : ℝ) (he : ε ≠ 0) (hp : smallScale y ε = 0) :
    ε^46*pressureRatioNumerator (y/ε) (1/ε^2) = (ratioPolynomialScale : ℝ)*smallAsymptoticNumerator y ε := by
  have h := evalBivariate_zero y ε smallNumeratorDifference smallNumeratorDifference_zero
  rw [smallNumeratorDifference, evalBivariate_sub, evalBivariate_mul, evalBivariate_add, evalBivariate_mul,
    evalBivariate_mul, evalBiv_single, evalBiv_shiftedOne, smallScaledQuartic_eq y ε he, hp,
    mul_zero, zero_add, sub_eq_zero, eval_weightBiv y ε he _ _ _ (by decide +kernel), pow_one] at h
  norm_num [smallNumScale] at h
  have hratio : (ratioPolynomialScale : ℝ) ≠ 0 := by norm_num [ratioPolynomialScale]
  have hs : ε^46*pressureRatioNumerator (y/ε) (1/ε^2) = evalBivariate y ε smallNumResidual := by
    apply mul_left_cancel₀ (pow_ne_zero 8 he)
    unfold pressureRatioNumerator
    simp only [one_div]
    linear_combination h
  rw [hs, smallAsymptoticNumerator]
  field_simp

set_option maxRecDepth 4096 in
theorem small_pressure_denominator_identity (y ε : ℝ) (he : ε ≠ 0) (hp : smallScale y ε = 0) :
    ε^32*pressureRatioDenominator (y/ε) (1/ε^2) = (ratioPolynomialScale : ℝ)*smallAsymptoticDenominator y ε := by
  have h := evalBivariate_zero y ε smallDenominatorDifference smallDenominatorDifference_zero
  rw [smallDenominatorDifference, evalBivariate_sub, evalBivariate_mul, evalBivariate_add, evalBivariate_mul,
    evalBivariate_mul, evalBiv_single, evalBiv_shiftedOne, smallScaledQuartic_eq y ε he, hp,
    mul_zero, zero_add, sub_eq_zero, eval_weightBiv y ε he _ _ _ (by decide +kernel), pow_one] at h
  norm_num [smallDenScale] at h
  have hratio : (ratioPolynomialScale : ℝ) ≠ 0 := by norm_num [ratioPolynomialScale]
  have hs : ε^32*pressureRatioDenominator (y/ε) (1/ε^2) = evalBivariate y ε smallDenResidual := by
    apply mul_left_cancel₀ (pow_ne_zero 6 he)
    unfold pressureRatioDenominator
    simp only [one_div]
    linear_combination h
  rw [hs, smallAsymptoticDenominator]
  field_simp

private def leadingCoeffInE (p : List (List ℤ)) : List ℤ := p.map fun row => row.headD 0

private theorem evalBivariate_at_e_zero (y : ℝ) (p : List (List ℤ)) :
    evalBivariate y 0 p = evalInt y (leadingCoeffInE p) := by
  unfold evalBivariate evalInt leadingCoeffInE
  rw [evalCoeffs_map_input]
  congr 1
  funext row
  cases row <;> simp [evalCoeffs]

private theorem eval_zeroPadding (y : ℝ) (a : ℤ) (n : ℕ) :
    evalInt y (a :: List.replicate n 0) = (a : ℝ) := by
  have h : evalInt y (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change (0:ℝ) + y * evalInt y (List.replicate n 0) = 0
      rw [ih, mul_zero, zero_add]
  change (a:ℝ) + y*evalInt y (List.replicate n 0) = _
  rw [h, mul_zero, add_zero]

private def s1 : ℤ := 2^39*3^22*5*7^10

noncomputable def asymptoticScaleOne : ℝ := (s1 : ℝ)

theorem asymptoticScaleOne_pos : 0 < asymptoticScaleOne := by norm_num [asymptoticScaleOne, s1]

private def s2Base : ℤ := 2^36*3^16*7^12

noncomputable def asymptoticScaleTwo (y : ℝ) : ℝ := (s2Base : ℝ)*(15-96*y)^2

theorem asymptoticScaleTwo_pos (y : ℝ) (hy : 24*y^2+4*y-1 = 0) : 0 < asymptoticScaleTwo y := by
  have h : 15-96*y ≠ 0 := by
    intro h
    have hr : y = 15/96 := by linarith
    norm_num [hr] at hy
  exact mul_pos (by norm_num [s2Base]) (sq_pos_of_ne_zero h)

set_option maxRecDepth 4096 in
private theorem smallNumeratorLeading : leadingCoeffInE smallNumResidual =
    (ratioPolynomialScale*1000*s1) :: List.replicate (smallNumResidual.length-1) 0 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallDenominatorLeading : leadingCoeffInE smallDenResidual =
    (ratioPolynomialScale*49*s1) :: List.replicate (smallDenResidual.length-1) 0 := by decide +kernel

theorem smallAsymptoticNumerator_zero (y : ℝ) : smallAsymptoticNumerator y 0 = 1000*asymptoticScaleOne := by
  rw [smallAsymptoticNumerator, evalBivariate_at_e_zero, smallNumeratorLeading, eval_zeroPadding,
    asymptoticScaleOne]
  have hratio : (ratioPolynomialScale : ℝ) ≠ 0 := by norm_num [ratioPolynomialScale]
  push_cast
  field_simp

theorem smallAsymptoticDenominator_zero (y : ℝ) : smallAsymptoticDenominator y 0 = 49*asymptoticScaleOne := by
  rw [smallAsymptoticDenominator, evalBivariate_at_e_zero, smallDenominatorLeading, eval_zeroPadding,
    asymptoticScaleOne]
  have hratio : (ratioPolynomialScale : ℝ) ≠ 0 := by norm_num [ratioPolynomialScale]
  push_cast
  field_simp

noncomputable def largeAsymptoticNumerator (y ε : ℝ) : ℝ :=
  evalBivariate y ε (weightBiv 2 56 ratioNumerator) / (ratioPolynomialScale : ℝ)

noncomputable def largeAsymptoticDenominator (y ε : ℝ) : ℝ :=
  evalBivariate y ε (weightBiv 2 40 ratioDenominator) / (ratioPolynomialScale : ℝ)

set_option maxRecDepth 4096 in
theorem large_pressure_numerator_identity (y ε : ℝ) (he : ε ≠ 0) :
    ε^56*pressureRatioNumerator (y/ε^2) (1/ε^2) = (ratioPolynomialScale : ℝ)*largeAsymptoticNumerator y ε := by
  rw [largeAsymptoticNumerator, eval_weightBiv y ε he _ _ _ (by decide +kernel)]
  have hratio : (ratioPolynomialScale : ℝ) ≠ 0 := by norm_num [ratioPolynomialScale]
  unfold pressureRatioNumerator
  field_simp

set_option maxRecDepth 4096 in
theorem large_pressure_denominator_identity (y ε : ℝ) (he : ε ≠ 0) :
    ε^40*pressureRatioDenominator (y/ε^2) (1/ε^2) = (ratioPolynomialScale : ℝ)*largeAsymptoticDenominator y ε := by
  rw [largeAsymptoticDenominator, eval_weightBiv y ε he _ _ _ (by decide +kernel)]
  have hratio : (ratioPolynomialScale : ℝ) ≠ 0 := by norm_num [ratioPolynomialScale]
  unfold pressureRatioDenominator
  field_simp

private def largeLeadDifference (p : List (List ℤ)) (k : ℤ) (q : List ℤ) : List ℤ :=
  addCoeffs (· + ·) (leadingCoeffInE p) <|
    (addCoeffs (· + ·)
      (mulCoeffs 0 (· + ·) (· * ·) [ratioPolynomialScale*k*s2Base] (powCoeffs [15,-96] 2))
      (mulCoeffs 0 (· + ·) (· * ·) q [-1,4,24])).map (- ·)

set_option maxRecDepth 4096 in
private theorem largeNumLead_zero :
    (largeLeadDifference (weightBiv 2 56 ratioNumerator) 9 largeNumQuotient).all (· == 0) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem largeDenLead_zero :
    (largeLeadDifference (weightBiv 2 40 ratioDenominator) 8 largeDenQuotient).all (· == 0) = true := by
  decide +kernel

private theorem largeLeadingAtRoot (y : ℝ) (p : List (List ℤ)) (k : ℤ) (q : List ℤ)
    (hcheck : (largeLeadDifference p k q).all (· == 0) = true)
    (hy : 24*y^2+4*y-1 = 0) :
    evalBivariate y 0 p = (ratioPolynomialScale : ℝ)*(k : ℝ)*asymptoticScaleTwo y := by
  have h := evalBivariate_zero 0 y [largeLeadDifference p k q] (by simpa using hcheck)
  change evalInt y (largeLeadDifference p k q) + 0*0 = 0 at h
  rw [mul_zero, add_zero, largeLeadDifference, evalInt_add, evalInt_neg, evalInt_add, evalInt_mul,
    evalInt_mul, evalInt_pow] at h
  have hq : evalInt y [-1,4,24] = 0 := by
    simp [evalInt, evalCoeffs]
    linear_combination hy
  rw [hq, mul_zero, add_zero] at h
  unfold asymptoticScaleTwo
  rw [evalBivariate_at_e_zero]
  simp [evalInt, evalCoeffs] at h ⊢
  linear_combination h

theorem largeAsymptoticNumerator_zero (y : ℝ) (hy : 24*y^2+4*y-1 = 0) :
    largeAsymptoticNumerator y 0 = 9*asymptoticScaleTwo y := by
  rw [largeAsymptoticNumerator, largeLeadingAtRoot y _ 9 _ largeNumLead_zero hy]
  have hratio : (ratioPolynomialScale : ℝ) ≠ 0 := by norm_num [ratioPolynomialScale]
  push_cast
  field_simp

theorem largeAsymptoticDenominator_zero (y : ℝ) (hy : 24*y^2+4*y-1 = 0) :
    largeAsymptoticDenominator y 0 = 8*asymptoticScaleTwo y := by
  rw [largeAsymptoticDenominator, largeLeadingAtRoot y _ 8 _ largeDenLead_zero hy]
  have hratio : (ratioPolynomialScale : ℝ) ≠ 0 := by norm_num [ratioPolynomialScale]
  push_cast
  field_simp

private theorem continuous_evalInt {D : Type*} [TopologicalSpace D] (f : D → ℝ)
    (hf : Continuous f) (p : List ℤ) : Continuous (fun a => evalInt (f a) p) := by
  induction p with
  | nil => exact continuous_const
  | cons b bs ih => exact continuous_const.add (hf.mul ih)

private theorem continuous_evalBivariate {D : Type*} [TopologicalSpace D] (f g : D → ℝ)
    (hf : Continuous f) (hg : Continuous g) (p : List (List ℤ)) :
    Continuous (fun a => evalBivariate (f a) (g a) p) := by
  induction p with
  | nil => exact continuous_const
  | cons b bs ih => exact (continuous_evalInt g hg b).add (hf.mul ih)

theorem smallAsymptoticNumerator_continuous : Continuous (fun p : ℝ×ℝ => smallAsymptoticNumerator p.1 p.2) :=
  (continuous_evalBivariate _ _ continuous_fst continuous_snd _).div_const _

theorem smallAsymptoticDenominator_continuous : Continuous (fun p : ℝ×ℝ => smallAsymptoticDenominator p.1 p.2) :=
  (continuous_evalBivariate _ _ continuous_fst continuous_snd _).div_const _

theorem largeAsymptoticNumerator_continuous : Continuous (fun p : ℝ×ℝ => largeAsymptoticNumerator p.1 p.2) :=
  (continuous_evalBivariate _ _ continuous_fst continuous_snd _).div_const _

theorem largeAsymptoticDenominator_continuous : Continuous (fun p : ℝ×ℝ => largeAsymptoticDenominator p.1 p.2) :=
  (continuous_evalBivariate _ _ continuous_fst continuous_snd _).div_const _

private theorem scaled_cost_ratio (u v a b scale ε : ℝ) (n k : ℕ)
    (hε : ε ≠ 0) (hs : scale ≠ 0) (hu : ε^(n+k)*u = scale*a) (hv : ε^n*v = scale*b) :
    ε^k*(u/v) = a/b := by
  calc
    _ = (ε^k*u)/v := (mul_div_assoc _ _ _).symm
    _ = (ε^n*(ε^k*u))/(ε^n*v) := (mul_div_mul_left _ _ (pow_ne_zero n hε)).symm
    _ = (ε^(n+k)*u)/(ε^n*v) := by rw [pow_add, mul_assoc]
    _ = a/b := by rw [hu, hv, mul_div_mul_left _ _ hs]

theorem pressure_unit_squared_small_scaling (y ε : ℝ) (hε : ε ≠ 0) (hp : smallScale y ε = 0) :
    ε^14*pressureUnitSquaredCost (y/ε) (1/ε^2) = smallAsymptoticNumerator y ε / smallAsymptoticDenominator y ε := by
  unfold pressureUnitSquaredCost
  exact scaled_cost_ratio _ _ _ _ (ratioPolynomialScale : ℝ) ε 32 14 hε
    (by norm_num [ratioPolynomialScale]) (small_pressure_numerator_identity y ε hε hp)
    (small_pressure_denominator_identity y ε hε hp)

theorem pressure_unit_squared_large_scaling (y ε : ℝ) (hε : ε ≠ 0) :
    ε^16*pressureUnitSquaredCost (y/ε^2) (1/ε^2) = largeAsymptoticNumerator y ε / largeAsymptoticDenominator y ε := by
  unfold pressureUnitSquaredCost
  exact scaled_cost_ratio _ _ _ _ (ratioPolynomialScale : ℝ) ε 40 16 hε
    (by norm_num [ratioPolynomialScale]) (large_pressure_numerator_identity y ε hε)
    (large_pressure_denominator_identity y ε hε)

end GarrenBoozer.Pressure
