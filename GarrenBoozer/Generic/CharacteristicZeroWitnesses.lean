import GarrenBoozer.Generic.FiniteFieldWitnesses
import GarrenBoozer.Generic.QuotientBasis
import GarrenBoozer.Generic.WitnessData
import GarrenBoozer.Pressure.ObstructionCertificate
import GarrenBoozer.Pressure.ResonanceRoots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots

/-! Common exact quotient data for the six reductions and characteristic-zero witnesses. -/

namespace GarrenBoozer.Generic

open Pressure Polynomial
open WitnessData

structure FrequencyWitness (n : ℕ) where
  witnessQuartic : List ℤ
  solvedTNumerator : List ℤ
  solvedTDenominator : ℤ
  scale : ℤ
  phi : List (List ℤ)
  representative : List (List ℤ)
  bezoutA : List (List ℤ)
  bezoutB : List (List ℤ)
  bezoutScale : ℤ
  quarticQuotient : List (List ℤ)
  phi_form : phi = List.ofFn (fun i : Fin (n+1) => phi.getD i.val []) ++ [[scale]]
  representative_form : representative ++ List.replicate (n+1-representative.length) [] =
    List.ofFn (fun i : Fin (n+1) => representative.getD i.val [])
  scale_ne_zero : scale ≠ 0
  bezoutScale_ne_zero : bezoutScale ≠ 0

set_option maxRecDepth 8192 in
def chart6Witness : FrequencyWitness 5 where
  witnessQuartic := chart6WitnessQuartic
  solvedTNumerator := chart6WitnessTNumerator
  solvedTDenominator := chart6WitnessTDenominator
  scale := chart6CoefficientScale
  phi := chart6Modulus
  representative := chart6Representative
  bezoutA := chart6BezoutA
  bezoutB := chart6BezoutB
  bezoutScale := chart6BezoutScale
  quarticQuotient := chart6WitnessQuotient
  phi_form := by decide +kernel
  representative_form := by decide +kernel
  scale_ne_zero := by decide
  bezoutScale_ne_zero := by decide

set_option maxRecDepth 8192 in
def chart4Witness : FrequencyWitness 3 where
  witnessQuartic := chart4WitnessQuartic
  solvedTNumerator := chart4WitnessTNumerator
  solvedTDenominator := chart4WitnessTDenominator
  scale := chart4CoefficientScale
  phi := chart4Modulus
  representative := chart4Representative
  bezoutA := chart4BezoutA
  bezoutB := chart4BezoutB
  bezoutScale := chart4BezoutScale
  quarticQuotient := chart4WitnessQuotient
  phi_form := by decide +kernel
  representative_form := by decide +kernel
  scale_ne_zero := by decide
  bezoutScale_ne_zero := by decide

set_option maxRecDepth 8192 in
def chart7Witness : FrequencyWitness 6 where
  witnessQuartic := chart7WitnessQuartic
  solvedTNumerator := chart7WitnessTNumerator
  solvedTDenominator := chart7WitnessTDenominator
  scale := chart7CoefficientScale
  phi := chart7Modulus
  representative := chart7Representative
  bezoutA := chart7BezoutA
  bezoutB := chart7BezoutB
  bezoutScale := chart7BezoutScale
  quarticQuotient := chart7WitnessQuotient
  phi_form := by decide +kernel
  representative_form := by decide +kernel
  scale_ne_zero := by decide
  bezoutScale_ne_zero := by decide

namespace FrequencyWitness

variable {n : ℕ}

def modulusTail {K : Type*} [Field K] (W : FrequencyWitness n) (c : K) : Fin (n+1) → K :=
  fun i => evalInt c (W.phi.getD i.val []) / (W.scale : K)

def reducedRepresentative {K : Type*} [Field K] (W : FrequencyWitness n) (c : K) : Fin (n+1) → K :=
  fun i => evalInt c (W.representative.getD i.val []) / (W.scale : K)

def bezoutDifference (W : FrequencyWitness n) : List (List ℤ) :=
  subBiv (addBiv (mulBiv W.bezoutA W.phi) (mulBiv W.bezoutB W.representative))
    (addBiv [[W.bezoutScale]] (mulBiv [W.witnessQuartic] W.quarticQuotient))

private theorem evalCoeffs_append {K : Type*} [CommRing K] {A : Type*} (f : A → K) (x : K)
    (p q : List A) : evalCoeffs f x (p++q) = evalCoeffs f x p + x^p.length * evalCoeffs f x q := by
  induction p with
  | nil => simp [evalCoeffs]
  | cons a as ih => simp only [List.cons_append, evalCoeffs, List.length_cons, ih, pow_succ]; ring

private theorem evalBiv_ofFn {K : Type*} [CommRing K] (c d : K) {m : ℕ} (rows : Fin m → List ℤ) :
    evalBivariate d c (List.ofFn rows) = ∑ i, evalInt c (rows i) * d^i.val := by
  induction m with
  | zero => simp [evalBivariate, evalCoeffs]
  | succ m ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change evalInt c (rows 0) + d * evalBivariate d c (List.ofFn (fun i => rows i.succ)) = _
    rw [ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem evalBiv_emptyPadding {K : Type*} [CommRing K] (c d : K) (p : List (List ℤ)) (k : ℕ) :
    evalBivariate d c (p ++ List.replicate k []) = evalBivariate d c p := by
  have h : evalBivariate d c (List.replicate k []) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change 0 + d*evalBivariate d c (List.replicate k []) = 0
      rw [ih, mul_zero, add_zero]
  unfold evalBivariate at h ⊢
  rw [evalCoeffs_append, h, mul_zero, add_zero]

theorem evalPhi {K : Type*} [Field K] (W : FrequencyWitness n) (c d : K) (hs : (W.scale : K) ≠ 0) :
    evalBivariate d c W.phi = (W.scale : K) * (monicModulus (W.modulusTail c)).eval d := by
  have h : evalBivariate d c W.phi =
      evalBivariate d c (List.ofFn (fun i : Fin (n+1) => W.phi.getD i.val [])) + d^(n+1)*(W.scale : K) := by
    nth_rw 1 [W.phi_form]
    simp [evalBivariate, evalCoeffs_append, evalInt, evalCoeffs]
    ring
  rw [h, evalBiv_ofFn]
  simp only [monicModulus, lowPolynomial, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
    modulusTail, mul_add, Finset.mul_sum]
  rw [mul_comm (d^(n+1)), add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem evalRepresentative {K : Type*} [Field K] (W : FrequencyWitness n) (c d : K) (hs : (W.scale : K) ≠ 0) :
    evalBivariate d c W.representative = (W.scale : K) * (lowPolynomial (W.reducedRepresentative c)).eval d := by
  rw [← evalBiv_emptyPadding c d W.representative (n+1-W.representative.length), W.representative_form,
    evalBiv_ofFn]
  simp only [lowPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    reducedRepresentative, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

private noncomputable def polynomialFromRows {K : Type*} [CommRing K] (c : K) (p : List (List ℤ)) : K[X] :=
  evalCoeffs (fun row => C (evalInt c row)) X p

private theorem polynomialFromRows_eval {K : Type*} [CommRing K] (c d : K) (p : List (List ℤ)) :
    (polynomialFromRows c p).eval d = evalBivariate d c p := by
  induction p with
  | nil => simp [polynomialFromRows, evalCoeffs, evalBivariate]
  | cons a as ih =>
    simp only [polynomialFromRows, evalCoeffs, eval_add, eval_mul, eval_X, eval_C, evalBivariate] at *
    rw [ih]

theorem norm_ne_zero_of_bezout {K : Type*} [Field K] [CharZero K] (W : FrequencyWitness n) (c : K)
    (hw : evalInt c W.witnessQuartic = 0)
    (hcert : W.bezoutDifference.all (fun p => p.all (· == 0)) = true) :
    (quotientMulMatrix (W.modulusTail c) (W.reducedRepresentative c)).det ≠ 0 := by
  have hs : (W.scale : K) ≠ 0 := by exact_mod_cast W.scale_ne_zero
  have hb : (W.bezoutScale : K) ≠ 0 := by exact_mod_cast W.bezoutScale_ne_zero
  apply quotientMulMatrix_det_ne_zero_of_coprime
  refine ⟨C ((W.scale : K)/(W.bezoutScale : K))*polynomialFromRows c W.bezoutA,
    C ((W.scale : K)/(W.bezoutScale : K))*polynomialFromRows c W.bezoutB, ?_⟩
  apply Polynomial.funext
  intro d
  have h := evalBivariate_zero d c W.bezoutDifference hcert
  rw [bezoutDifference, evalBivariate_sub, evalBivariate_add, evalBivariate_add,
    evalBivariate_mul, evalBivariate_mul, evalBivariate_mul, sub_eq_zero, evalPhi W c d hs,
    evalRepresentative W c d hs] at h
  have hc' : evalBivariate d c [W.witnessQuartic] = 0 := by
    simp [evalBivariate, evalCoeffs, hw]
  have hb' : evalBivariate d c [[W.bezoutScale]] = W.bezoutScale := by
    simp [evalBivariate, evalInt, evalCoeffs]
  rw [hc', hb', zero_mul, add_zero] at h
  simp only [eval_add, eval_mul, eval_C, polynomialFromRows_eval, eval_one]
  field_simp
  linear_combination h

end FrequencyWitness

set_option maxRecDepth 8192 in
theorem chart6_witness_norm_nonzero {K : Type*} [Field K] [CharZero K]
    (c : K) (hc : evalInt c chart6WitnessQuartic = 0) :
    (quotientMulMatrix (chart6Witness.modulusTail c) (chart6Witness.reducedRepresentative c)).det ≠ 0 :=
  chart6Witness.norm_ne_zero_of_bezout c hc (by decide +kernel)

set_option maxRecDepth 8192 in
theorem chart4_witness_norm_nonzero {K : Type*} [Field K] [CharZero K]
    (c : K) (hc : evalInt c chart4WitnessQuartic = 0) :
    (quotientMulMatrix (chart4Witness.modulusTail c) (chart4Witness.reducedRepresentative c)).det ≠ 0 :=
  chart4Witness.norm_ne_zero_of_bezout c hc (by decide +kernel)

set_option maxRecDepth 8192 in
theorem chart7_witness_norm_nonzero :
    (quotientMulMatrix (chart7Witness.modulusTail (3 : ℝ)) (chart7Witness.reducedRepresentative (3 : ℝ))).det ≠ 0 :=
  chart7Witness.norm_ne_zero_of_bezout 3 (by norm_num [chart7Witness, chart7WitnessQuartic, evalInt, evalCoeffs])
    (by decide +kernel)

theorem chart4_quartic_is_pressure_resonance (c : ℝ) :
    evalInt c chart4WitnessQuartic = resonanceQuartic c 4 := by
  rw [resonanceQuartic_formula]
  norm_num [evalInt, evalCoeffs, chart4WitnessQuartic]
  ring

theorem chart4_witness_parameter_is_pressure_T (c : ℝ) :
    evalInt c chart4WitnessTNumerator / (chart4WitnessTDenominator : ℝ) = pressureT c 4 := by
  rw [pressureT, pressureTNum_formula, pressureTDen_formula]
  norm_num [evalInt, evalCoeffs, chart4WitnessTNumerator, chart4WitnessTDenominator]
  ring

theorem chart4_witness_norm_nonzero_at_pressure_resonance (c : ℝ)
    (hc : resonanceQuartic c 4 = 0) :
    (quotientMulMatrix (chart4Witness.modulusTail c) (chart4Witness.reducedRepresentative c)).det ≠ 0 :=
  chart4_witness_norm_nonzero c ((chart4_quartic_is_pressure_resonance c).trans hc)

private noncomputable def witness6Polynomial : ℝ[X] :=
  evalCoeffs (fun i : ℤ => C (i : ℝ)) X chart6WitnessQuartic

private theorem eval_witness6Polynomial (c : ℝ) : witness6Polynomial.eval c = evalInt c chart6WitnessQuartic := by
  change (Polynomial.evalRingHom c) (evalCoeffs (fun i : ℤ => C (i : ℝ)) X chart6WitnessQuartic) = _
  rw [evalCoeffs_map]
  change evalCoeffs (fun i : ℤ => (C (i : ℝ)).eval c) ((X : ℝ[X]).eval c) chart6WitnessQuartic = _
  simp [evalInt]

theorem chart6_witnesses_in_manuscript_intervals :
    (∃ c ∈ Set.Ioo (-138/67 : ℝ) (-35/17), evalInt c chart6WitnessQuartic = 0 ∧
      (quotientMulMatrix (chart6Witness.modulusTail c) (chart6Witness.reducedRepresentative c)).det ≠ 0) ∧
    (∃ c ∈ Set.Ioo (-73/41 : ℝ) (-89/50), evalInt c chart6WitnessQuartic = 0 ∧
      (quotientMulMatrix (chart6Witness.modulusTail c) (chart6Witness.reducedRepresentative c)).det ≠ 0) := by
  have ha : ∃ c ∈ Set.Ioo (-138/67 : ℝ) (-35/17), witness6Polynomial.eval c = 0 := by
    apply interval_root (by norm_num)
    norm_num [eval_witness6Polynomial, evalInt, evalCoeffs, chart6WitnessQuartic]
  have hb : ∃ c ∈ Set.Ioo (-73/41 : ℝ) (-89/50), witness6Polynomial.eval c = 0 := by
    apply interval_root (by norm_num)
    norm_num [eval_witness6Polynomial, evalInt, evalCoeffs, chart6WitnessQuartic]
  obtain ⟨a, ha, ha0⟩ := ha
  obtain ⟨b, hb, hb0⟩ := hb
  rw [eval_witness6Polynomial] at ha0 hb0
  exact ⟨⟨a, ha, ha0, chart6_witness_norm_nonzero a ha0⟩,
    ⟨b, hb, hb0, chart6_witness_norm_nonzero b hb0⟩⟩

private def rawPairBezoutDifference : List (List ℤ) :=
  subBiv (addBiv (mulBiv [chart7RawBezoutA] [chart7RawA]) (mulBiv [chart7RawBezoutB] [chart7RawB]))
    [[chart7RawBezoutScale]]

set_option maxRecDepth 8192 in
private theorem rawPairBezoutDifference_zero :
    rawPairBezoutDifference.all (fun p => p.all (· == 0)) = true := by decide +kernel

theorem chart7_raw_pair_bezout {K : Type*} [CommRing K] (d : K) :
    evalInt d chart7RawBezoutA * evalInt d chart7RawA +
      evalInt d chart7RawBezoutB * evalInt d chart7RawB = (chart7RawBezoutScale : K) := by
  have h := evalBivariate_zero (0 : K) d rawPairBezoutDifference rawPairBezoutDifference_zero
  rw [rawPairBezoutDifference, evalBivariate_sub, evalBivariate_add, evalBivariate_mul,
    evalBivariate_mul, sub_eq_zero] at h
  simpa [evalBivariate, evalCoeffs, evalInt] using h

theorem chart7_raw_pair_no_common_root {K : Type*} [Field K] [CharZero K] (d : K) :
    ¬ (evalInt d chart7RawA = 0 ∧ evalInt d chart7RawB = 0) := by
  rintro ⟨ha,hb⟩
  have h := chart7_raw_pair_bezout d
  rw [ha,hb,mul_zero,mul_zero,add_zero] at h
  have hscale : (chart7RawBezoutScale : K) ≠ 0 := by norm_num [chart7RawBezoutScale]
  exact hscale h.symm

section FiniteReductions

local instance prime73 : Fact (Nat.Prime 73) := ⟨by decide⟩
local instance prime113 : Fact (Nat.Prime 113) := ⟨by decide⟩

structure WitnessReduces {n p : ℕ} [Fact (Nat.Prime p)] (W : FrequencyWitness n)
    (c t : ZMod p) (a q : Fin (n+1) → ZMod p) : Prop where
  coefficientDenominator : (W.scale : ZMod p) ≠ 0
  parameterDenominator : (W.solvedTDenominator : ZMod p) ≠ 0
  root : evalInt c W.witnessQuartic = 0
  parameter : evalInt c W.solvedTNumerator = t * (W.solvedTDenominator : ZMod p)
  modulus : W.modulusTail c = a
  representative : W.reducedRepresentative c = q

set_option maxRecDepth 8192 in
theorem chart6_reduction_73 : WitnessReduces chart6Witness (8 : ZMod 73) 26
    ![30, 0, 36, 0, 2, 0] ![27, 0, 43, 0, 58, 0] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals funext i; fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart6_reduction_113 : WitnessReduces chart6Witness (42 : ZMod 113) 60
    ![25, 0, 100, 0, 91, 0] ![109, 0, 2, 0, 35, 0] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals funext i; fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart4_reduction_73 : WitnessReduces chart4Witness (14 : ZMod 73) 2
    ![9, 0, 61, 0] ![30, 0, 27, 0] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals funext i; fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart4_reduction_113 : WitnessReduces chart4Witness (59 : ZMod 113) 87
    ![95, 0, 56, 0] ![57, 0, 103, 0] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals funext i; fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart7_reduction_73 : WitnessReduces chart7Witness (3 : ZMod 73) 5
    ![63, 45, 39, 18, 64, 15, 64] ![64, 12, 65, 22, 47, 6, 21] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals funext i; fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart7_reduction_113 : WitnessReduces chart7Witness (3 : ZMod 113) 5
    ![90, 75, 23, 58, 103, 79, 18] ![32, 91, 2, 33, 36, 20, 69] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals funext i; fin_cases i <;> decide +kernel

theorem WitnessReduces.det_eq {n p : ℕ} [Fact (Nat.Prime p)] (W : FrequencyWitness n)
    (c t : ZMod p) (a q : Fin (n+1) → ZMod p) (h : WitnessReduces W c t a q) :
    (quotientMulMatrix (W.modulusTail c) (W.reducedRepresentative c)).det =
      (quotientMulMatrix a q).det := by
  rw [h.modulus, h.representative]

end FiniteReductions

end GarrenBoozer.Generic
