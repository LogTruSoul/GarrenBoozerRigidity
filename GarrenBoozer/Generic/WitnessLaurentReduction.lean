import GarrenBoozer.Generic.CharacteristicZeroWitnesses

/-! Exact Laurent reduction of the specialized frequency-chart witnesses. -/

namespace GarrenBoozer.Generic

open Pressure Polynomial WitnessData

structure LaurentWitness {n : ℕ} (W : FrequencyWitness n) where
  rawScale : ℤ
  rawModulus : List (List ℤ)
  rawLeading : List ℤ
  rawBase : List (List ℤ)
  rawForce : List (List ℤ)
  basePole : ℕ
  forcingPole : ℕ
  normalizationQuotient : List (List ℤ)
  residueQuotient : List (List ℤ)
  witnessQuotient : List (List ℤ)
  regularityBezoutA : List ℤ
  regularityBezoutB : List ℤ
  regularityBezoutScale : ℤ
  rawScale_ne_zero : rawScale ≠ 0
  regularityBezoutScale_ne_zero : regularityBezoutScale ≠ 0

def chart6LaurentWitness : LaurentWitness chart6Witness :=
  ⟨chart6LaurentScale, chart6LaurentModulus, chart6LaurentLeading, chart6LaurentBase,
    chart6LaurentForce, chart6LaurentBasePole.toNat, chart6LaurentForcePole.toNat,
    chart6LaurentPhiQuotient, chart6LaurentResidueQuotient, chart6LaurentResidueWitnessQuotient,
    chart6LaurentGoodBezoutA, chart6LaurentGoodBezoutB, chart6LaurentGoodBezoutScale, by decide, by decide⟩

def chart4LaurentWitness : LaurentWitness chart4Witness :=
  ⟨chart4LaurentScale, chart4LaurentModulus, chart4LaurentLeading, chart4LaurentBase,
    chart4LaurentForce, chart4LaurentBasePole.toNat, chart4LaurentForcePole.toNat,
    chart4LaurentPhiQuotient, chart4LaurentResidueQuotient, chart4LaurentResidueWitnessQuotient,
    chart4LaurentGoodBezoutA, chart4LaurentGoodBezoutB, chart4LaurentGoodBezoutScale, by decide, by decide⟩

def chart7LaurentWitness : LaurentWitness chart7Witness :=
  ⟨chart7LaurentScale, chart7LaurentModulus, chart7LaurentLeading, chart7LaurentBase,
    chart7LaurentForce, chart7LaurentBasePole.toNat, chart7LaurentForcePole.toNat,
    chart7LaurentPhiQuotient, chart7LaurentResidueQuotient, chart7LaurentResidueWitnessQuotient,
    chart7LaurentGoodBezoutA, chart7LaurentGoodBezoutB, chart7LaurentGoodBezoutScale, by decide, by decide⟩

namespace LaurentWitness

variable {n : ℕ} {W : FrequencyWitness n}

private def frequencyPower (k : ℕ) : List (List ℤ) := (powCoeffs [0,1] k).map fun i => [i]

private theorem evalScale {K : Type*} [CommRing K] (c d : K) (a : ℤ) : evalBivariate d c [[a]] = a := by
  simp [evalBivariate, evalInt, evalCoeffs]

private theorem evalOneRow {K : Type*} [CommRing K] (c d : K) (p : List ℤ) :
    evalBivariate d c [p] = evalInt c p := by simp [evalBivariate, evalCoeffs]

private theorem evalIntSingleton {K : Type*} [CommRing K] (c : K) (a : ℤ) :
    evalInt c [a] = (a : K) := by simp [evalInt, evalCoeffs]

private theorem evalFrequencyPower {K : Type*} [CommRing K] (c d : K) (k : ℕ) :
    evalBivariate d c (frequencyPower k) = d^k := by
  unfold frequencyPower evalBivariate
  rw [evalCoeffs_map_input]
  have he : (evalInt c ∘ fun x : ℤ => [x]) = (Int.castRingHom K) := by
    funext a
    simp [evalInt, evalCoeffs]
  rw [he]
  change evalInt d (powCoeffs [0,1] k) = d^k
  rw [evalInt_pow]
  simp [evalInt, evalCoeffs]

def pole (L : LaurentWitness W) : ℕ := max L.basePole L.forcingPole

def normalizationDifference (L : LaurentWitness W) : List (List ℤ) :=
  subBiv (subBiv (mulBiv [[W.scale]] L.rawModulus) (mulBiv [L.rawLeading] W.phi))
    (mulBiv [W.witnessQuartic] L.normalizationQuotient)

def residueDifference (L : LaurentWitness W) : List (List ℤ) :=
  subBiv
    (subBiv (subBiv (mulBiv (mulBiv [[L.rawScale]] (frequencyPower L.pole)) W.representative)
      (mulBiv [[W.scale]]
        (addBiv (mulBiv (frequencyPower (L.pole-L.basePole)) L.rawBase)
          (mulBiv (frequencyPower (L.pole-L.forcingPole)) L.rawForce))))
      (mulBiv L.residueQuotient W.phi))
    (mulBiv [W.witnessQuartic] L.witnessQuotient)

def regularityDifference (L : LaurentWitness W) : List (List ℤ) :=
  subBiv (addBiv (mulBiv [L.regularityBezoutA] [W.witnessQuartic])
    (mulBiv (mulBiv [L.regularityBezoutB] [L.rawLeading]) [L.rawModulus.headD []]))
    [[L.regularityBezoutScale]]

def rawModulusValue {K : Type*} [Field K] (L : LaurentWitness W) (c d : K) : K :=
  evalBivariate d c L.rawModulus / (L.rawScale : K)

def rawBaseValue {K : Type*} [Field K] (L : LaurentWitness W) (c d : K) : K :=
  evalBivariate d c L.rawBase / ((L.rawScale : K)*d^L.basePole)

def rawForcingValue {K : Type*} [Field K] (L : LaurentWitness W) (c d : K) : K :=
  evalBivariate d c L.rawForce / ((L.rawScale : K)*d^L.forcingPole)

private theorem evalBiv_constantCoefficient {K : Type*} [CommRing K] (c : K) (p : List (List ℤ)) :
    evalBivariate 0 c p = evalInt c (p.headD []) := by
  cases p <;> simp [evalBivariate, evalCoeffs, evalInt]

theorem leading_and_constant_ne_zero {K : Type*} [Field K] [CharZero K] (L : LaurentWitness W) (c : K)
    (hw : evalInt c W.witnessQuartic = 0)
    (hcheck : L.regularityDifference.all (fun p => p.all (· == 0)) = true) :
    evalInt c L.rawLeading ≠ 0 ∧ L.rawModulusValue c 0 ≠ 0 := by
  have hs : (L.rawScale : K) ≠ 0 := by exact_mod_cast L.rawScale_ne_zero
  have hs' : (L.regularityBezoutScale : K) ≠ 0 := by exact_mod_cast L.regularityBezoutScale_ne_zero
  have h := evalBivariate_zero (0 : K) c L.regularityDifference hcheck
  simp only [regularityDifference, evalBivariate_sub, evalBivariate_add, evalBivariate_mul,
    evalOneRow, evalIntSingleton, hw, mul_zero, zero_add, sub_eq_zero] at h
  refine ⟨?_, ?_⟩
  · intro hz
    rw [hz, mul_zero, zero_mul] at h
    exact hs' h.symm
  · unfold rawModulusValue
    rw [evalBiv_constantCoefficient]
    refine div_ne_zero ?_ hs
    intro hz
    rw [hz, mul_zero] at h
    exact hs' h.symm

theorem evalNormalizedModulus {K : Type*} [Field K] [CharZero K] (L : LaurentWitness W) (c d : K)
    (hw : evalInt c W.witnessQuartic = 0)
    (hcheck : L.normalizationDifference.all (fun p => p.all (· == 0)) = true) :
    L.rawModulusValue c d = (evalInt c L.rawLeading / (L.rawScale : K)) *
      (monicModulus (W.modulusTail c)).eval d := by
  have hs : (W.scale : K) ≠ 0 := by exact_mod_cast W.scale_ne_zero
  have hs' : (L.rawScale : K) ≠ 0 := by exact_mod_cast L.rawScale_ne_zero
  have h := evalBivariate_zero d c L.normalizationDifference hcheck
  rw [normalizationDifference, evalBivariate_sub, evalBivariate_sub, evalBivariate_mul,
    evalBivariate_mul, evalBivariate_mul, evalScale, evalOneRow, evalOneRow, hw, zero_mul, sub_zero,
    sub_eq_zero, W.evalPhi c d hs] at h
  have hr : evalBivariate d c L.rawModulus = evalInt c L.rawLeading * (monicModulus (W.modulusTail c)).eval d := by
    apply mul_left_cancel₀ hs
    linear_combination h
  rw [rawModulusValue, hr]
  ring

theorem evalRepresentativeAtModulusRoot {K : Type*} [Field K] [CharZero K] (L : LaurentWitness W)
    (c d : K) (hd : d ≠ 0) (hw : evalInt c W.witnessQuartic = 0)
    (hp : (monicModulus (W.modulusTail c)).eval d = 0)
    (hcheck : L.residueDifference.all (fun p => p.all (· == 0)) = true) :
    (lowPolynomial (W.reducedRepresentative c)).eval d = L.rawBaseValue c d + L.rawForcingValue c d := by
  have hs : (W.scale : K) ≠ 0 := by exact_mod_cast W.scale_ne_zero
  have hr : (L.rawScale : K) ≠ 0 := by exact_mod_cast L.rawScale_ne_zero
  have h := evalBivariate_zero d c L.residueDifference hcheck
  simp only [residueDifference, evalBivariate_sub, evalBivariate_add, evalBivariate_mul,
    evalFrequencyPower, evalOneRow, evalIntSingleton, W.evalRepresentative c d hs, W.evalPhi c d hs,
    hp, hw, mul_zero, zero_mul, sub_zero, sub_eq_zero] at h
  have hbase : d^L.pole = d^(L.pole-L.basePole)*d^L.basePole := by
    have hle : L.basePole ≤ L.pole := le_max_left L.basePole L.forcingPole
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hforce : d^L.pole = d^(L.pole-L.forcingPole)*d^L.forcingPole := by
    have hle : L.forcingPole ≤ L.pole := le_max_right L.basePole L.forcingPole
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hc : d^L.pole ≠ 0 := pow_ne_zero _ hd
  apply mul_left_cancel₀ (mul_ne_zero hs (mul_ne_zero hr hc))
  unfold rawBaseValue rawForcingValue
  have hB : (L.rawScale : K)*d^L.pole * (evalBivariate d c L.rawBase/((L.rawScale : K)*d^L.basePole)) =
      d^(L.pole-L.basePole)*evalBivariate d c L.rawBase := by
    rw [hbase]
    field_simp
  have hF : (L.rawScale : K)*d^L.pole * (evalBivariate d c L.rawForce/((L.rawScale : K)*d^L.forcingPole)) =
      d^(L.pole-L.forcingPole)*evalBivariate d c L.rawForce := by
    rw [hforce]
    field_simp
  calc
    _ = (W.scale : K) * (d^(L.pole-L.basePole)*evalBivariate d c L.rawBase +
        d^(L.pole-L.forcingPole)*evalBivariate d c L.rawForce) := by linear_combination h
    _ = _ := by rw [← hB, ← hF, ← mul_add]; ring

theorem force_ne_zero_at_common_root {K : Type*} [Field K] [CharZero K] (L : LaurentWitness W) (c d : K)
    (hd : d ≠ 0) (hw : evalInt c W.witnessQuartic = 0)
    (hp : (monicModulus (W.modulusTail c)).eval d = 0) (hb : L.rawBaseValue c d = 0)
    (hbez : W.bezoutDifference.all (fun p => p.all (· == 0)) = true)
    (hrep : L.residueDifference.all (fun p => p.all (· == 0)) = true) : L.rawForcingValue c d ≠ 0 := by
  have hnorm := W.norm_ne_zero_of_bezout c hw hbez
  have h := quotientMulMatrix_no_common_root _ _ hnorm hp
  rw [L.evalRepresentativeAtModulusRoot c d hd hw hp hrep, hb, zero_add] at h
  exact h

theorem force_ne_zero_at_raw_common_root {K : Type*} [Field K] [CharZero K] (L : LaurentWitness W)
    (c d : K) (hd : d ≠ 0) (hw : evalInt c W.witnessQuartic = 0)
    (ha : L.rawModulusValue c d = 0) (hb : L.rawBaseValue c d = 0)
    (hbez : W.bezoutDifference.all (fun p => p.all (· == 0)) = true)
    (hnorm : L.normalizationDifference.all (fun p => p.all (· == 0)) = true)
    (hrep : L.residueDifference.all (fun p => p.all (· == 0)) = true)
    (hregular : L.regularityDifference.all (fun p => p.all (· == 0)) = true) :
    L.rawForcingValue c d ≠ 0 := by
  have hlead := (L.leading_and_constant_ne_zero c hw hregular).1
  have hs : (L.rawScale : K) ≠ 0 := by exact_mod_cast L.rawScale_ne_zero
  rw [L.evalNormalizedModulus c d hw hnorm] at ha
  have hp := (mul_eq_zero.mp ha).resolve_left (div_ne_zero hlead hs)
  exact L.force_ne_zero_at_common_root c d hd hw hp hb hbez hrep

end LaurentWitness

set_option maxRecDepth 8192 in
theorem chart6_Laurent_certificates :
    chart6LaurentWitness.normalizationDifference.all (fun p => p.all (· == 0)) = true ∧
    chart6LaurentWitness.residueDifference.all (fun p => p.all (· == 0)) = true ∧
    chart6LaurentWitness.regularityDifference.all (fun p => p.all (· == 0)) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart4_Laurent_certificates :
    chart4LaurentWitness.normalizationDifference.all (fun p => p.all (· == 0)) = true ∧
    chart4LaurentWitness.residueDifference.all (fun p => p.all (· == 0)) = true ∧
    chart4LaurentWitness.regularityDifference.all (fun p => p.all (· == 0)) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart7_Laurent_certificates :
    chart7LaurentWitness.normalizationDifference.all (fun p => p.all (· == 0)) = true ∧
    chart7LaurentWitness.residueDifference.all (fun p => p.all (· == 0)) = true ∧
    chart7LaurentWitness.regularityDifference.all (fun p => p.all (· == 0)) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart6_forcing_ne_zero_at_witness_frequency {K : Type*} [Field K] [CharZero K] (c d : K)
    (hc : evalInt c chart6WitnessQuartic = 0) (hd : d ≠ 0)
    (ha : chart6LaurentWitness.rawModulusValue c d = 0) (hb : chart6LaurentWitness.rawBaseValue c d = 0) :
    chart6LaurentWitness.rawForcingValue c d ≠ 0 :=
  chart6LaurentWitness.force_ne_zero_at_raw_common_root c d hd hc ha hb (by decide +kernel)
    chart6_Laurent_certificates.1 chart6_Laurent_certificates.2.1 chart6_Laurent_certificates.2.2

set_option maxRecDepth 8192 in
theorem chart4_forcing_ne_zero_at_witness_frequency {K : Type*} [Field K] [CharZero K] (c d : K)
    (hc : evalInt c chart4WitnessQuartic = 0) (hd : d ≠ 0)
    (ha : chart4LaurentWitness.rawModulusValue c d = 0) (hb : chart4LaurentWitness.rawBaseValue c d = 0) :
    chart4LaurentWitness.rawForcingValue c d ≠ 0 :=
  chart4LaurentWitness.force_ne_zero_at_raw_common_root c d hd hc ha hb (by decide +kernel)
    chart4_Laurent_certificates.1 chart4_Laurent_certificates.2.1 chart4_Laurent_certificates.2.2

private def resonantDifference (pc : List ℤ) (p q₁ q₂ : List (List ℤ)) : List (List ℤ) :=
  subBiv (subBiv p (mulBiv [[4],[0],[1]] q₁)) (mulBiv [pc] q₂)

private theorem evaluate_resonance_certificate {K : Type*} [CommRing K]
    (c d : K) (pc : List ℤ) (p q₁ q₂ : List (List ℤ)) (hc : evalInt c pc = 0) (hd : d^2+4 = 0)
    (h : (resonantDifference pc p q₁ q₂).all (fun row => row.all (· == 0)) = true) :
    evalBivariate d c p = 0 := by
  have hz := evalBivariate_zero d c _ h
  have hd' : evalBivariate d c [[4],[0],[1]] = d^2+4 := by
    simp [evalBivariate, evalInt, evalCoeffs, pow_two, add_comm]
  have hc' : evalBivariate d c [pc] = 0 := by simp [evalBivariate, evalCoeffs, hc]
  rw [resonantDifference, evalBivariate_sub, evalBivariate_sub, evalBivariate_mul,
    evalBivariate_mul, hd', hd, hc', zero_mul, zero_mul, sub_zero, sub_zero] at hz
  exact hz

set_option maxRecDepth 8192 in
theorem chart6_m2_resonant_witness {K : Type*} [Field K] [CharZero K] (c d : K)
    (hc : evalInt c chart6WitnessQuartic = 0) (hd : d^2+4 = 0) :
    chart6LaurentWitness.rawModulusValue c d = 0 ∧ chart6LaurentWitness.rawBaseValue c d = 0 ∧
    chart6LaurentWitness.rawForcingValue c d ≠ 0 := by
  have h0 : d ≠ 0 := by intro hz; norm_num [hz] at hd
  have ha : chart6LaurentWitness.rawModulusValue c d = 0 := by
    have h := evaluate_resonance_certificate c d chart6WitnessQuartic chart6LaurentModulus
      chart6ResonantModulusFrequencyQuotient chart6ResonantModulusWitnessQuotient hc hd (by decide +kernel)
    unfold LaurentWitness.rawModulusValue
    change evalBivariate d c chart6LaurentModulus / _ = _
    rw [h, zero_div]
  have hb : chart6LaurentWitness.rawBaseValue c d = 0 := by
    have h := evaluate_resonance_certificate c d chart6WitnessQuartic chart6LaurentBase
      chart6ResonantBaseFrequencyQuotient chart6ResonantBaseWitnessQuotient hc hd (by decide +kernel)
    unfold LaurentWitness.rawBaseValue
    change evalBivariate d c chart6LaurentBase / _ = _
    rw [h, zero_div]
  exact ⟨ha,hb,chart6_forcing_ne_zero_at_witness_frequency c d hc h0 ha hb⟩

set_option maxRecDepth 8192 in
theorem chart4_m2_resonant_witness {K : Type*} [Field K] [CharZero K] (c d : K)
    (hc : evalInt c chart4WitnessQuartic = 0) (hd : d^2+4 = 0) :
    chart4LaurentWitness.rawModulusValue c d = 0 ∧ chart4LaurentWitness.rawBaseValue c d = 0 ∧
    chart4LaurentWitness.rawForcingValue c d ≠ 0 := by
  have h0 : d ≠ 0 := by intro hz; norm_num [hz] at hd
  have ha : chart4LaurentWitness.rawModulusValue c d = 0 := by
    have h := evaluate_resonance_certificate c d chart4WitnessQuartic chart4LaurentModulus
      chart4ResonantModulusFrequencyQuotient chart4ResonantModulusWitnessQuotient hc hd (by decide +kernel)
    unfold LaurentWitness.rawModulusValue
    change evalBivariate d c chart4LaurentModulus / _ = _
    rw [h, zero_div]
  have hb : chart4LaurentWitness.rawBaseValue c d = 0 := by
    have h := evaluate_resonance_certificate c d chart4WitnessQuartic chart4LaurentBase
      chart4ResonantBaseFrequencyQuotient chart4ResonantBaseWitnessQuotient hc hd (by decide +kernel)
    unfold LaurentWitness.rawBaseValue
    change evalBivariate d c chart4LaurentBase / _ = _
    rw [h, zero_div]
  exact ⟨ha,hb,chart4_forcing_ne_zero_at_witness_frequency c d hc h0 ha hb⟩

section FiniteReductions

local instance laurentPrime73 : Fact (Nat.Prime 73) := ⟨by decide⟩
local instance laurentPrime113 : Fact (Nat.Prime 113) := ⟨by decide⟩

private theorem roots_dSquared_plus_four {K : Type*} [Field K] (d r : K)
    (hr : r^2+4 = 0) (hd : d^2+4 = 0) : d = r ∨ d = -r := by
  have h : (d-r)*(d+r) = 0 := by linear_combination hd-hr
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

def LaurentReduction {n p : ℕ} [Fact (Nat.Prime p)] {W : FrequencyWitness n} (L : LaurentWitness W)
    (c a q : ZMod p) (d : ZMod p) : Prop :=
  (L.rawScale : ZMod p) ≠ 0 ∧ L.rawModulusValue c 0 = a ∧
    L.rawModulusValue c d = 0 ∧ L.rawBaseValue c d = 0 ∧ L.rawForcingValue c d = q

set_option maxRecDepth 8192 in
theorem chart6_Laurent_reduction_73 (d : ZMod 73) (hd : d^2+4 = 0) :
    LaurentReduction chart6LaurentWitness 8 50 53 d := by
  rcases roots_dSquared_plus_four d (54 : ZMod 73) (by decide +kernel) hd with h | h <;>
    rw [h, LaurentReduction] <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart6_Laurent_reduction_113 (d : ZMod 113) (hd : d^2+4 = 0) :
    LaurentReduction chart6LaurentWitness 42 8 96 d := by
  rcases roots_dSquared_plus_four d (30 : ZMod 113) (by decide +kernel) hd with h | h <;>
    rw [h, LaurentReduction] <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart4_Laurent_reduction_73 (d : ZMod 73) (hd : d^2+4 = 0) :
    LaurentReduction chart4LaurentWitness 14 25 68 d := by
  rcases roots_dSquared_plus_four d (54 : ZMod 73) (by decide +kernel) hd with h | h <;>
    rw [h, LaurentReduction] <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart4_Laurent_reduction_113 (d : ZMod 113) (hd : d^2+4 = 0) :
    LaurentReduction chart4LaurentWitness 59 111 97 d := by
  rcases roots_dSquared_plus_four d (30 : ZMod 113) (by decide +kernel) hd with h | h <;>
    rw [h, LaurentReduction] <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chart7_Laurent_reduction_73 :
    (chart7LaurentWitness.rawScale : ZMod 73) ≠ 0 ∧ chart7LaurentWitness.rawModulusValue (3 : ZMod 73) 0 = 32 :=
  by decide +kernel

set_option maxRecDepth 8192 in
theorem chart7_Laurent_reduction_113 :
    (chart7LaurentWitness.rawScale : ZMod 113) ≠ 0 ∧ chart7LaurentWitness.rawModulusValue (3 : ZMod 113) 0 = 74 :=
  by decide +kernel

end FiniteReductions

end GarrenBoozer.Generic
