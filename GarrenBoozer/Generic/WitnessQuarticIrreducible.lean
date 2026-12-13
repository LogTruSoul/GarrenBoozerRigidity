import GarrenBoozer.Generic.CharacteristicZeroWitnesses
import GarrenBoozer.Generic.LinearChartCoordinateNorm
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Eval.Irreducible

namespace GarrenBoozer.Generic

open Polynomial WitnessData

noncomputable section

private def quartic {R : Type*} [CommRing R] (a b c d : R) : R[X] :=
  X^4+C d*X^3+C c*X^2+C b*X+C a

private theorem quartic_eq_modulus {R : Type*} [CommRing R] (a b c d : R) :
    quartic a b c d = monicModulus ![a,b,c,d] := by
  simp [quartic,monicModulus,lowPolynomial,Fin.sum_univ_succ]
  ring

private theorem monic_quartic_irreducible {K : Type*} [Field K] (a b c d : K)
    (hl : ∀ u : K, u^4+d*u^3+c*u^2+b*u+a ≠ 0)
    (hq : ∀ u v : K, ¬ (v^2-u^2*v+d*u*v-c*v+a = 0 ∧
      2*u*v-u^3+d*(u^2-v)-c*u+b = 0)) :
    Irreducible (quartic a b c d) := by
  have hm : (quartic a b c d).Monic := by rw [quartic_eq_modulus]; exact monicModulus_monic _
  have hd : (quartic a b c d).natDegree = 4 := by
    rw [quartic_eq_modulus,monicModulus_natDegree]
  have hp : quartic a b c d ≠ 1 := by
    intro h
    rw [h,natDegree_one] at hd
    omega
  refine (hm.irreducible_iff_lt_natDegree_lt hp).2 ?_
  intro q hMon hDeg hDiv
  rw [hd,Finset.mem_Ioc] at hDeg
  have hf (n : ℕ) (hn : q.natDegree = n+1) :
      monicModulus (fun i : Fin (n+1) => q.coeff i.val) = q := by
    have h := monicModulus_normalizedFrequencyCoefficients q hn
    unfold normalizedFrequencyCoefficients at h
    simpa only [hMon.leadingCoeff,inv_one,one_mul,C_1] using h
  have hCases : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hCases with h₁|h₂
  · have hq₁ : q = X-C (-(q.coeff 0)) := by
      simpa [monicModulus,lowPolynomial,Fin.sum_univ_succ,sub_eq_add_neg] using (hf 0 h₁).symm
    rw [hq₁,dvd_iff_isRoot] at hDiv
    exact hl (-(q.coeff 0)) (by simpa [IsRoot,quartic] using hDiv)
  · let u := q.coeff 1
    let v := q.coeff 0
    have hq₂ : q = X^2+C u*X+C v := by
      simpa [monicModulus,lowPolynomial,Fin.sum_univ_succ,u,v,add_assoc,add_left_comm,add_comm] using
        (hf 1 h₂).symm
    let r₀ := v^2-u^2*v+d*u*v-c*v+a
    let r₁ := 2*u*v-u^3+d*(u^2-v)-c*u+b
    let r : K[X] := C r₁*X+C r₀
    have hDivision : r = quartic a b c d-q*(X^2+C (d-u)*X+C (c-v-u*(d-u))) := by
      rw [hq₂]
      simp only [r,r₀,r₁,quartic,C_add,C_sub,C_mul,C_pow,map_ofNat]
      ring
    have hrd : q ∣ r := by
      rw [hDivision]
      exact dvd_sub hDiv (dvd_mul_right _ _)
    have hSmall : r.natDegree ≤ 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      simp only [r,coeff_add,coeff_C_mul_X,coeff_C,if_neg (ne_of_gt hj),
        if_neg (show j ≠ 0 by omega),add_zero]
    have hz : r = 0 := by
      by_contra hr
      have hh := natDegree_le_of_dvd hrd hr
      omega
    have hc₀ := congrArg (fun p : K[X] => p.coeff 0) hz
    have hc₁ := congrArg (fun p : K[X] => p.coeff 1) hz
    exact hq u v ⟨by simpa [r,coeff_C_mul_X] using hc₀,by simpa [r,coeff_C_mul_X] using hc₁⟩

def witnessQuartic (cs : List ℤ) : ℤ[X] :=
  C (cs.getD 4 0)*X^4+C (cs.getD 3 0)*X^3+C (cs.getD 2 0)*X^2+C (cs.getD 1 0)*X+C (cs.getD 0 0)

theorem witnessQuartic_eval₂_five {K : Type*} [CommRing K] (a b c d e : ℤ) (v : K) :
    (witnessQuartic [a,b,c,d,e]).eval₂ (Int.castRingHom K) v = Pressure.evalInt v [a,b,c,d,e] := by
  simp only [witnessQuartic,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
    Pressure.evalInt,Pressure.evalCoeffs,Int.coe_castRingHom]
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  ring

def normalizedWitnessQuartic (cs : List ℤ) : ℤ[X] := (witnessQuartic cs).integralNormalization

private theorem witnessQuartic_degree (cs : List ℤ) (hl : cs.getD 4 0 ≠ 0) :
    (witnessQuartic cs).natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have h (i : ℕ) (hi : i ≤ 4) : j ≠ i := by omega
    simp only [witnessQuartic,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,
      if_neg (h 4 le_rfl),if_neg (h 3 (by decide)),if_neg (h 2 (by decide)),
      if_neg (h 1 (by decide)),if_neg (h 0 (by decide)),zero_add]
  · simpa only [witnessQuartic,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,ite_true,
      if_neg (by decide : (4 : ℕ) ≠ 3),if_neg (by decide : (4 : ℕ) ≠ 2),
      if_neg (by decide : (4 : ℕ) ≠ 1),if_neg (by decide : (4 : ℕ) ≠ 0),add_zero] using hl

private theorem witnessQuartic_leadingCoeff (cs : List ℤ) (hd : (witnessQuartic cs).natDegree = 4) :
    (witnessQuartic cs).leadingCoeff = cs.getD 4 0 := by
  rw [leadingCoeff,hd]
  simp only [witnessQuartic,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,ite_true,
    if_neg (by decide : (4 : ℕ) ≠ 3),if_neg (by decide : (4 : ℕ) ≠ 2),
    if_neg (by decide : (4 : ℕ) ≠ 1),if_neg (by decide : (4 : ℕ) ≠ 0),add_zero]

theorem normalizedWitnessQuartic_monic (cs : List ℤ) (hl : cs.getD 4 0 ≠ 0) :
    (normalizedWitnessQuartic cs).Monic := by
  apply monic_integralNormalization
  exact ne_zero_of_natDegree_gt (show 0 < (witnessQuartic cs).natDegree by
    rw [witnessQuartic_degree cs hl]; decide)

theorem normalizedWitnessQuartic_root {K : Type*} [CommRing K] (cs : List ℤ)
    (c : K) (hc : (witnessQuartic cs).eval₂ (Int.castRingHom K) c = 0)
    (hl : cs.getD 4 0 ≠ 0) :
    (normalizedWitnessQuartic cs).eval₂ (Int.castRingHom K) (↑(cs.getD 4 0)*c) = 0 := by
  have hd := witnessQuartic_degree cs hl
  have hLead := witnessQuartic_leadingCoeff cs hd
  have hPos : 1 ≤ (witnessQuartic cs).natDegree := by rw [hd]; decide
  simpa only [normalizedWitnessQuartic,hLead,Int.coe_castRingHom,hc,mul_zero] using
    integralNormalization_eval₂_leadingCoeff_mul hPos (Int.castRingHom K) c

private theorem normalizedWitnessQuartic_eq (cs : List ℤ) (hl : cs.getD 4 0 ≠ 0) :
    normalizedWitnessQuartic cs =
      quartic (cs.getD 0 0*(cs.getD 4 0)^3) (cs.getD 1 0*(cs.getD 4 0)^2)
        (cs.getD 2 0*(cs.getD 4 0)) (cs.getD 3 0) := by
  have hd := witnessQuartic_degree cs hl
  have hLead := witnessQuartic_leadingCoeff cs hd
  have hp : witnessQuartic cs ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (witnessQuartic cs).natDegree by
    rw [hd]; decide)
  have hdeg : (witnessQuartic cs).degree = 4 := (degree_eq_natDegree hp).trans (congrArg Nat.cast hd)
  ext j
  rw [normalizedWitnessQuartic,integralNormalization_coeff,hd,hLead,hdeg]
  simp only [witnessQuartic,quartic,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  by_cases hj : j ≤ 4
  · interval_cases j <;> simp [hd]
  · have h (i : ℕ) (hi : i ≤ 4) : j ≠ i := by omega
    have h4 : (4 : WithBot ℕ) ≠ (j : WithBot ℕ) := by exact_mod_cast (h 4 le_rfl).symm
    simp only [ite_eq_right (h 4 le_rfl),ite_eq_right (h 3 (by decide)),
      ite_eq_right (h 2 (by decide)),ite_eq_right (h 1 (by decide)),
      ite_eq_right (h 0 (by decide)),ite_eq_right h4,zero_add,zero_mul]

private theorem normalizedWitnessQuartic_map {p : ℕ} (cs : List ℤ) (hl : cs.getD 4 0 ≠ 0) :
    (normalizedWitnessQuartic cs).map (Int.castRingHom (ZMod p)) =
      quartic (↑(cs.getD 0 0*(cs.getD 4 0)^3) : ZMod p) (↑(cs.getD 1 0*(cs.getD 4 0)^2))
        (↑(cs.getD 2 0*(cs.getD 4 0))) (↑(cs.getD 3 0)) := by
  simp [normalizedWitnessQuartic_eq cs hl,quartic]

local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private theorem chartSix_quartic_reduction :
    (normalizedWitnessQuartic chart6WitnessQuartic).map (Int.castRingHom (ZMod 37)) =
      quartic 2 22 7 12 := by
  rw [normalizedWitnessQuartic_map _ (by decide)]
  rfl

private theorem chartFour_quartic_reduction :
    (normalizedWitnessQuartic chart4WitnessQuartic).map (Int.castRingHom (ZMod 29)) =
      quartic 14 4 16 2 := by
  rw [normalizedWitnessQuartic_map _ (by decide)]
  rfl

theorem chartSix_witnessQuartic_eval₂ {K : Type*} [CommRing K] (v : K) :
    (witnessQuartic chart6WitnessQuartic).eval₂ (Int.castRingHom K) v =
      Pressure.evalInt v chart6WitnessQuartic :=
  witnessQuartic_eval₂_five _ _ _ _ _ v

theorem chartFour_witnessQuartic_eval₂ {K : Type*} [CommRing K] (v : K) :
    (witnessQuartic chart4WitnessQuartic).eval₂ (Int.castRingHom K) v =
      Pressure.evalInt v chart4WitnessQuartic :=
  witnessQuartic_eval₂_five _ _ _ _ _ v

set_option maxRecDepth 8192 in
theorem chartSix_normalizedWitnessQuartic_irreducible :
    Irreducible ((normalizedWitnessQuartic chart6WitnessQuartic).map (Int.castRingHom ℚ)) := by
  have hm := normalizedWitnessQuartic_monic chart6WitnessQuartic (by decide)
  apply (hm.irreducible_iff_irreducible_map_fraction_map).mp
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 37)) _ hm
  rw [chartSix_quartic_reduction]
  exact monic_quartic_irreducible 2 22 7 12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem chartFour_normalizedWitnessQuartic_irreducible :
    Irreducible ((normalizedWitnessQuartic chart4WitnessQuartic).map (Int.castRingHom ℚ)) := by
  have hm := normalizedWitnessQuartic_monic chart4WitnessQuartic (by decide)
  apply (hm.irreducible_iff_irreducible_map_fraction_map).mp
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 29)) _ hm
  rw [chartFour_quartic_reduction]
  exact monic_quartic_irreducible 14 4 16 2 (by decide +kernel) (by decide +kernel)

end

end GarrenBoozer.Generic
