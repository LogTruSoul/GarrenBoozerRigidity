import GarrenBoozer.Generic.LinearChartQuotient

/-! A power-basis determinant for each actual generic frequency chart. -/

namespace GarrenBoozer.Generic

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def normalizedFrequencyCoefficients (p : Polynomial K) (n : ℕ) : Fin (n+1) → K :=
  fun i => p.leadingCoeff⁻¹*p.coeff i.val

theorem monicModulus_normalizedFrequencyCoefficients (p : Polynomial K) {n : ℕ}
    (h : p.natDegree=n+1) : monicModulus (normalizedFrequencyCoefficients p n)=C p.leadingCoeff⁻¹*p := by
  let a := normalizedFrequencyCoefficients p n
  have hp : p ≠ 0 := by intro hz; rw [hz,natDegree_zero] at h; omega
  ext j
  rw [show monicModulus (normalizedFrequencyCoefficients p n)=X^(n+1)+lowPolynomial a from rfl,
    coeff_add,coeff_X_pow,coeff_C_mul]
  by_cases hj : j < n+1
  · let i : Fin (n+1) := ⟨j,hj⟩
    have hp' : j ≠ n+1 := by omega
    rw [ite_eq_right hp',zero_add,show (lowPolynomial a).coeff j=a i from coeff_lowPolynomial a i]
    rfl
  have hcoeff : (lowPolynomial a).coeff j=0 := by
    have hlow := degree_lowPolynomial_lt a
    rw [degree_lt_iff_coeff_zero] at hlow
    exact hlow j (Nat.le_of_not_gt hj)
  rw [hcoeff,add_zero]
  by_cases hj' : j=n+1
  · subst j
    rw [ite_eq_left rfl,← h,← leadingCoeff,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)]
  · rw [ite_eq_right hj',coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j),mul_zero]

theorem normalizedFrequencyCoefficients_zero_ne (p : Polynomial K) {n : ℕ}
    (h₀ : p.coeff 0 ≠ 0) : normalizedFrequencyCoefficients p n 0 ≠ 0 := by
  have hp : p ≠ 0 := by intro hp; exact h₀ (by rw [hp,coeff_zero])
  exact mul_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.mpr hp)) h₀

theorem quotientCoordinateEvaluation_det (a : Fin (n+1) → K) (h₀ : a 0 ≠ 0)
    (q : LaurentPolynomial K) :
    (quotientMulMatrix a (coordinateLaurentEvaluation a h₀ q).coeff).det =
      (mulEnd (K:=K) (quotientLaurentEvaluation (monicModulus a) (by simpa using h₀) q)).det := by
  rw [quotientMulMatrix_det_eq_norm]
  change Algebra.norm K (FrequencyQuotientCoordinates.representHom a (coordinateLaurentEvaluation a h₀ q)) = _
  rw [coordinateLaurentEvaluation_represents a h₀ q,Algebra.norm_apply]
  congr 1

def CircularFrequencyChart.canonicalCoordinateDetRaw (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (n : ℕ)
    (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0) : K :=
  let a := normalizedFrequencyCoefficients (chart.modulus x y 1) n
  let f := chart.secondMember x y 1+circularCanonicalObstructionRaw x y
  (quotientMulMatrix a (coordinateLaurentEvaluation a (normalizedFrequencyCoefficients_zero_ne _ h₀) f).coeff).det

variable [CharZero K]

def CircularFrequencyChart.canonicalCoordinateDet (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (hx : x.Regular) (n : ℕ)
    (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0) : K :=
  let a := normalizedFrequencyCoefficients (chart.modulus x y 1) n
  let f := chart.secondMember x y 1+circularCanonicalObstruction x y hx
  (quotientMulMatrix a (coordinateLaurentEvaluation a (normalizedFrequencyCoefficients_zero_ne _ h₀) f).coeff).det

theorem CircularFrequencyChart.canonicalCoordinateDetRaw_eq (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (hx : x.Regular) (n : ℕ)
    (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0) :
    chart.canonicalCoordinateDetRaw x y n h₀=chart.canonicalCoordinateDet x y hx n h₀ := by
  unfold canonicalCoordinateDetRaw canonicalCoordinateDet
  rw [circularCanonicalObstructionRaw_eq x y hx]

/-- A certified multiplication determinant in the selected dimension
excludes the canonical obstruction polynomial's zero at a linear resonance. -/
theorem CircularFrequencyChart.canonicalCoordinateDet_excludes (chart : CircularFrequencyChart)
    (x : CircularParameters K) (y : CircularCompletion K) (hx : x.Regular) (n : ℕ)
    (hDegree : (chart.modulus x y 1).natDegree=n+1) (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0)
    (hn : chart.canonicalCoordinateDet x y hx n h₀ ≠ 0) (d : K) (hd : d ≠ 0)
    (hpos : ∀ j : Fin 3, LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd)
      (circularSignedLinearMinor x y 1 j)=0)
    (hneg : ∀ j : Fin 3, LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 (-d) (neg_ne_zero.mpr hd))
      (circularSignedLinearMinor x y 1 j)=0) :
    LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 d hd) (circularCanonicalObstruction x y hx) ≠ 0 := by
  let a := normalizedFrequencyCoefficients (chart.modulus x y 1) n
  let p := monicModulus a
  let f := chart.secondMember x y 1
  let q := circularCanonicalObstruction x y hx
  have ha₀ : a 0 ≠ 0 := normalizedFrequencyCoefficients_zero_ne _ h₀
  have hp₀ : p.coeff 0 ≠ 0 := by rwa [show p=monicModulus a from rfl,monicModulus_coeff_zero]
  let V := quotientLaurentEvaluation p hp₀
  have hNorm : (mulEnd (K:=K) (V f+V q)).det ≠ 0 := by
    change (quotientMulMatrix a (coordinateLaurentEvaluation a ha₀ (f+q)).coeff).det ≠ 0 at hn
    rw [quotientCoordinateEvaluation_det a ha₀] at hn
    simpa only [map_add] using hn
  let : Module.Finite K (AdjoinRoot p) := Module.Finite.of_basis (quotientPowerBasis a)
  obtain ⟨hpm,hfm⟩ := chart.linear_vanishes x y 1 d hd hpos hneg
  have hp : p.eval₂ (RingHom.id K) d=0 := by
    rw [eval₂_id,show p=monicModulus a from rfl,monicModulus_normalizedFrequencyCoefficients _ hDegree,eval_mul,hpm,mul_zero]
  have hf : AdjoinRoot.lift (RingHom.id K) d hp (V f)=0 := by
    change AdjoinRoot.lift (RingHom.id K) d hp (quotientLaurentEvaluation p hp₀ f)=0
    rwa [quotientLaurentEvaluation_lift p hp₀ _ d hd hp]
  have hq := quotient_norm_excludes_common_zero p (V f) (V q) hNorm (RingHom.id K) d hp hf
  change AdjoinRoot.lift (RingHom.id K) d hp (quotientLaurentEvaluation p hp₀ q) ≠ 0 at hq
  rwa [quotientLaurentEvaluation_lift p hp₀ _ d hd hp] at hq

end

end GarrenBoozer.Generic
