import GarrenBoozer.Generic.CircularChartOpen
import GarrenBoozer.Generic.QuotientCoordinateReduction

namespace GarrenBoozer.Generic

open Polynomial GoodReductionRing

noncomputable section

def polynomialCoordinateNorm {K : Type*} [Field K] (p : K[X]) (n : ℕ)
    (h₀ : p.coeff 0 ≠ 0) (q : LaurentPolynomial K) : K :=
  let a := normalizedFrequencyCoefficients p n
  (quotientMulMatrix a (coordinateLaurentEvaluation a (normalizedFrequencyCoefficients_zero_ne _ h₀) q).coeff).det

theorem polynomialCoordinateNorm_congr {K : Type*} [Field K]
    {p p' : K[X]} {q q' : LaurentPolynomial K} (n : ℕ)
    (h₀ : p.coeff 0 ≠ 0) (h₁ : p'.coeff 0 ≠ 0) (hp : p = p') (hq : q = q') :
    polynomialCoordinateNorm p n h₀ q = polynomialCoordinateNorm p' n h₁ q' := by
  subst p' q'
  rfl

theorem normalizedFrequencyCoefficients_C_mul_monicModulus {K : Type*} [Field K] {n : ℕ}
    (a : Fin (n+1) → K) {c : K} (hc : c ≠ 0) :
    normalizedFrequencyCoefficients (C c*monicModulus a) n = a := by
  funext i
  rw [normalizedFrequencyCoefficients,leadingCoeff_mul,leadingCoeff_C,
    (monicModulus_monic a).leadingCoeff,mul_one,coeff_C_mul,← mul_assoc,inv_mul_cancel₀ hc,one_mul,
    monicModulus,coeff_add,coeff_X_pow,if_neg (Nat.ne_of_lt i.isLt),zero_add,coeff_lowPolynomial]

theorem localized_residue_natDegree_le_exact
    {A K F : Type*} [CommRing A] [Field K] [Field F]
    (red : A →+* F) (f : A →+* K) (hf : Function.Injective f)
    (p : Polynomial (GoodReductionRing red)) :
    (p.map (residue red)).natDegree ≤ (p.map (exactValue red f hf)).natDegree := by
  rw [natDegree_map_eq_of_injective (exactValue_injective red f hf)]
  exact natDegree_map_le

private def localNormalizedCoefficients {A F : Type*} [CommRing A] [Field F]
    (red : A →+* F) (p : (GoodReductionRing red)[X]) (n : ℕ)
    (htop : residue red (p.coeff (n+1)) ≠ 0) : Fin (n+1) → GoodReductionRing red :=
  fun i => inverse red (p.coeff (n+1)) htop * p.coeff i.val

private theorem localNormalizedCoefficients_map {A F K : Type*} [CommRing A] [Field F] [Field K]
    (red : A →+* F) (f : GoodReductionRing red →+* K) (p : (GoodReductionRing red)[X]) (n : ℕ)
    (htop : residue red (p.coeff (n+1)) ≠ 0) (hdeg : (p.map f).natDegree = n+1) :
    f ∘ localNormalizedCoefficients red p n htop = normalizedFrequencyCoefficients (p.map f) n := by
  funext i
  rw [normalizedFrequencyCoefficients,leadingCoeff,hdeg,coeff_map,coeff_map]
  change f (inverse red (p.coeff (n+1)) htop * p.coeff i.val) = _
  rw [map_mul,map_inverse]

private theorem coordinateDet_congr {K : Type*} [Field K] {n : ℕ} {a b : Fin (n+1) → K}
    (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) (h : a = b) (q : LaurentPolynomial K) :
    (quotientMulMatrix a (coordinateLaurentEvaluation a ha q).coeff).det =
      (quotientMulMatrix b (coordinateLaurentEvaluation b hb q).coeff).det := by
  subst b
  rfl

theorem polynomialCoordinateNorm_C_mul_monicModulus {K : Type*} [Field K] {n : ℕ}
    (a : Fin (n+1) → K) {c : K} (hc : c ≠ 0) (ha : a 0 ≠ 0)
    (h₀ : (C c*monicModulus a).coeff 0 ≠ 0) (q : LaurentPolynomial K) :
    polynomialCoordinateNorm (C c*monicModulus a) n h₀ q =
      (quotientMulMatrix a (coordinateLaurentEvaluation a ha q).coeff).det :=
  coordinateDet_congr (normalizedFrequencyCoefficients_zero_ne _ h₀) ha
    (normalizedFrequencyCoefficients_C_mul_monicModulus a hc) q

/-- Lift a multiplication norm when the polynomial and Laurent representative
both come from a common good-reduction ring. The leading coefficient is inverted
only after checking that it survives reduction. -/
theorem localized_polynomialCoordinateNorm_ne_zero
    {A K F : Type*} [CommRing A] [Field K] [Field F]
    (red : A →+* F) (exact : A →+* K) (he : Function.Injective exact)
    (p : Polynomial (GoodReductionRing red)) (q : LaurentPolynomial (GoodReductionRing red)) (n : ℕ)
    (hres : (p.map (residue red)).natDegree = n+1)
    (hdeg : (p.map (exactValue red exact he)).natDegree ≤ n+1)
    (h₀ : (p.map (residue red)).coeff 0 ≠ 0)
    (hN : polynomialCoordinateNorm (p.map (residue red)) n h₀
      (AddMonoidAlgebra.mapRingHom ℤ (residue red) q) ≠ 0) :
    ∃ h₁ : (p.map (exactValue red exact he)).coeff 0 ≠ 0,
      (p.map (exactValue red exact he)).natDegree = n+1 ∧
      polynomialCoordinateNorm (p.map (exactValue red exact he)) n h₁
        (AddMonoidAlgebra.mapRingHom ℤ (exactValue red exact he) q) ≠ 0 := by
  let r := residue red
  let e := exactValue red exact he
  have htop : r (p.coeff (n+1)) ≠ 0 := by
    rw [← coeff_map,← hres,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (fun hz => by rw [hz,natDegree_zero] at hres; omega)
  have htopExact : (p.map e).coeff (n+1) ≠ 0 := by
    rw [coeff_map]
    exact exactValue_ne_zero_of_residue_ne_zero red exact he htop
  have h₁ : (p.map e).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact exactValue_ne_zero_of_residue_ne_zero red exact he (by rwa [coeff_map] at h₀)
  have hdegExact := natDegree_eq_of_le_of_coeff_ne_zero hdeg htopExact
  let a := localNormalizedCoefficients red p n htop
  have haRes : r ∘ a = normalizedFrequencyCoefficients (p.map r) n :=
    localNormalizedCoefficients_map red r p n htop hres
  have haExact : e ∘ a = normalizedFrequencyCoefficients (p.map e) n :=
    localNormalizedCoefficients_map red e p n htop hdegExact
  have hr₀ : r (a 0) ≠ 0 := by
    change (r ∘ a) 0 ≠ 0
    rw [haRes]
    exact normalizedFrequencyCoefficients_zero_ne _ h₀
  have hRed := coordinateDet_congr hr₀ (normalizedFrequencyCoefficients_zero_ne _ h₀) haRes
    (AddMonoidAlgebra.mapRingHom ℤ r q)
  have hLift := localized_coordinateNorm_ne_zero red exact he a q hr₀
    (fun hz => hN (hRed.symm.trans hz))
  have hExact := coordinateDet_congr (exactValue_ne_zero_of_residue_ne_zero red exact he hr₀)
    (normalizedFrequencyCoefficients_zero_ne _ h₁) haExact
    (AddMonoidAlgebra.mapRingHom ℤ e q)
  exact ⟨h₁,hdegExact,fun hz => hLift (hExact.trans hz)⟩

theorem CircularFrequencyChart.valid_of_localizedNorm
    {A K F : Type*} [CommRing A] [Field K] [CharZero K] [Field F]
    (chart : CircularFrequencyChart) (x : CircularParameters K) (hx : x.Regular)
    (red : A →+* F) (exact : A →+* K) (he : Function.Injective exact)
    (p : Polynomial (GoodReductionRing red)) (q : LaurentPolynomial (GoodReductionRing red))
    (hp : p.map (exactValue red exact he) = chart.modulus x (solveCircularCompletion x) 1)
    (hq : AddMonoidAlgebra.mapRingHom ℤ (exactValue red exact he) q =
      chart.secondMember x (solveCircularCompletion x) 1+
        circularCanonicalObstructionRaw x (solveCircularCompletion x))
    (hres : (p.map (residue red)).natDegree = chart.degreeIndex+1)
    (h₀ : (p.map (residue red)).coeff 0 ≠ 0)
    (hN : polynomialCoordinateNorm (p.map (residue red)) chart.degreeIndex h₀
      (AddMonoidAlgebra.mapRingHom ℤ (residue red) q) ≠ 0) : chart.Valid x := by
  have hBound := chart.modulus_natDegree_le x (solveCircularCompletion x) hx
  obtain ⟨h₁,hdeg,hLift⟩ := localized_polynomialCoordinateNorm_ne_zero red exact he p q
    chart.degreeIndex hres (by rw [hp]; exact hBound) h₀ hN
  have h₁' : (chart.modulus x (solveCircularCompletion x) 1).coeff 0 ≠ 0 := by rwa [← hp]
  refine ⟨hx,h₁',by rwa [← hp],?_⟩
  rw [← CircularFrequencyChart.canonicalCoordinateDetRaw_eq _ _ _ hx]
  exact fun hz => hLift ((polynomialCoordinateNorm_congr chart.degreeIndex h₁ h₁' hp hq).trans hz)

theorem CircularFrequencyChart.valid_of_residue_monicNorm
    {A K F : Type*} [CommRing A] [Field K] [CharZero K] [Field F]
    (chart : CircularFrequencyChart) (x : CircularParameters K) (hx : x.Regular)
    (red : A →+* F) (exact : A →+* K) (he : Function.Injective exact)
    (p : Polynomial (GoodReductionRing red)) (q : LaurentPolynomial (GoodReductionRing red))
    (hp : p.map (exactValue red exact he) = chart.modulus x (solveCircularCompletion x) 1)
    (hq : AddMonoidAlgebra.mapRingHom ℤ (exactValue red exact he) q =
      chart.secondMember x (solveCircularCompletion x) 1+
        circularCanonicalObstructionRaw x (solveCircularCompletion x))
    (a : Fin (chart.degreeIndex+1) → F) {c : F} (hc : c ≠ 0) (ha : a 0 ≠ 0)
    (hmod : p.map (residue red) = C c*monicModulus a)
    (hN : (quotientMulMatrix a (coordinateLaurentEvaluation a ha
      (AddMonoidAlgebra.mapRingHom ℤ (residue red) q)).coeff).det ≠ 0) : chart.Valid x := by
  have h0 : (C c*monicModulus a).coeff 0 ≠ 0 := by
    rw [coeff_C_mul,monicModulus_coeff_zero]
    exact mul_ne_zero hc ha
  have hr : (p.map (residue red)).coeff 0 ≠ 0 := by rwa [hmod]
  refine chart.valid_of_localizedNorm x hx red exact he p q hp hq ?_ hr ?_
  · rw [hmod,natDegree_C_mul hc,monicModulus_natDegree]
  · let q' := AddMonoidAlgebra.mapRingHom ℤ (residue red) q
    rw [polynomialCoordinateNorm_congr chart.degreeIndex hr h0 hmod (rfl : q' = q'),
      polynomialCoordinateNorm_C_mul_monicModulus a hc ha h0]
    exact hN

end

end GarrenBoozer.Generic
