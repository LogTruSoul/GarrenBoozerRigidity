import GarrenBoozer.Generic.ChartSevenLinearReduction
import GarrenBoozer.Generic.ChartSevenLinearCoprime73
import GarrenBoozer.Generic.QuotientCoordinateReduction
import GarrenBoozer.Generic.LinearFrequencyExtension

namespace GarrenBoozer.Generic

open GoodReductionRing Polynomial _root_.LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private abbrev red := Int.castRingHom (ZMod 73)
private abbrev L := ChartSevenLocalRing 73
private abbrev res := residue red
private abbrev ex : L →+* ℚ := chartSevenLocalExact

def chartSevenLocalMinor (j : Fin 3) : LaurentPolynomial L :=
  let P := chartSevenLocalScalars chartSevenGoodPrime73
  P.linearRows 1 1 0 1 0 * P.linearRows 1 1 1 0 j -
    P.linearRows 1 1 1 0 0 * P.linearRows 1 1 0 1 j

theorem chartSevenLocalMinor_exact (j : Fin 3) :
    AddMonoidAlgebra.mapRingHom ℤ ex (chartSevenLocalMinor j) =
      circularSignedLinearMinor (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1 j := by
  unfold chartSevenLocalMinor circularSignedLinearMinor
  simp [chartSevenLocalLinear_exact chartSevenGoodPrime73 _ _ _ _ (by simp : ex 1 = (ex 1)⁻¹)]

theorem chartSevenLocalMinor_residue (j : Fin 3) :
    AddMonoidAlgebra.mapRingHom ℤ res (chartSevenLocalMinor j) =
      circularSignedLinearMinor (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 j := by
  unfold chartSevenLocalMinor circularSignedLinearMinor
  simp [chartSevenLocalLinear_residue chartSevenGoodPrime73 chartSevenParameters_good73.2.1
    _ _ _ _ (by simp : res 1 = (res 1)⁻¹)]

private def localModulus : Polynomial L := (T 1*chartSevenLocalMinor 1).trunc

private theorem mod_map {K : Type*} [Field K] (f : L →+* K)
    (x : CircularParameters K) (y : CircularCompletion K)
    (h : AddMonoidAlgebra.mapRingHom ℤ f (chartSevenLocalMinor 1) = circularSignedLinearMinor x y 1 1) :
    localModulus.map f = circularFrequencyChartSeven x y 1 := by
  ext i
  rw [coeff_map,circularFrequencyChartSeven,clearFrequencyPole]
  change f ((T 1*chartSevenLocalMinor 1).coeff (i : ℤ)) =
    (T 1*circularSignedLinearMinor x y 1 1).coeff (i : ℤ)
  rw [← AddMonoidAlgebra.coeff_mapRingHom,map_mul,h]
  simp only [T,AddMonoidAlgebra.mapRingHom_single,map_one]

private theorem mod_residue :
    localModulus.map res =
      circularFrequencyChartSeven (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 :=
  mod_map res _ _ (chartSevenLocalMinor_residue _)

private theorem mod_exact :
    localModulus.map ex = circularFrequencyChartSeven (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1 :=
  mod_map ex _ _ (chartSevenLocalMinor_exact _)

private theorem degreeResidue : (localModulus.map res).natDegree = 7 := by
  rw [mod_residue,chartSeven_actualModulus73,natDegree_C_mul (by decide : (26 : ZMod 73) ≠ 0),
    monicModulus_natDegree]

private theorem degreeExact : (localModulus.map ex).natDegree = 7 := by
  rw [mod_exact]
  apply circularFrequencyChartSeven_natDegree <;>
    norm_num [chartSevenParameters,CircularParameters.w]

private theorem leadingResidue : res (localModulus.coeff 7) ≠ 0 := by
  rw [← coeff_map,← degreeResidue,← leadingCoeff]
  exact leadingCoeff_ne_zero.mpr (fun hz => by
    have he := degreeResidue
    rw [hz,natDegree_zero] at he
    omega)

def chartSevenLocalModulusTail : Fin 7 → L := fun j =>
  inverse red (localModulus.coeff 7) leadingResidue * localModulus.coeff j.val

private theorem modulusTail_map {K : Type*} [Field K] (f : L →+* K)
    (x : CircularParameters K) (y : CircularCompletion K)
    (h : localModulus.map f = circularFrequencyChartSeven x y 1)
    (hDeg : (localModulus.map f).natDegree = 7) :
    f ∘ chartSevenLocalModulusTail = normalizedFrequencyCoefficients (circularFrequencyChartSeven x y 1) 6 := by
  funext j
  rw [← h,normalizedFrequencyCoefficients,leadingCoeff,hDeg,coeff_map,coeff_map]
  simp [chartSevenLocalModulusTail]

theorem chartSevenLocalModulusTail_exact :
    ex ∘ chartSevenLocalModulusTail =
      normalizedFrequencyCoefficients (circularFrequencyChartSeven
        (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1) 6 :=
  modulusTail_map ex _ _ mod_exact degreeExact

theorem chartSevenLocalModulusTail_residue :
    res ∘ chartSevenLocalModulusTail = chartSevenCandidateModulusTail73 :=
  (modulusTail_map res _ _ mod_residue degreeResidue).trans chartSeven_actualModulus73_normalizedCoefficients

theorem chartSevenLocalModulusTail_zero_ne : res (chartSevenLocalModulusTail 0) ≠ 0 := by
  change (res ∘ chartSevenLocalModulusTail) 0 ≠ 0
  rw [chartSevenLocalModulusTail_residue]
  exact chartSevenCandidateModulusTail73_regular

def chartSevenExactModulusTail : Fin 7 → ℚ :=
  normalizedFrequencyCoefficients (circularFrequencyChartSeven
    (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1) 6

theorem chartSeven_exactModulusTail_zero_ne : chartSevenExactModulusTail 0 ≠ 0 := by
  change normalizedFrequencyCoefficients (circularFrequencyChartSeven
    (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1) 6 0 ≠ 0
  rw [← chartSevenLocalModulusTail_exact]
  exact exactValue_ne_zero_of_residue_ne_zero red (Int.castRingHom ℚ) Int.cast_injective
    chartSevenLocalModulusTail_zero_ne

private theorem norm_congr {K : Type*} [Field K] {a b : Fin 7 → K} {q r : LaurentPolynomial K}
    (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) (h : a = b) (hr : q = r) :
    (quotientMulMatrix a (coordinateLaurentEvaluation a ha q).coeff).det =
      (quotientMulMatrix b (coordinateLaurentEvaluation b hb r).coeff).det := by
  subst b r
  rfl

/-- Lift the actual seven-dimensional norm through the common modulus.
The two Laurent arguments are the verified specializations of a single
localized representative. -/
theorem chartSeven_coordinateNorm_lift73 (q : LaurentPolynomial L)
    (h : (quotientMulMatrix chartSevenCandidateModulusTail73
      (coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular
        (AddMonoidAlgebra.mapRingHom ℤ res q)).coeff).det ≠ 0) :
    (quotientMulMatrix chartSevenExactModulusTail (coordinateLaurentEvaluation chartSevenExactModulusTail
      chartSeven_exactModulusTail_zero_ne (AddMonoidAlgebra.mapRingHom ℤ ex q)).coeff).det ≠ 0 := by
  let qRes := AddMonoidAlgebra.mapRingHom ℤ res q
  let qExact := AddMonoidAlgebra.mapRingHom ℤ ex q
  have hr := norm_congr chartSevenLocalModulusTail_zero_ne chartSevenCandidateModulusTail73_regular
    chartSevenLocalModulusTail_residue (rfl : qRes = qRes)
  have hLift := localized_coordinateNorm_ne_zero red (Int.castRingHom ℚ) Int.cast_injective
    chartSevenLocalModulusTail q chartSevenLocalModulusTail_zero_ne (hr.symm ▸ h)
  have he : ex (chartSevenLocalModulusTail 0) ≠ 0 :=
    exactValue_ne_zero_of_residue_ne_zero red (Int.castRingHom ℚ) Int.cast_injective
      chartSevenLocalModulusTail_zero_ne
  have hDet := norm_congr he chartSeven_exactModulusTail_zero_ne
    (show ex ∘ chartSevenLocalModulusTail = chartSevenExactModulusTail from chartSevenLocalModulusTail_exact)
    (rfl : qExact = qExact)
  exact hDet ▸ hLift

private theorem linearNorm73_ne_zero :
    (quotientMulMatrix chartSevenCandidateModulusTail73
      (coordinateLaurentEvaluation chartSevenCandidateModulusTail73 chartSevenCandidateModulusTail73_regular
        (circularSignedLinearMinor (chartSevenParameters (ZMod 73)) (chartSevenCompletionCandidate _) 1 2)).coeff).det ≠ 0 := by
  let a := chartSevenCandidateModulusTail73
  let A := monicModulus a
  let g := circularSignedLinearMinor (chartSevenParameters (ZMod 73))
    (chartSevenCompletionCandidate _) 1 2
  have h₀ := chartSevenCandidateModulusTail73_regular
  let J := quotientLaurentEvaluation A (by simpa [A,a] using h₀)
  have hp := chartSeven_linearMinors_coprime73
  rw [chartSeven_actualModulus73,clearFrequencyPole,chartSeven_algebraicMinor73_cleared,
    trunc_toLaurent] at hp
  obtain ⟨u,v,huv⟩ := hp
  have he := congrArg (AdjoinRoot.mk A) huv
  change AdjoinRoot.mk A (u*(Polynomial.C 26*A)+v*chartSevenAlgebraicMinorPolynomial73) = _ at he
  rw [map_add,map_mul,map_mul,AdjoinRoot.mk_self,mul_zero,mul_zero,zero_add,map_mul,map_one] at he
  have hu : IsUnit (AdjoinRoot.mk A chartSevenAlgebraicMinorPolynomial73) :=
    IsUnit.of_mul_eq_one _ (by rwa [mul_comm])
  have hJ : J (T 1*g) = AdjoinRoot.mk A chartSevenAlgebraicMinorPolynomial73 := by
    rw [show T 1*g = chartSevenAlgebraicMinorPolynomial73.toLaurent from chartSeven_algebraicMinor73_cleared]
    exact quotientLaurentEvaluation_polynomial _ _ _
  rw [map_mul] at hJ
  have hUnit : IsUnit (J g) := isUnit_of_mul_isUnit_right (hJ ▸ hu)
  rw [quotientMulMatrix_det_eq_norm]
  change Algebra.norm (ZMod 73)
    (FrequencyQuotientCoordinates.representHom a (coordinateLaurentEvaluation a h₀ g)) ≠ 0
  rw [coordinateLaurentEvaluation_represents]
  exact isUnit_iff_ne_zero.mp (hUnit.map (Algebra.norm (ZMod 73)))

theorem chartSeven_linearNorm_rat_ne_zero :
    (quotientMulMatrix chartSevenExactModulusTail (coordinateLaurentEvaluation chartSevenExactModulusTail
      chartSeven_exactModulusTail_zero_ne
      (circularSignedLinearMinor (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1 2)).coeff).det ≠ 0 := by
  rw [← chartSevenLocalMinor_exact]
  apply chartSeven_coordinateNorm_lift73
  rw [chartSevenLocalMinor_residue]
  exact linearNorm73_ne_zero

/-- At the actual rational witness, the signed minors have no common
nonzero root after extending scalars, in particular over the complex numbers. -/
theorem chartSeven_linearMinors_no_common_frequency {K : Type*} [Field K] [CharZero K]
    (f : ℚ →+* K) (d : K) (hd : d ≠ 0)
    (h : LaurentPolynomial.eval₂ f (Units.mk0 d hd)
      (circularSignedLinearMinor (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1 1) = 0) :
    LaurentPolynomial.eval₂ f (Units.mk0 d hd)
      (circularSignedLinearMinor (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1 2) ≠ 0 := by
  let x := chartSevenParameters ℚ
  let y := chartSevenCompletionCandidate ℚ
  let a := chartSevenExactModulusTail
  let p := monicModulus a
  let g := circularSignedLinearMinor x y 1 2
  have hp₀ : p.coeff 0 ≠ 0 := by simpa only [p,monicModulus_coeff_zero] using chartSeven_exactModulusTail_zero_ne
  let q := quotientLaurentEvaluation p hp₀ g
  have hNorm := chartSeven_linearNorm_rat_ne_zero
  rw [quotientCoordinateEvaluation_det] at hNorm
  have hDegree : (circularFrequencyChartSeven x y 1).natDegree = 6+1 := by
    rw [← mod_exact]
    exact degreeExact
  have hp : p.eval₂ f d = 0 := by
    change (monicModulus (normalizedFrequencyCoefficients (circularFrequencyChartSeven x y 1) 6)).eval₂ f d = 0
    rw [monicModulus_normalizedFrequencyCoefficients _ hDegree,eval₂_mul,
      circularFrequencyChartSeven,clearFrequencyPole_eval₂ f _ (circularSignedLinearMinor_simplePole x y 1 1) d hd,
      show LaurentPolynomial.eval₂ f (Units.mk0 d hd) (circularSignedLinearMinor x y 1 1) = 0 from h,
      mul_zero,mul_zero]
  let : Module.Finite ℚ (AdjoinRoot p) := Module.Finite.of_basis (quotientPowerBasis a)
  have hn := quotient_norm_excludes_common_zero p 0 q (by simpa only [zero_add] using hNorm) f d hp (by simp)
  change AdjoinRoot.lift f d hp (quotientLaurentEvaluation p hp₀ g) ≠ 0 at hn
  rwa [quotientLaurentEvaluation_lift p hp₀ f d hd hp] at hn

end

end GarrenBoozer.Generic
