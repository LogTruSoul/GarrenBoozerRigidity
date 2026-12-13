import GarrenBoozer.Generic.ChartSevenModulus113
import GarrenBoozer.Generic.ChartSevenObstruction113
import GarrenBoozer.Generic.ChartSevenLocalizedObstruction
import GarrenBoozer.Generic.ChartSevenStaticCompletion
import GarrenBoozer.Generic.PolynomialNormReduction
import GarrenBoozer.Generic.FiniteFieldWitnesses

namespace GarrenBoozer.Generic

open GoodReductionRing Polynomial LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev F := ZMod 113
private abbrev x := chartSevenParameters F
private abbrev y := chartSevenCompletionCandidate F
private abbrev Φ := CircularFrequencyChart.seven.modulus x y 1
private abbrev Ψ := circularSignedLinearMinor x y 1 2+circularCanonicalObstructionRaw x y

theorem chartSeven_actualConstant113 : Φ.coeff 0 = 74 := by
  have h := congrArg (fun p : Polynomial F => p.coeff 0) chartSeven_actualModulus113
  change Φ.coeff 0 = (Polynomial.C (41 : F)*monicModulus chartSevenCandidateModulusTail113).coeff 0 at h
  rw [coeff_C_mul,monicModulus_coeff_zero] at h
  exact h.trans (by decide +kernel)

theorem chartSeven_actualModulus113_regular : Φ.coeff 0 ≠ 0 := by
  rw [chartSeven_actualConstant113]
  decide

private theorem norm113 :
    (quotientMulMatrix chartSevenCandidateModulusTail113
      (coordinateLaurentEvaluation chartSevenCandidateModulusTail113 chartSevenCandidateModulusTail113_regular
        Ψ).coeff).det = 69 := by
  have hsum : (⟨![35,48,98,108,86,83,12]⟩+⟨![110,43,17,38,63,50,57]⟩ :
      FrequencyQuotientCoordinates chartSevenCandidateModulusTail113).coeff = ![32,91,2,33,36,20,69] := by
    funext i
    fin_cases i <;> decide +kernel
  rw [show Ψ = _ from rfl,map_add,chartSeven_algebraicMinor113_coordinates,
    ChartSevenModulus113.chartSeven_obstruction113_coordinates,hsum]
  exact quotient_norm_7_113

theorem chartSeven_actualCoordinateDet113 :
    CircularFrequencyChart.seven.canonicalCoordinateDetRaw x y 6 chartSeven_actualModulus113_regular = 69 := by
  have hp : Φ = Polynomial.C 41*monicModulus chartSevenCandidateModulusTail113 := chartSeven_actualModulus113
  have h₀ : (Polynomial.C (41 : F)*monicModulus chartSevenCandidateModulusTail113).coeff 0 ≠ 0 := by
    rw [← hp]
    exact chartSeven_actualModulus113_regular
  calc
    _ = polynomialCoordinateNorm Φ 6 chartSeven_actualModulus113_regular Ψ := rfl
    _ = polynomialCoordinateNorm (Polynomial.C 41*monicModulus chartSevenCandidateModulusTail113) 6 h₀ Ψ :=
      polynomialCoordinateNorm_congr 6 _ _ hp rfl
    _ = _ := (polynomialCoordinateNorm_C_mul_monicModulus _ (by decide : (41 : F) ≠ 0)
      chartSevenCandidateModulusTail113_regular h₀ Ψ).trans norm113

private abbrev red := Int.castRingHom F
private abbrev L := ChartSevenLocalRing 113
private abbrev ex : L →+* ℚ := chartSevenLocalExact
private abbrev res := residue red

private def localMinor (j : Fin 3) : LaurentPolynomial L :=
  let P := chartSevenLocalScalars chartSevenGoodPrime113
  P.linearRows 1 1 0 1 0 * P.linearRows 1 1 1 0 j -
    P.linearRows 1 1 1 0 0 * P.linearRows 1 1 0 1 j

private theorem minor_exact (j : Fin 3) :
    AddMonoidAlgebra.mapRingHom ℤ ex (localMinor j) =
      circularSignedLinearMinor (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) 1 j := by
  unfold localMinor circularSignedLinearMinor
  simp [chartSevenLocalLinear_exact chartSevenGoodPrime113 _ _ _ _ (by simp : ex 1 = (ex 1)⁻¹)]

private theorem minor_residue (j : Fin 3) :
    AddMonoidAlgebra.mapRingHom ℤ res (localMinor j) = circularSignedLinearMinor x y 1 j := by
  unfold localMinor circularSignedLinearMinor
  simp [chartSevenLocalLinear_residue chartSevenGoodPrime113 chartSevenParameters_good113.2.1
    _ _ _ _ (by simp : res 1 = (res 1)⁻¹)]

private def localModulus : L[X] := (T 1*localMinor 1).trunc

private theorem modulus_map {K : Type*} [Field K] (f : L →+* K)
    (x' : CircularParameters K) (y' : CircularCompletion K)
    (h : AddMonoidAlgebra.mapRingHom ℤ f (localMinor 1) = circularSignedLinearMinor x' y' 1 1) :
    localModulus.map f = circularFrequencyChartSeven x' y' 1 := by
  ext i
  rw [coeff_map,circularFrequencyChartSeven,clearFrequencyPole]
  change f ((T 1*localMinor 1).coeff (i : ℤ)) =
    (T 1*circularSignedLinearMinor x' y' 1 1).coeff (i : ℤ)
  rw [← AddMonoidAlgebra.coeff_mapRingHom,map_mul,h]
  simp only [T,AddMonoidAlgebra.mapRingHom_single,map_one]

theorem chartSeven_rational_valid_of_residue113 : CircularFrequencyChart.seven.Valid (chartSevenParameters ℚ) := by
  let q := localMinor 2+(chartSevenLocalScalars chartSevenGoodPrime113).canonicalDet
  have he : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hc := chartSevenCompletionCandidate_correct
  refine CircularFrequencyChart.seven.valid_of_residue_monicNorm (chartSevenParameters ℚ)
    chartSevenParameters_regular red (Int.castRingHom ℚ) he localModulus q ?_ ?_
    chartSevenCandidateModulusTail113 (c := 41) (by decide) chartSevenCandidateModulusTail113_regular ?_ ?_
  · rw [← hc]
    exact modulus_map ex _ _ (minor_exact 1)
  · rw [← hc]
    change AddMonoidAlgebra.mapRingHom ℤ ex (localMinor 2+(chartSevenLocalScalars chartSevenGoodPrime113).canonicalDet) = _
    rw [map_add,minor_exact,chartSevenLocalObstruction_exact] <;> rfl
  · exact (modulus_map res _ _ (minor_residue 1)).trans chartSeven_actualModulus113
  · have hq : AddMonoidAlgebra.mapRingHom ℤ res q = Ψ := by
      dsimp only [q]
      rw [map_add,minor_residue,chartSevenLocalObstruction_residue _ chartSevenParameters_good113.2.1]
    rw [hq]
    change (quotientMulMatrix (n := 6) chartSevenCandidateModulusTail113
      (coordinateLaurentEvaluation chartSevenCandidateModulusTail113 chartSevenCandidateModulusTail113_regular
        Ψ).coeff).det ≠ 0
    rw [norm113]
    decide

end

end GarrenBoozer.Generic

#print axioms GarrenBoozer.Generic.chartSeven_actualCoordinateDet113
#print axioms GarrenBoozer.Generic.chartSeven_rational_valid_of_residue113
