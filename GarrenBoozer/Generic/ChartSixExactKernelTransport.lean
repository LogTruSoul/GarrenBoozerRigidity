import GarrenBoozer.Generic.ChartSixExactRealCompletion
import GarrenBoozer.Generic.ChartSixModeTwoElimination

namespace GarrenBoozer.Generic.SixWitness

open ChartSixExactInput DiskCoefficientEvaluation FrequencyQuotientCoordinates Polynomial WitnessData

noncomputable section

private theorem modeTwoEvaluation_scalar (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0)
    (q : CosineCoordinates) :
    modeTwoEvaluation c hc (S q) = Complex.ofRealHom (cosineEvaluation c hc q) := by
  simp only [S, modeTwoEvaluation, evaluateAtRoot_scalar, RingHom.comp_apply]

private theorem modeTwo_candidateFirstColumn (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0)
    (k t : CosineCoordinates) (j : Fin 3) :
    let X := coefficients c (modeTwoParameter c)
    let d₀ := Units.mk0 ((2 : ℂ)*Complex.I) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    modeTwoEvaluation c hc (coordinateRecurrence.firstAtUnit S d k t j) =
      circularLinearCoefficientRows X (solveCircularCompletion X) Complex.ofRealHom d₀ 1
        (cosineEvaluation c hc k) (cosineEvaluation c hc t) j := by
  intro X d₀
  let f := cosineEvaluation c hc
  let g := modeTwoEvaluation c hc
  have hS : g.comp S = Complex.ofRealHom.comp f := by
    apply RingHom.ext
    intro q
    exact modeTwoEvaluation_scalar c hc q
  have hD : Units.map g.toMonoidHom d = d₀ := by
    apply Units.ext
    exact modeTwoEvaluation_frequency c hc
  have hX : x.map f = X := cosineEvaluation_parameters c hc
  have hY : y.map f = solveCircularCompletion X := modeTwo_candidateCompletion c hc
  calc
    _ = coordinateRecurrence.firstAtUnit (g.comp S) (Units.map g.toMonoidHom d) k t j :=
      CircularRecurrenceScalars.firstAtUnit_map coordinateRecurrence S d k t j g
    _ = coordinateRecurrence.firstAtUnit (Complex.ofRealHom.comp f) d₀ k t j :=
      congrArg₂ (fun F u => coordinateRecurrence.firstAtUnit F u k t j) hS hD
    _ = circularLinearCoefficientRows (x.map f) (y.map f) Complex.ofRealHom d₀ 1 (f k) (f t) j := by
      exact CircularRecurrenceScalars.fromRing_firstAtUnit x y f Complex.ofRealHom
        wBase wInv etaInv (qScalar (1/2)) (qScalar (1/3)) (modeTwo_pitch_eval c hc)
        (by norm_num [f, wInv, wBase, modeTwo_scalar_eval]) (modeTwo_etaInv_eval c hc)
        (by norm_num [f, modeTwo_scalar_eval]) (by norm_num [f, modeTwo_scalar_eval]) d₀ k t j
    _ = _ := congrArg₂ (fun X Y => circularLinearCoefficientRows X Y Complex.ofRealHom d₀ 1 (f k) (f t) j) hX hY

private theorem curvatureCoordinate_eval (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0)
    (j : Fin 3) : cosineEvaluation c hc (curvatureResponse j) =
      modeTwoCurvatureModel c (modeTwoParameter c) j := by
  fin_cases j <;>
    norm_num [cosineEvaluation, curvatureResponse, evaluateAtRoot_coordinates, lowPolynomial,
      Fin.sum_univ_succ, modeTwoCurvatureModel, modeTwoParameter, Pressure.evalInt, Pressure.evalCoeffs,
      chart6WitnessTNumerator, chart6WitnessTDenominator] <;> ring

private theorem torsionCoordinate_eval (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0)
    (j : Fin 3) : cosineEvaluation c hc (torsionResponse j) =
      modeTwoTorsionModel c (modeTwoParameter c) j := by
  fin_cases j <;>
    norm_num [cosineEvaluation, torsionResponse, evaluateAtRoot_coordinates, lowPolynomial,
      Fin.sum_univ_succ, modeTwoTorsionModel, modeTwoParameter, Pressure.evalInt, Pressure.evalCoeffs,
      chart6WitnessTNumerator, chart6WitnessTDenominator] <;> ring

theorem modeTwo_kernel_of_checked_torsion (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0)
    (hT : ∀ j, coordinateRecurrence.firstAtUnit S d 0 1 j = S (torsionResponse j)) :
    let X := coefficients c (modeTwoParameter c)
    ∃ k τ : ℂ, (k ≠ 0 ∨ τ ≠ 0) ∧ CircularFirstModeRows X (solveCircularCompletion X) 2 (by decide) k τ := by
  apply modeTwo_kernel_of_verified_columns c hc
  · intro X d₀ j
    let f := cosineEvaluation c hc
    let g := modeTwoEvaluation c hc
    have hk : f ChartSixExactCurvature.k = 1 := map_one f
    have ht : f ChartSixExactCurvature.t = 0 := map_zero f
    calc
      _ = circularLinearCoefficientRows X (solveCircularCompletion X) Complex.ofRealHom d₀ 1 1 0 j :=
        circularLinearFrequencyRows_eval₂_coefficients X (solveCircularCompletion X) Complex.ofRealHom d₀ 1 1 0 j
      _ = circularLinearCoefficientRows X (solveCircularCompletion X) Complex.ofRealHom d₀ 1
          (f ChartSixExactCurvature.k) (f ChartSixExactCurvature.t) j :=
        congrArg₂ (fun k t => circularLinearCoefficientRows X (solveCircularCompletion X)
          Complex.ofRealHom d₀ 1 k t j) hk.symm ht.symm
      _ = g (coordinateRecurrence.firstAtUnit S d ChartSixExactCurvature.k ChartSixExactCurvature.t j) :=
        (modeTwo_candidateFirstColumn c hc ChartSixExactCurvature.k ChartSixExactCurvature.t j).symm
      _ = g (S (curvatureResponse j)) := congrArg g (ChartSixExactCurvature.exactColumn j)
      _ = Complex.ofRealHom (f (curvatureResponse j)) := modeTwoEvaluation_scalar c hc _
      _ = _ := congrArg Complex.ofRealHom (curvatureCoordinate_eval c hc j)
  · intro X d₀ j
    let f := cosineEvaluation c hc
    let g := modeTwoEvaluation c hc
    calc
      _ = circularLinearCoefficientRows X (solveCircularCompletion X) Complex.ofRealHom d₀ 1 0 1 j :=
        circularLinearFrequencyRows_eval₂_coefficients X (solveCircularCompletion X) Complex.ofRealHom d₀ 1 0 1 j
      _ = circularLinearCoefficientRows X (solveCircularCompletion X) Complex.ofRealHom d₀ 1 (f 0) (f 1) j :=
        congrArg₂ (fun k t => circularLinearCoefficientRows X (solveCircularCompletion X)
          Complex.ofRealHom d₀ 1 k t j) (map_zero f).symm (map_one f).symm
      _ = g (coordinateRecurrence.firstAtUnit S d 0 1 j) := (modeTwo_candidateFirstColumn c hc 0 1 j).symm
      _ = g (S (torsionResponse j)) := congrArg g (hT j)
      _ = Complex.ofRealHom (f (torsionResponse j)) := modeTwoEvaluation_scalar c hc _
      _ = _ := congrArg Complex.ofRealHom (torsionCoordinate_eval c hc j)

end

end GarrenBoozer.Generic.SixWitness
#print axioms GarrenBoozer.Generic.SixWitness.modeTwo_kernel_of_checked_torsion
