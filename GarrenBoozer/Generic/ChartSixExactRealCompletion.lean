import GarrenBoozer.Generic.ChartSixExactCurvatureResult
import GarrenBoozer.Generic.CircularCubicPivots

namespace GarrenBoozer.Generic.SixWitness

open ChartSixExactInput DiskCoefficientEvaluation FrequencyQuotientCoordinates WitnessData

private theorem modeTwo_staticRows (j : Fin 3) :
    coordinateRecurrence.rows (fun _ => 0) (fun _ => 0) 1 0 1 0 j = 0 := by
  have hInv : (coordinateRecurrence.map E).invSucc = invSucc := by
    funext n
    cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  have h : (firstJetsWithTargets coordinateRecurrence P₀ S d
      ChartSixExactCurvature.k ChartSixExactCurvature.t j).fst = 0 := by
    change (rowsWithConstants P (E x.eta) (E etaInv) (E wBase) invTwoW invSixW half
      (coordinateRecurrence.map E).invSucc D ChartSixExactCurvature.κ ChartSixExactCurvature.τ
      ChartSixExactCurvature.ν ChartSixExactCurvature.σ j).fst = 0
    rw [hInv]
    exact congrArg TrivSqZeroExt.fst (ChartSixExactCurvature.exactColumnTrace j)
  rw [firstJetsWithTargets_constant_eq coordinateRecurrence P₀ targets_eq_recurrence] at h
  have hm := coordinateRecurrence.map_rows S (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => map_zero S) (fun _ => map_zero _) 1 0 1 0 j
  simp only [map_one, map_zero] at hm
  change S (coordinateRecurrence.rows (fun _ => 0) (fun _ => 0) 1 0 1 0 j) = _ at hm
  exact congrArg (fun z : ModeTwoCoordinates => z.coeff 0) (hm.trans h)

theorem modeTwo_scalar_eval (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) (q : ℚ) :
    cosineEvaluation c hc (qScalar q) = (q : ℝ) := by
  simp [cosineEvaluation, qScalar]

theorem modeTwo_pitch_eval (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    cosineEvaluation c hc wBase = (x.map (cosineEvaluation c hc)).w := by
  rw [show x.map (cosineEvaluation c hc) = coefficients c
    (Pressure.evalInt c chart6WitnessTNumerator / (chart6WitnessTDenominator : ℝ)) from
      cosineEvaluation_parameters c hc]
  norm_num [wBase, modeTwo_scalar_eval, coefficients, CircularParameters.w]

theorem modeTwo_etaInv_eval (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    cosineEvaluation c hc etaInv = (cosineEvaluation c hc x.eta)⁻¹ := by
  change cosineEvaluation c hc etaInv = ((x.map (cosineEvaluation c hc)).eta)⁻¹
  rw [show x.map (cosineEvaluation c hc) = coefficients c
    (Pressure.evalInt c chart6WitnessTNumerator / (chart6WitnessTDenominator : ℝ)) from
      cosineEvaluation_parameters c hc]
  norm_num [etaInv, modeTwo_scalar_eval, coefficients]

/-- The constant part of the checked curvature trace gives the exact
circular completion in each real embedding. -/
theorem modeTwo_candidateCompletion (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    y.map (cosineEvaluation c hc) = solveCircularCompletion
      (coefficients c (Pressure.evalInt c chart6WitnessTNumerator / (chart6WitnessTDenominator : ℝ))) := by
  let f := cosineEvaluation c hc
  let X := coefficients c (Pressure.evalInt c chart6WitnessTNumerator / (chart6WitnessTDenominator : ℝ))
  have hX : x.map f = X := cosineEvaluation_parameters c hc
  have hRegular : X.Regular := by
    norm_num [X, coefficients, CircularParameters.Regular]
  apply (circularConstantRows_eq_zero_iff X hRegular _).mp
  funext j
  have hmap := coordinateRecurrence.map_rows f (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => map_zero f) (fun _ => map_zero _) 1 0 1 0 j
  simp only [modeTwo_staticRows, map_zero, map_one] at hmap
  have hspec := CircularRecurrenceScalars.fromRing_specializes x y f (RingHom.id ℝ)
    wBase wInv etaInv (qScalar (1/2)) (qScalar (1/3)) (modeTwo_pitch_eval c hc)
    (by norm_num [f, wInv, wBase, modeTwo_scalar_eval]) (modeTwo_etaInv_eval c hc)
    (by norm_num [f, modeTwo_scalar_eval]) (by norm_num [f, modeTwo_scalar_eval])
    (fun _ => 0) (fun _ => 0) 1 0 1 0
  simp only [RingHom.id_comp, hX] at hspec
  exact (congrFun hspec j).symm.trans hmap.symm

end GarrenBoozer.Generic.SixWitness

#print axioms GarrenBoozer.Generic.SixWitness.modeTwo_candidateCompletion
