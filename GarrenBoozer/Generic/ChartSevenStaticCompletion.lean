import GarrenBoozer.Generic.ChartSevenStaticData
import GarrenBoozer.Generic.StaticCircularRecovery
import Mathlib.Algebra.MvPolynomial.Funext

namespace GarrenBoozer.Generic

open NearAxis ChartSevenStaticData MvPolynomial Matrix

noncomputable section

private def chartSevenShape : DiskJetData ℚ := ⟨![chartSevenX,chartSevenY,chartSevenZ],0⟩
private def chartSevenTargets : CircularTargets ℚ :=
  circularTargets (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ) (RingHom.id ℚ)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem chartSeven_covariantU_check :
    chartSevenShape.rawCovariant 1 1 0 chartSevenTargets.pitch chartSevenTargets.covariantU 0 = chartSevenRawA := by
  apply MvPolynomial.funext
  intro f
  norm_num [chartSevenShape,chartSevenX,chartSevenY,chartSevenZ,chartSevenRawA,chartSevenTargets,
    circularTargets,chartSevenParameters,chartSevenCompletionCandidate,CircularParameters.w,
    pressureBetaParticular,DiskJetData.rawCovariant,DiskJetData.partial,DiskJetData.fieldLine,
    DiskJetData.fieldLineChange,DiskJetData.toroidalChange,dotProduct,Fin.sum_univ_three,
    qTerm,uPoly,vPoly,pderiv_mul,pderiv_X,pow_succ]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem chartSeven_covariantV_check :
    chartSevenShape.rawCovariant 1 1 0 chartSevenTargets.pitch chartSevenTargets.covariantV 1 = chartSevenRawC := by
  apply MvPolynomial.funext
  intro f
  norm_num [chartSevenShape,chartSevenX,chartSevenY,chartSevenZ,chartSevenRawC,chartSevenTargets,
    circularTargets,chartSevenParameters,chartSevenCompletionCandidate,CircularParameters.w,
    pressureBetaParticular,DiskJetData.rawCovariant,DiskJetData.partial,DiskJetData.fieldLine,
    DiskJetData.fieldLineChange,DiskJetData.toroidalChange,dotProduct,Fin.sum_univ_three,
    qTerm,uPoly,vPoly,pderiv_mul,pderiv_X,pow_succ]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem chartSeven_metric_check :
    chartSevenShape.rawMetric 1 1 0 chartSevenTargets.pitch chartSevenTargets.metric = chartSevenRawM := by
  apply MvPolynomial.funext
  intro f
  norm_num [chartSevenShape,chartSevenX,chartSevenY,chartSevenZ,chartSevenRawM,chartSevenTargets,
    circularTargets,chartSevenParameters,chartSevenCompletionCandidate,CircularParameters.w,
    DiskJetData.rawMetric,DiskJetData.partial,DiskJetData.fieldLine,
    DiskJetData.fieldLineChange,DiskJetData.toroidalChange,dotProduct,Fin.sum_univ_three,
    qTerm,uPoly,vPoly,pderiv_mul,pderiv_X,pow_succ]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem chartSeven_jacobian_check :
    chartSevenShape.rawJacobian 1 1 0 chartSevenTargets.jacobian = chartSevenRawJ := by
  apply MvPolynomial.funext
  intro f
  norm_num [chartSevenShape,chartSevenX,chartSevenY,chartSevenZ,chartSevenRawJ,chartSevenTargets,
    circularTargets,chartSevenParameters,chartSevenCompletionCandidate,CircularParameters.w,
    DiskJetData.rawJacobian,DiskJetData.partial,DiskJetData.toroidalTangent,
    DiskJetData.toroidalChange,dotProduct,Fin.sum_univ_three,cross_apply,
    qTerm,uPoly,vPoly,pderiv_mul,pderiv_X,pow_succ]
  ring

private theorem term_isHomogeneous (a : ℚ) (i j : ℕ) : (qTerm a i j).IsHomogeneous (i+j) := by
  simpa only [qTerm,uPoly,vPoly,one_mul] using
    (((isHomogeneous_X ℚ (0 : Fin 2)).pow i).C_mul a).mul ((isHomogeneous_X ℚ (1 : Fin 2)).pow j)

private theorem term_vanishes {n : ℕ} (a : ℚ) (i j : ℕ) (h : n ≤ i+j) :
    VanishesBelow n (qTerm a i j) :=
  (vanishesBelow_of_homogeneous (term_isHomogeneous a i j)).mono h

private theorem jetEq_zero_of_order {n : ℕ} {p : DiskPolynomial ℚ}
    (h : VanishesBelow (n+1) p) : JetEq n p 0 := by
  intro d hd
  simpa using h d (by omega)

private theorem degreeAdd {n : ℕ} {p q : DiskPolynomial ℚ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) : (p+q).totalDegree ≤ n :=
  (totalDegree_add p q).trans (max_le hp hq)

private theorem term_degree {n : ℕ} (a : ℚ) (i j : ℕ) (h : i+j ≤ n) :
    (qTerm a i j).totalDegree ≤ n :=
  (term_isHomogeneous a i j).totalDegree_le.trans h

private theorem term_homogeneousComponent (a : ℚ) (n i j : ℕ) :
    homogeneousComponent n (qTerm a i j) = if n = i+j then qTerm a i j else 0 :=
  homogeneousComponent_of_mem (term_isHomogeneous a i j)

private theorem truncate_qTerm (a : ℚ) (n i j : ℕ) :
    truncate n (qTerm a i j) = if i+j ≤ n then qTerm a i j else 0 := by
  ext m
  rw [coeff_truncate]
  by_cases h : i+j ≤ n <;> by_cases hm : m.degree ≤ n
  · rw [ite_eq_left h,ite_eq_left hm]
  · rw [ite_eq_left h,ite_eq_right hm]
    exact ((term_isHomogeneous a i j).coeff_eq_zero (by omega)).symm
  · rw [ite_eq_right h,ite_eq_left hm]
    simpa using (term_isHomogeneous a i j).coeff_eq_zero (by omega : m.degree ≠ i+j)
  · rw [ite_eq_right h,ite_eq_right hm]
    simp

private theorem truncate_addQ (n : ℕ) (p q : DiskPolynomial ℚ) :
    truncate n (p+q) = truncate n p+truncate n q := by
  simp only [truncate,map_add,Finset.sum_add_distrib]

private theorem chartSeven_leading_check :
    staticShapeCut 1 chartSevenShape =
      leadingPlanarEllipse (chartSevenParameters ℚ).eta 0 (chartSevenParameters ℚ).eta⁻¹ 0 0 0 := by
  apply congrArg₂ DiskJetData.mk
  · funext i
    fin_cases i
    · change truncate 1 chartSevenX = _
      simp only [chartSevenX,truncate_addQ,truncate_qTerm]
      norm_num [qTerm,leadingPlanarEllipse,chartSevenParameters]
    · change truncate 1 chartSevenY = _
      simp only [chartSevenY,truncate_addQ,truncate_qTerm]
      norm_num [qTerm,leadingPlanarEllipse,chartSevenParameters]
    · change truncate 1 chartSevenZ = _
      simp only [chartSevenZ,truncate_addQ,truncate_qTerm]
      norm_num [qTerm,leadingPlanarEllipse,chartSevenParameters]
  · funext i
    fin_cases i <;> simp

private theorem chartSeven_curl_check :
    chartSevenShape.curlRow 3 1 1 0 chartSevenTargets.pitch
      chartSevenTargets.covariantU chartSevenTargets.covariantV = 0 := by
  rw [DiskJetData.curlRow,chartSeven_covariantU_check,chartSeven_covariantV_check]
  norm_num [chartSevenRawA,chartSevenRawC,term_homogeneousComponent]
  apply MvPolynomial.funext
  intro f
  norm_num [transverseCurl,qTerm,uPoly,vPoly,pderiv_mul,pderiv_X,pow_succ]
  ring

private theorem chartSeven_keptRows_check :
    (⟨chartSevenShape,1,1,0,chartSevenTargets.pitch,chartSevenTargets.covariantU,
      chartSevenTargets.covariantV,chartSevenTargets.metric,chartSevenTargets.jacobian⟩ :
        RetainedGeometricJet ℚ).Compatible := by
  change JetEq 2 _ 0 ∧ JetEq 2 _ 0 ∧ JetEq 3 _ 0 ∧ JetEq 2 _ 0 ∧ _
  rw [chartSeven_covariantU_check,chartSeven_covariantV_check,chartSeven_metric_check,chartSeven_jacobian_check]
  refine ⟨jetEq_zero_of_order ?_,jetEq_zero_of_order ?_,jetEq_zero_of_order ?_,
    jetEq_zero_of_order ?_,chartSeven_curl_check⟩
  all_goals
    simp only [chartSevenRawA,chartSevenRawC,chartSevenRawM,chartSevenRawJ]
    repeat first | apply VanishesBelow.add | exact term_vanishes _ _ _ (by decide)

theorem chartSevenCompletionCandidate_correct :
    chartSevenCompletionCandidate ℚ = solveCircularCompletion (chartSevenParameters ℚ) := by
  refine circularCompletion_of_static_retained _ _ chartSevenParameters_regular
    chartSevenShape ?_ rfl ?_ chartSeven_leading_check chartSeven_keptRows_check
  · intro i
    constructor
    · fin_cases i <;> simp only [chartSevenShape,chartSevenX,chartSevenY,chartSevenZ]
      all_goals repeat first | apply VanishesBelow.add | exact term_vanishes _ _ _ (by decide)
    · exact VanishesBelow.zero 1
  · intro i
    fin_cases i <;> simp only [chartSevenShape,chartSevenX,chartSevenY,chartSevenZ]
    all_goals repeat first | apply degreeAdd | exact term_degree _ _ _ (by decide)

end

end GarrenBoozer.Generic
