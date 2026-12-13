import GarrenBoozer.Generic.ChartSevenModulus113Forcing
import GarrenBoozer.Generic.ChartSevenModulus113
import GarrenBoozer.Generic.FrequencyScaleSpecialization

namespace GarrenBoozer.Generic.ChartSevenModulus113

open Polynomial LaurentPolynomial FrequencyQuotientCoordinates

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

private theorem completionCandidate : y = chartSevenCompletionCandidate F := by
  unfold y chartSevenCompletionCandidate
  congr 1 <;> decide +kernel

private theorem firstK : circularLinearCoefficientRows x y S d 1 1 0 0 = ⟨![33,4,4,98,62,27,58]⟩ := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients,completionCandidate]
  exact chartSeven_curvatureFirstRow113_coordinates

private theorem firstS : circularLinearCoefficientRows x y S d 1 0 1 0 = ⟨![60,28,34,91,106,17,70]⟩ := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients,completionCandidate]
  exact chartSeven_torsionFirstRow113_coordinates

private def pK : Fin 3 → F[X] := ![chartSevenCurvatureFirstRowPolynomial113,
  Chart7LinearK1F113.clearedPolynomial,Chart7LinearK2F113.clearedPolynomial]
private def pS : Fin 3 → F[X] := ![chartSevenTorsionFirstRowPolynomial113,
  Chart7LinearS1F113.clearedPolynomial,Chart7LinearS2F113.clearedPolynomial]

private theorem clearedK (j : Fin 3) :
    T 1*circularLinearFrequencyRows x y 1 1 0 j = (pK j).toLaurent := by
  rw [completionCandidate]
  fin_cases j
  · exact chartSeven_curvatureFirstRow113_cleared
  · exact Chart7LinearK1F113.cleared_identity
  · exact Chart7LinearK2F113.cleared_identity

private theorem clearedS (j : Fin 3) :
    T 1*circularLinearFrequencyRows x y 1 0 1 j = (pS j).toLaurent := by
  rw [completionCandidate]
  fin_cases j
  · exact chartSeven_torsionFirstRow113_cleared
  · exact Chart7LinearS1F113.cleared_identity
  · exact Chart7LinearS2F113.cleared_identity

private def doubledUnit : Rˣ := Units.map S.toMonoidHom (Units.mk0 (2 : F) (by decide)) * d

private theorem doubled_of_cleared (a b : F) (j : Fin 3) (p : F[X])
    (h : T 1*circularLinearFrequencyRows x y 1 a b j = p.toLaurent) :
    circularLinearCoefficientRows x y S d 2 a b j = doubledUnit⁻¹.val*p.eval₂ S doubledUnit.val := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients]
  have hs := circularLinearFrequencyRows_eval₂_scale x y S d (Units.mk0 (2 : F) (by decide)) a b j
  change LaurentPolynomial.eval₂ S d (circularLinearFrequencyRows x y 2 a b j) =
    LaurentPolynomial.eval₂ S doubledUnit (circularLinearFrequencyRows x y 1 a b j) at hs
  rw [hs]
  exact eval₂_eq_of_cleared_frequency _ _ _ _ h

set_option maxRecDepth 8192 in
private theorem doubledK (j : Fin 3) : circularLinearCoefficientRows x y S d 2 1 0 j =
    ⟨![![5,41,107,49,31,70,29],![89,7,3,23,14,41,109],![5,52,36,4,70,61,85]] j⟩ := by
  rw [doubled_of_cleared 1 0 j (pK j) (clearedK j)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [pK,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
      chartSevenCurvatureFirstRowPolynomial113,Chart7LinearK1F113.clearedPolynomial,Chart7LinearK2F113.clearedPolynomial,
      lowPolynomial,Polynomial.eval₂_finsetSum,Polynomial.eval₂_add,Polynomial.eval₂_mul,
      Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X] <;>
    ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem doubledS (j : Fin 3) : circularLinearCoefficientRows x y S d 2 0 1 j =
    ⟨![![34,14,51,102,53,65,35],![96,7,77,22,52,30,77],![55,89,79,34,1,97,87]] j⟩ := by
  rw [doubled_of_cleared 0 1 j (pS j) (clearedS j)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [pS,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
      chartSevenTorsionFirstRowPolynomial113,Chart7LinearS1F113.clearedPolynomial,Chart7LinearS2F113.clearedPolynomial,
      lowPolynomial,Polynomial.eval₂_finsetSum,Polynomial.eval₂_add,Polynomial.eval₂_mul,
      Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X] <;>
    ext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_actualObstruction113 :
    LaurentPolynomial.eval₂ S d (circularCanonicalObstructionRaw x y) = ⟨![110,43,17,38,63,50,57]⟩ := by
  have hk : d.val^2*(⟨![60,28,34,91,106,17,70]⟩ : R) = k := by
    ext i
    fin_cases i <;> decide +kernel
  have ht : -(d.val^2*(⟨![33,4,4,98,62,27,58]⟩ : R)) = t := by
    ext i
    fin_cases i <;> decide +kernel
  simp only [circularCanonicalObstructionRaw_eval₂_coefficients,firstK,firstS,hk,ht,doubledK,doubledS,
    chartSeven_actualForcing113]
  ext i
  fin_cases i <;> decide +kernel

theorem chartSeven_obstruction113_coordinates :
    coordinateLaurentEvaluation chartSevenCandidateModulusTail113 chartSevenCandidateModulusTail113_regular
      (circularCanonicalObstructionRaw (chartSevenParameters F) (chartSevenCompletionCandidate F)) =
      ⟨![110,43,17,38,63,50,57]⟩ := by
  rw [← completionCandidate]
  exact chartSeven_actualObstruction113

end

end GarrenBoozer.Generic.ChartSevenModulus113
