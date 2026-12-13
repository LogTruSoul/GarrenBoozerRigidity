import GarrenBoozer.Generic.ChartSixQuadratic113Forcing
import GarrenBoozer.Generic.FrequencyScaleSpecialization
import GarrenBoozer.Generic.LinearFirstRowInterpolation
import GarrenBoozer.Generic.Chart6LinearK0F113
import GarrenBoozer.Generic.Chart6LinearK1F113
import GarrenBoozer.Generic.Chart6LinearK2F113
import GarrenBoozer.Generic.Chart6LinearS0F113
import GarrenBoozer.Generic.Chart6LinearS1F113
import GarrenBoozer.Generic.Chart6LinearS2F113

namespace GarrenBoozer.Generic.ChartSixQuadratic113

open LaurentPolynomial Polynomial

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

noncomputable section
private def two : Fˣ := Units.mk0 2 (by decide)
private def doubledUnit : Rˣ := Units.map S.toMonoidHom two * d

private theorem at_doubled_frequency (a b : F) (j : Fin 3) :
    LaurentPolynomial.eval₂ S d (circularLinearFrequencyRows x y 2 a b j) =
      LaurentPolynomial.eval₂ S doubledUnit (circularLinearFrequencyRows x y 1 a b j) :=
  circularLinearFrequencyRows_eval₂_scale x y S d two a b j

set_option maxRecDepth 8192 in
theorem doubledK0 : circularLinearCoefficientRows x y S d 2 1 0 0 = ⟨![62, 0]⟩ := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients]
  rw [at_doubled_frequency]
  have hColumn : T 1 * circularLinearFrequencyRows x y 1 1 0 0 =
      Chart6LinearK0F113.clearedPolynomial.toLaurent := Chart6LinearK0F113.cleared_identity
  rw [eval₂_eq_of_cleared_frequency S doubledUnit _ Chart6LinearK0F113.clearedPolynomial hColumn]
  simp only [Chart6LinearK0F113.clearedPolynomial,lowPolynomial,Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem doubledK1 : circularLinearCoefficientRows x y S d 2 1 0 1 = ⟨![107, 0]⟩ := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients]
  rw [at_doubled_frequency]
  have hColumn : T 1 * circularLinearFrequencyRows x y 1 1 0 1 =
      Chart6LinearK1F113.clearedPolynomial.toLaurent := Chart6LinearK1F113.cleared_identity
  rw [eval₂_eq_of_cleared_frequency S doubledUnit _ Chart6LinearK1F113.clearedPolynomial hColumn]
  simp only [Chart6LinearK1F113.clearedPolynomial,lowPolynomial,Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem doubledK2 : circularLinearCoefficientRows x y S d 2 1 0 2 = ⟨![100, 0]⟩ := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients]
  rw [at_doubled_frequency]
  have hColumn : T 1 * circularLinearFrequencyRows x y 1 1 0 2 =
      Chart6LinearK2F113.clearedPolynomial.toLaurent := Chart6LinearK2F113.cleared_identity
  rw [eval₂_eq_of_cleared_frequency S doubledUnit _ Chart6LinearK2F113.clearedPolynomial hColumn]
  simp only [Chart6LinearK2F113.clearedPolynomial,lowPolynomial,Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem doubledS0 : circularLinearCoefficientRows x y S d 2 0 1 0 = ⟨![46, 0]⟩ := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients]
  rw [at_doubled_frequency]
  have hColumn : T 1 * circularLinearFrequencyRows x y 1 0 1 0 =
      Chart6LinearS0F113.clearedPolynomial.toLaurent := Chart6LinearS0F113.cleared_identity
  rw [eval₂_eq_of_cleared_frequency S doubledUnit _ Chart6LinearS0F113.clearedPolynomial hColumn]
  simp only [Chart6LinearS0F113.clearedPolynomial,lowPolynomial,Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem doubledS1 : circularLinearCoefficientRows x y S d 2 0 1 1 = ⟨![3, 0]⟩ := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients]
  rw [at_doubled_frequency]
  have hColumn : T 1 * circularLinearFrequencyRows x y 1 0 1 1 =
      Chart6LinearS1F113.clearedPolynomial.toLaurent := Chart6LinearS1F113.cleared_identity
  rw [eval₂_eq_of_cleared_frequency S doubledUnit _ Chart6LinearS1F113.clearedPolynomial hColumn]
  simp only [Chart6LinearS1F113.clearedPolynomial,lowPolynomial,Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem doubledS2 : circularLinearCoefficientRows x y S d 2 0 1 2 = ⟨![30, 0]⟩ := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients]
  rw [at_doubled_frequency]
  have hColumn : T 1 * circularLinearFrequencyRows x y 1 0 1 2 =
      Chart6LinearS2F113.clearedPolynomial.toLaurent := Chart6LinearS2F113.cleared_identity
  rw [eval₂_eq_of_cleared_frequency S doubledUnit _ Chart6LinearS2F113.clearedPolynomial hColumn]
  simp only [Chart6LinearS2F113.clearedPolynomial,lowPolynomial,Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem firstK : circularLinearCoefficientRows x y S d 1 1 0 0 = ⟨![83, 0]⟩ := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients]
  have hColumn : T 1 * circularLinearFrequencyRows x y 1 1 0 0 =
      Chart6LinearK0F113.clearedPolynomial.toLaurent := Chart6LinearK0F113.cleared_identity
  rw [eval₂_eq_of_cleared_frequency S d _ Chart6LinearK0F113.clearedPolynomial hColumn]
  simp only [Chart6LinearK0F113.clearedPolynomial,lowPolynomial,Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem firstS : circularLinearCoefficientRows x y S d 1 0 1 0 = ⟨![98, 0]⟩ := by
  rw [← circularLinearFrequencyRows_eval₂_coefficients]
  have hColumn : T 1 * circularLinearFrequencyRows x y 1 0 1 0 =
      Chart6LinearS0F113.clearedPolynomial.toLaurent := Chart6LinearS0F113.cleared_identity
  rw [eval₂_eq_of_cleared_frequency S d _ Chart6LinearS0F113.clearedPolynomial hColumn]
  simp only [Chart6LinearS0F113.clearedPolynomial,lowPolynomial,Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
  ext i
  fin_cases i <;> decide +kernel

end

end GarrenBoozer.Generic.ChartSixQuadratic113
