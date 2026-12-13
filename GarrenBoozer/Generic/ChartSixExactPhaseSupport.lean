import GarrenBoozer.Generic.ChartSixExactCurvatureBinormalThree

namespace GarrenBoozer.Generic.ChartSixExactInput

open SixWitness FrequencyQuotientCoordinates

theorem exactMode_mul_zero (p q : R) :
    (p*q).coeff 0 = p.coeff 0*q.coeff 0-4*p.coeff 1*q.coeff 1 := by
  change quotientCoordinateProduct modeTwoTail p.coeff q.coeff 0 = _
  rw [quotientCoordinateProduct, Fin.sum_univ_two]
  change q.coeff 0*p.coeff 0+q.coeff 1*(0-p.coeff 1*4) = _
  ring

theorem exactMode_mul_one (p q : R) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0 := by
  change quotientCoordinateProduct modeTwoTail p.coeff q.coeff 1 = _
  rw [quotientCoordinateProduct, Fin.sum_univ_two]
  change q.coeff 0*p.coeff 1+q.coeff 1*(p.coeff 0-p.coeff 1*0) = _
  ring

theorem exactMode_add (p q : R) (i : Fin 2) : (p+q).coeff i = p.coeff i+q.coeff i := rfl
theorem exactMode_sub (p q : R) (i : Fin 2) : (p-q).coeff i = p.coeff i-q.coeff i := rfl
theorem exactMode_neg (p : R) (i : Fin 2) : (-p).coeff i = -p.coeff i := rfl
theorem exactMode_scalar_zero (p : F) : (S p).coeff 0 = p := rfl
theorem exactMode_scalar_one (p : F) : (S p).coeff 1 = 0 := rfl
theorem exactMode_root_zero : d.val.coeff 0 = 0 := by
  change (0 : F) - 0*4 = 0
  simp

theorem exactMode_root_one : d.val.coeff 1 = 1 := by
  change (1 : F) - 0*0 = 1
  simp

end GarrenBoozer.Generic.ChartSixExactInput
