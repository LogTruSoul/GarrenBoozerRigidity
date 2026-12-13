import GarrenBoozer.Pressure.CostBridge
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Cubic field-strength response in the three reduced compatibility rows. -/

namespace GarrenBoozer.Pressure

open scoped Matrix

private def derivativeU3 [CommRing R] (p : Fin 4 → R) : Fin 3 → R :=
  ![3*p 0, 2*p 1, p 2]

private def derivativeV3 [CommRing R] (p : Fin 4 → R) : Fin 3 → R :=
  ![p 1, 2*p 2, 3*p 3]

private def mulU2 [Zero R] (p : Fin 3 → R) : Fin 4 → R := ![p 0, p 1, p 2, 0]

private def mulV2 [Zero R] (p : Fin 3 → R) : Fin 4 → R := ![0, p 0, p 1, p 2]

private def chi3 [CommRing R] (p : Fin 4 → R) : Fin 4 → R :=
  mulU2 (derivativeV3 p) - mulV2 (derivativeU3 p)

private def zeroConstantVPrimitive [Field R] (p : Fin 3 → R) : Fin 4 → R :=
  ![0, p 0, p 1/2, p 2/3]

private def cubicY [Field R] (p : Fin 4 → R) : Fin 4 → R :=
  -(zeroConstantVPrimitive (derivativeU3 p))

private def covariantResponseU [Field R] (d : R) (p : Fin 4 → R) : Fin 4 → R :=
  fun j => d*p j + (chi3 p j - mulV2 (derivativeU3 p) j + mulU2 (derivativeU3 (cubicY p)) j)/3

private def covariantResponseV [Field R] (d : R) (p : Fin 4 → R) : Fin 4 → R :=
  fun j => d*cubicY p j +
    (chi3 (cubicY p) j - mulV2 (derivativeV3 p) j + mulU2 (derivativeV3 (cubicY p)) j)/3

private def cubicCurlResponse [Field R] (d : R) (p : Fin 4 → R) : Fin 3 → R :=
  derivativeU3 (covariantResponseV d p) - derivativeV3 (covariantResponseU d p)

/-- The linear strength response after forming the cubic curl and eliminating the free primitive. -/
def stagedCubicStrengthResponse [Field R] (d : R) (p : Fin 4 → R) : Fin 3 → R :=
  let f := cubicCurlResponse d p
  ![0, f 0 + 3*d*(f 1/2), f 2]

theorem stagedCubicStrengthResponse_formula [Field R] [CharZero R] (d x : R)
    (hd : d^2 = -4*x) (p : Fin 4 → R) :
    stagedCubicStrengthResponse d p =
      ![0, (36*x-2)*p 0-d*p 1+(12*x-2/3)*p 2-3*d*p 3,
        2*p 0-d*p 1+(2/3)*p 2-3*d*p 3] := by
  funext j
  fin_cases j
  · rfl
  · simp [stagedCubicStrengthResponse, cubicCurlResponse, covariantResponseU, covariantResponseV,
      chi3, cubicY, zeroConstantVPrimitive, derivativeU3, derivativeV3, mulU2, mulV2]
    linear_combination (-9*p 0-3*p 2)*hd
  · simp [stagedCubicStrengthResponse, cubicCurlResponse, covariantResponseU, covariantResponseV,
      chi3, cubicY, zeroConstantVPrimitive, derivativeU3, derivativeV3, mulU2, mulV2]
    ring

def cubicPressureGram [Field R] : Matrix (Fin 4) (Fin 4) R :=
  !![5/16, 0, 1/16, 0; 0, 1/16, 0, 1/16; 1/16, 0, 1/16, 0; 0, 1/16, 0, 5/16]

def cubicPressureGramInverse [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![4, 0, -4, 0; 0, 20, 0, -4; -4, 0, 20, 0; 0, -4, 0, 4]

theorem cubicPressureGram_mul_inverse [Field R] [CharZero R] :
    (cubicPressureGram : Matrix (Fin 4) (Fin 4) R) * cubicPressureGramInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cubicPressureGram, cubicPressureGramInverse,
    Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

def pressureCubicResponseMatrix [Field R] (d x : R) : Matrix (Fin 2) (Fin 4) R :=
  !![36*x-2, -d, 12*x-2/3, -3*d; 2, -d, 2/3, -3*d]

theorem pressureCubicResponseMatrix_dual [Field R] [CharZero R] (d x : R) (hd : d^2 = -4*x) :
    pressureCubicResponseMatrix d x * cubicPressureGramInverse * (pressureCubicResponseMatrix (-d) x)ᵀ =
      (128/9 : R) • (!![324*x^2-27*x+1, 27*x-1; 27*x-1, 9*x+1] : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pressureCubicResponseMatrix, cubicPressureGramInverse, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.smul_apply] <;>
    linear_combination (-32)*hd

theorem pressureCubicResponseMatrix_conjTranspose (d x : ℂ) (hd : star d = -d) (hx : star x = x) :
    (pressureCubicResponseMatrix d x)ᴴ = (pressureCubicResponseMatrix (-d) x)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pressureCubicResponseMatrix, Matrix.conjTranspose_apply, Matrix.transpose_apply, hd, hx,
      star_mul, star_sub] <;> ring

theorem stagedDualGramForm_positive (x a b : ℝ) (hx : 4 ≤ x) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < stagedDualGramForm x a b := by
  have hx0 : 0 < x := by linarith
  have haxis : 0 < 9*x+1 := by linarith
  have hfreq : 9*x-1 ≠ 0 := by linarith
  have hs : (9*x+1)*stagedDualGramForm x a b =
      ((27*x-1)*a+(9*x+1)*b)^2 + 36*x*(9*x-1)^2*a^2 := by
    unfold stagedDualGramForm
    ring
  have hp : 0 < (9*x+1)*stagedDualGramForm x a b := by
    rw [hs]
    by_cases ha : a = 0
    · have hb := hab.resolve_left (fun h => h ha)
      rw [ha, mul_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero haxis.ne' hb)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) <|
        mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hfreq)) (sq_pos_of_ne_zero ha)
  exact pos_of_mul_pos_right hp haxis.le

end GarrenBoozer.Pressure
