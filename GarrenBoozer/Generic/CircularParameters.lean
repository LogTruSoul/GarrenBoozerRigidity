import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace GarrenBoozer.Generic

/-- The ten independent circular background parameters in Theorem 3. -/
structure CircularParameters (K : Type*) where
  pressureTwo : K
  currentTwo : K
  eta : K
  cosineTwo : K
  cubicUVV : K
  currentFour : K
  pressureFour : K
  sineTwo : K
  cubicUUV : K
  cubicVVV : K

namespace CircularParameters

variable {K : Type*} [Field K] [CharZero K]

def w (x : CircularParameters K) : K := 2*x.eta^2*x.currentTwo/(1+x.eta^4)

/-- The regular chart on which the circular constant equations are solved. -/
def Regular (x : CircularParameters K) : Prop :=
  x.eta*(1+x.eta^4)*x.currentTwo*(x.eta^4-3)*(3*x.eta^8-6*x.eta^4-5) ≠ 0

def alpha (x : CircularParameters K) : K := 2*x.w*(x.eta^4-3)/x.eta^3

def gamma (x : CircularParameters K) : Matrix (Fin 2) (Fin 2) K :=
  !![6*x.w*(x.eta^4-2)/x.eta^3, (x.eta^4+3)/x.eta^2;
     6*x.w/x.eta^3, (3*x.eta^4+1)/x.eta^2]

theorem gamma_determinant (x : CircularParameters K) (ha : x.eta ≠ 0) :
    x.gamma.det = 6*x.w*(3*x.eta^8-6*x.eta^4-5)/x.eta^5 := by
  rw [Matrix.det_fin_two]
  simp [gamma]
  field_simp
  ring

theorem regular_pivots (x : CircularParameters K) (h : x.Regular) :
    x.eta ≠ 0 ∧ x.w ≠ 0 ∧ x.alpha ≠ 0 ∧ x.gamma.det ≠ 0 := by
  unfold Regular at h
  obtain ⟨h₁,hpoly⟩ := mul_ne_zero_iff.mp h
  obtain ⟨h₂,hfour⟩ := mul_ne_zero_iff.mp h₁
  obtain ⟨h₃,hI⟩ := mul_ne_zero_iff.mp h₂
  obtain ⟨ha,hden⟩ := mul_ne_zero_iff.mp h₃
  have hw : x.w ≠ 0 := by
    unfold w
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hI) hden
  refine ⟨ha,hw,?_,?_⟩
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hw) hfour) (pow_ne_zero _ ha)
  · rw [gamma_determinant x ha]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hw) hpoly) (pow_ne_zero _ ha)

def reflectionSymmetric (x : CircularParameters K) : Prop :=
  x.sineTwo = 0 ∧ x.cubicUUV = 0 ∧ x.cubicVVV = 0

end CircularParameters
end GarrenBoozer.Generic
