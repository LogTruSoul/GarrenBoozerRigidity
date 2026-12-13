import GarrenBoozer.Generic.CircularParameterLocalization
import GarrenBoozer.Generic.CircularCompletionReduction

namespace GarrenBoozer.Generic

open Polynomial

noncomputable section

local notation "A" => CircularCoordinateRing
local notation "R" => RegularCircularCoordinateRing
private abbrev xR := regularCircularParameters

private theorem regularCoordinates_units :
    IsUnit xR.eta ∧ IsUnit (1+xR.eta^4) ∧ IsUnit xR.currentTwo ∧
      IsUnit (xR.eta^4-3) ∧ IsUnit (3*xR.eta^8-6*xR.eta^4-5) := by
  have hp := IsLocalization.Away.algebraMap_isUnit (S := R) circularRegularityPolynomial
  have he : algebraMap A R circularRegularityPolynomial =
      xR.eta*(1+xR.eta^4)*xR.currentTwo*(xR.eta^4-3)*(3*xR.eta^8-6*xR.eta^4-5) := by
    simp [circularRegularityPolynomial,xR,regularCircularParameters,CircularParameters.ofCoordinates,map_ofNat]
  rw [he] at hp
  have h₄ := isUnit_of_mul_isUnit_left hp
  have h₃ := isUnit_of_mul_isUnit_left h₄
  have h₂ := isUnit_of_mul_isUnit_left h₃
  exact ⟨isUnit_of_mul_isUnit_left h₂,isUnit_of_mul_isUnit_right h₂,isUnit_of_mul_isUnit_right h₃,
    isUnit_of_mul_isUnit_right h₄,isUnit_of_mul_isUnit_right hp⟩

private theorem regularConstant_unit (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R) := by
  have h : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  have he := h.map ((algebraMap A R).comp (MvPolynomial.C : ℚ →+* A))
  simpa only [map_natCast] using he

private def inverseUnit (a : R) (ha : IsUnit a) : R := ↑ha.unit⁻¹

@[simp] private theorem map_inverseUnit {K : Type*} [Field K]
    (f : R →+* K) (a : R) (ha : IsUnit a) : f (inverseUnit a ha) = (f a)⁻¹ := by
  let u := ha.unit
  calc
    f (inverseUnit a ha) = ↑((u.map f.toMonoidHom)⁻¹) := rfl
    _ = (f (↑u))⁻¹ := Units.val_inv_eq_inv_val _
    _ = (f a)⁻¹ := by rw [show (↑u : R) = a from ha.unit_spec]

private theorem inverseUnit_isUnit (a : R) (ha : IsUnit a) : IsUnit (inverseUnit a ha) :=
  (ha.unit⁻¹).isUnit

private def etaInv : R := inverseUnit xR.eta regularCoordinates_units.1

def regularCircularPitch : R :=
  2*xR.eta^2*xR.currentTwo*inverseUnit (1+xR.eta^4) regularCoordinates_units.2.1

private theorem regularCircularPitch_unit : IsUnit regularCircularPitch :=
  (((regularConstant_unit 2 (by decide)).mul (regularCoordinates_units.1.pow 2)).mul
    regularCoordinates_units.2.2.1).mul (inverseUnit_isUnit _ regularCoordinates_units.2.1)

private abbrev w := regularCircularPitch
private abbrev aInv := etaInv
private abbrev wInv := inverseUnit w regularCircularPitch_unit
private abbrev half := inverseUnit (2 : R) (regularConstant_unit 2 (by decide))
private abbrev third := inverseUnit (3 : R) (regularConstant_unit 3 (by decide))

private def alphaPivot : R := 2*w*(xR.eta^4-3)*aInv^3

private theorem alphaPivot_unit : IsUnit alphaPivot :=
  (((regularConstant_unit 2 (by decide)).mul regularCircularPitch_unit).mul
    regularCoordinates_units.2.2.2.1).mul ((inverseUnit_isUnit _ regularCoordinates_units.1).pow 3)

private def cubicPivotNumerator : R := 6*w*(3*xR.eta^8-6*xR.eta^4-5)

private theorem cubicPivotNumerator_unit : IsUnit cubicPivotNumerator :=
  ((regularConstant_unit 6 (by decide)).mul regularCircularPitch_unit).mul regularCoordinates_units.2.2.2.2

private def gammaMatrix : Matrix (Fin 2) (Fin 2) R :=
  !![6*w*(xR.eta^4-2)*aInv^3, (xR.eta^4+3)*aInv^2;
     6*w*aInv^3, (3*xR.eta^4+1)*aInv^2]

def regularCircularCompletion : CircularCompletion R :=
  solveCircularCompletionWithPivots xR w wInv aInv half third
    (inverseUnit alphaPivot alphaPivot_unit)
    (xR.eta^5*inverseUnit cubicPivotNumerator cubicPivotNumerator_unit) gammaMatrix

def regularCircularRecurrence : CircularRecurrenceScalars R :=
  CircularRecurrenceScalars.fromRing xR regularCircularCompletion w wInv aInv half third

@[simp] theorem regularCircularPitch_eval {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.Regular) :
    regularCircularParameterEval x hx w = x.w := by
  let f := regularCircularParameterEval x hx
  have he : f xR.eta = x.eta := congrArg CircularParameters.eta (regularCircularParameters_eval x hx)
  have hI : f xR.currentTwo = x.currentTwo :=
    congrArg CircularParameters.currentTwo (regularCircularParameters_eval x hx)
  simp only [regularCircularPitch,map_mul,map_pow,map_ofNat,map_inverseUnit,map_add,map_one,
    show regularCircularParameterEval x hx xR.eta = _ from he,
    show regularCircularParameterEval x hx xR.currentTwo = _ from hI,CircularParameters.w,div_eq_mul_inv]

@[simp] theorem regularCircularCompletion_eval {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.Regular) :
    regularCircularCompletion.map (regularCircularParameterEval x hx) = solveCircularCompletion x := by
  let f := regularCircularParameterEval x hx
  have hX : xR.map f = x := regularCircularParameters_eval x hx
  have hEta : f xR.eta = x.eta := congrArg CircularParameters.eta hX
  have hw : f w = x.w := regularCircularPitch_eval x hx
  have hΓ : gammaMatrix.map f = x.gamma := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gammaMatrix,etaInv,CircularParameters.gamma,hw,hEta,div_eq_mul_inv,inv_pow,map_ofNat]
  have hAlpha : f (inverseUnit alphaPivot alphaPivot_unit) = x.alpha⁻¹ := by
    simp [alphaPivot,etaInv,CircularParameters.alpha,hw,hEta,div_eq_mul_inv,inv_pow,map_ofNat]
  have hInv : f (xR.eta^5*inverseUnit cubicPivotNumerator cubicPivotNumerator_unit) = x.gamma.det⁻¹ := by
    rw [x.gamma_determinant (x.regular_pivots hx).1]
    simp [cubicPivotNumerator,hw,hEta,div_eq_mul_inv,map_ofNat,mul_comm]
  have h := solveCircularCompletionWithPivots_map xR f w wInv aInv half third
    (inverseUnit alphaPivot alphaPivot_unit)
    (xR.eta^5*inverseUnit cubicPivotNumerator cubicPivotNumerator_unit) gammaMatrix
    (by simpa only [hX] using hw) (map_inverseUnit f _ _) (map_inverseUnit f _ _)
    (by rw [map_inverseUnit,map_ofNat]) (by rw [map_inverseUnit,map_ofNat])
    (by simpa only [hX] using hAlpha)
    (by simpa only [hX] using hΓ) (by simpa only [hX] using hInv)
  simpa only [regularCircularCompletion,hX] using h

theorem regularCircularRecurrence_eval {K S : Type*} [Field K] [CharZero K] [CommRing S]
    (x : CircularParameters K) (hx : x.Regular) (ι : K →+* S) (D : S → S)
    (angle : NearAxis.DiskPolynomial S → NearAxis.DiskPolynomial S) (κ τ κInv σ : S) :
    (regularCircularRecurrence.map (ι.comp (regularCircularParameterEval x hx))).rows D angle κ τ κInv σ =
      circularCompatibilityRows x (solveCircularCompletion x) ι D angle κ τ κInv σ := by
  let f := regularCircularParameterEval x hx
  have hX : xR.map f = x := regularCircularParameters_eval x hx
  have hY : regularCircularCompletion.map f = solveCircularCompletion x :=
    regularCircularCompletion_eval x hx
  have h := CircularRecurrenceScalars.fromRing_specializes xR regularCircularCompletion f ι
    w wInv aInv half third (by rw [hX]; exact regularCircularPitch_eval x hx)
    (map_inverseUnit f _ _) (map_inverseUnit f _ _)
    (by rw [map_inverseUnit,map_ofNat]) (by rw [map_inverseUnit,map_ofNat])
    D angle κ τ κInv σ
  rw [hX,hY] at h
  exact h

theorem regularCircularRecurrence_half_eval {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.Regular) :
    regularCircularParameterEval x hx regularCircularRecurrence.half = (2 : K)⁻¹ := by
  change regularCircularParameterEval x hx half = _
  rw [map_inverseUnit,map_ofNat]

end

end GarrenBoozer.Generic
