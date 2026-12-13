import GarrenBoozer.Generic.LinearFrequency
import GarrenBoozer.Generic.CircularFrequencyEvaluation

/-! The Laurent obstruction obtained by feeding the canonical polarization
into the full quadratic recurrence. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial NearAxis

noncomputable section

variable {K : Type*} [Field K]

def circularCanonicalCurvature (x : CircularParameters K) (y : CircularCompletion K) : LaurentPolynomial K :=
  T 2*circularLinearFrequencyRows x y 1 0 1 0

def circularCanonicalTorsion (x : CircularParameters K) (y : CircularCompletion K) : LaurentPolynomial K :=
  -(T 2*circularLinearFrequencyRows x y 1 1 0 0)

def circularCanonicalTiltFirst (x : CircularParameters K) (y : CircularCompletion K) : LaurentPolynomial K :=
  T (-1)*(-(C (2*x.w*(1-x.eta^4))*circularCanonicalCurvature x y+
    C (2*x.eta^2)*circularCanonicalTorsion x y))

def circularCanonicalTiltSecond (x : CircularParameters K) (y : CircularCompletion K) : LaurentPolynomial K :=
  let k := circularCanonicalCurvature x y
  let t := circularCanonicalTorsion x y
  let σ := circularCanonicalTiltFirst x y
  C (2⁻¹:K)*T (-1)*(-(C x.w*(σ^2+C (7*x.eta^4-3)*k^2)-C (4*x.eta^2)*k*t))

/-! The raw evaluator allows direct specialization to finite fields. The
pole proof is a separate theorem about its characteristic-zero value. -/

def circularCanonicalRowsRaw (x : CircularParameters K) (y : CircularCompletion K) :
    Fin 3 → AmplitudeTwo (LaurentPolynomial K) :=
  let curvature : AmplitudeTwo (LaurentPolynomial K) := ⟨1,circularCanonicalCurvature x y,0⟩
  let torsion : AmplitudeTwo (LaurentPolynomial K) := ⟨0,circularCanonicalTorsion x y,0⟩
  let tilt : AmplitudeTwo (LaurentPolynomial K) := ⟨0,circularCanonicalTiltFirst x y,circularCanonicalTiltSecond x y⟩
  let D := evaluatedFrequencyAngle (T (R:=K) 1)
  circularCompatibilityRows x y (AmplitudeTwo.scalar.comp C) D (AddMonoidAlgebra.map D)
    curvature torsion (amplitudeInverse curvature 1) tilt

def circularCanonicalObstructionRaw (x : CircularParameters K) (y : CircularCompletion K) : LaurentPolynomial K :=
  Pressure.detThree (fun j ↦ ![circularLinearFrequencyRows x y 2 1 0 j,circularLinearFrequencyRows x y 2 0 1 j,
    (circularCanonicalRowsRaw x y j).quadratic])

theorem forcedCircularRows_forget_pole_bound (x : CircularParameters K) (y : CircularCompletion K)
    (κ τ κInv σ : forcedFrequencyAmplitudes K) (j : Fin 3) :
    (forcedCircularRows x y κ τ κInv σ j).1 =
      circularCompatibilityRows x y (AmplitudeTwo.scalar.comp C) (evaluatedFrequencyAngle (T 1))
        (AddMonoidAlgebra.map (evaluatedFrequencyAngle (T 1))) κ.1 τ.1 κInv.1 σ.1 j := by
  let ι := (forcedFrequencyAmplitudes K).subtype
  let D := evaluatedFrequencyAngle (T (R:=K) 1)
  have hD (z : forcedFrequencyAmplitudes K) : ι (forcedFrequencyAngle z)=D (ι z) := rfl
  have hAngle (p : DiskPolynomial (forcedFrequencyAmplitudes K)) :
      MvPolynomial.map ι (AddMonoidAlgebra.map forcedFrequencyAngle p) =
        AddMonoidAlgebra.map D (MvPolynomial.map ι p) := by
    apply MvPolynomial.ext
    intro a
    simp only [MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply]
    exact hD (p.coeff a)
  exact circularCompatibilityRows_map ι x y constantForcedFrequency forcedFrequencyAngle D
    (AddMonoidAlgebra.map forcedFrequencyAngle) (AddMonoidAlgebra.map D) hD hAngle κ τ κInv σ j

variable [CharZero K]

theorem circularCanonicalTilt_riccati (x : CircularParameters K) (y : CircularCompletion K) (hx : x.Regular) :
    let δ := riccatiModeResidual (T 1) (C x.eta) (C x.w) (C x.currentTwo)
      (circularCanonicalCurvature x y) 0 (circularCanonicalTorsion x y) 0
      (circularCanonicalTiltFirst x y) (circularCanonicalTiltSecond x y)
    δ.coeff 1=0 ∧ δ.coeff 2=0 := by
  intro δ
  have hBase := circularParameters_riccati x hx
  have hBase' : C x.w*(1+(C x.eta)^4)=2*(C x.eta)^2*C x.currentTwo := by
    simpa only [map_mul,map_add,map_one,map_pow,map_ofNat] using congrArg (C (R:=K)) hBase
  have hd : T 1*T (-1)=(1:LaurentPolynomial K) := by
    rw [← T_add]
    exact T_zero
  have h2 : (2:LaurentPolynomial K)*C (2⁻¹:K)=1 := by
    rw [← map_ofNat C 2,← map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one]
  have ht : (2*T 1)*(C (2⁻¹:K)*T (-1))=(1:LaurentPolynomial K) := by
    calc
      _ = (2*C (2⁻¹:K))*(T 1*T (-1)) := by ring
      _ = 1 := by rw [h2,hd,mul_one]
  change (riccatiModeResidual _ _ _ _ _ _ _ _ _ _).coeff 1 = 0 ∧ (riccatiModeResidual _ _ _ _ _ _ _ _ _ _).coeff 2 = 0
  constructor
  · rw [riccatiMode_linear _ _ _ _ _ _ _ _ _ _ hBase',circularCanonicalTiltFirst,← mul_assoc,hd,one_mul]
    simp only [map_mul,map_pow,map_ofNat,map_sub,map_one]
    ring
  · rw [riccatiMode_quadratic _ _ _ _ _ _ _ _ _ _ hBase',circularCanonicalTiltSecond,← mul_assoc,ht,one_mul]
    simp only [map_mul,map_pow,map_ofNat,map_sub,mul_zero,add_zero]
    ring

/-- This is equation `eq:quadratic-determinant` in the same finite
recurrence that defines both linear signed minors. -/
def circularCanonicalObstruction (x : CircularParameters K) (y : CircularCompletion K)
    (hx : x.Regular) : LaurentPolynomial K :=
  let k := circularCanonicalCurvature x y
  let t := circularCanonicalTorsion x y
  let σ := circularCanonicalTiltFirst x y
  let σ₂ := circularCanonicalTiltSecond x y
  let h := circularCanonicalTilt_riccati x y hx
  let hb := forcedCircularInputs_poleBounds x hx _ _ σ σ₂
    (circularLinearFrequencyRows_simplePole x y 1 1 0 0) (circularLinearFrequencyRows_simplePole x y 1 0 1 0) h.1 h.2
  let curvature : forcedFrequencyAmplitudes K := ⟨⟨1,k,0⟩,hb.1⟩
  let torsion : forcedFrequencyAmplitudes K := ⟨⟨0,t,0⟩,hb.2.1⟩
  let curvatureInv : forcedFrequencyAmplitudes K := ⟨amplitudeInverse curvature.1 1,hb.2.2.1⟩
  let tilt : forcedFrequencyAmplitudes K := ⟨⟨0,σ,σ₂⟩,hb.2.2.2⟩
  Pressure.detThree (circularObstructionMatrix x y curvature torsion curvatureInv tilt)

theorem circularCanonicalObstructionRaw_eq (x : CircularParameters K) (y : CircularCompletion K)
    (hx : x.Regular) : circularCanonicalObstructionRaw x y = circularCanonicalObstruction x y hx := by
  unfold circularCanonicalObstructionRaw circularCanonicalObstruction
  congr 1
  funext j i
  fin_cases i
  · rfl
  · rfl
  · simp only [circularObstructionMatrix,Matrix.cons_val_succ,Matrix.cons_val_zero]
    rw [forcedCircularRows_forget_pole_bound]
    rfl

theorem circularCanonicalObstruction_clearPole (x : CircularParameters K) (y : CircularCompletion K)
    (hx : x.Regular) : ∃ q : Polynomial K, q.toLaurent=T 3*circularCanonicalObstruction x y hx := by
  unfold circularCanonicalObstruction
  exact circularObstructionMatrix_clearPole x y _ _ _ _

end

end GarrenBoozer.Generic
