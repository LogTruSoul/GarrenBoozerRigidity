import GarrenBoozer.Generic.LinearCoefficientSpecialization
import GarrenBoozer.Generic.LinearCanonicalForcing

/-! Evaluation of the canonical Laurent obstruction over any commutative
target ring with an invertible frequency, including quotient coordinates. -/

namespace GarrenBoozer.Generic

open NearAxis LaurentPolynomial Matrix

variable {K R : Type*} [Field K] [CommRing R]

def circularQuadraticCoefficientRows (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (d : Rˣ) (k t : R) (j : Fin 3) : R :=
  let κ : AmplitudeTwo R := ⟨1,k,0⟩
  let τ : AmplitudeTwo R := ⟨0,t,0⟩
  let a := ι x.eta
  let w := ι x.w
  let σ₁ := d⁻¹.val*(-(2*w*(1-a^4)*k+2*a^2*t))
  let σ₂ := ι (2⁻¹:K)*d⁻¹.val*(-(w*(σ₁^2+(7*a^4-3)*k^2)-4*a^2*k*t))
  let σ : AmplitudeTwo R := ⟨0,σ₁,σ₂⟩
  (DiskCoefficientEvaluation.rows x y (AmplitudeTwo.scalar.comp ι) (evaluatedFrequencyAngle d.val)
    κ τ (amplitudeInverse κ 1) σ j).quadratic

theorem circularCanonicalRowsRaw_eval₂_coefficients (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (d : Rˣ) (j : Fin 3) :
    LaurentPolynomial.eval₂ ι d (circularCanonicalRowsRaw x y j).quadratic =
      circularQuadraticCoefficientRows x y ι d
        (d.val^2*circularLinearCoefficientRows x y ι d 1 0 1 0)
        (-(d.val^2*circularLinearCoefficientRows x y ι d 1 1 0 0)) j := by
  let E := LaurentPolynomial.eval₂ ι d
  let F := amplitudeMap E
  let D := evaluatedFrequencyAngle (T (R:=K) 1)
  let D' := evaluatedFrequencyAngle d.val
  let κ : AmplitudeTwo (LaurentPolynomial K) := ⟨1,circularCanonicalCurvature x y,0⟩
  let τ : AmplitudeTwo (LaurentPolynomial K) := ⟨0,circularCanonicalTorsion x y,0⟩
  let σ : AmplitudeTwo (LaurentPolynomial K) := ⟨0,circularCanonicalTiltFirst x y,circularCanonicalTiltSecond x y⟩
  let k := d.val^2*circularLinearCoefficientRows x y ι d 1 0 1 0
  let t := -(d.val^2*circularLinearCoefficientRows x y ι d 1 1 0 0)
  let a := ι x.eta
  let w := ι x.w
  let σ₁ := d⁻¹.val*(-(2*w*(1-a^4)*k+2*a^2*t))
  let σ₂ := ι (2⁻¹:K)*d⁻¹.val*(-(w*(σ₁^2+(7*a^4-3)*k^2)-4*a^2*k*t))
  have hD₁ : E (T 1)=d.val := by simpa only [Nat.cast_one,pow_one] using LaurentPolynomial.eval₂_T_n ι d 1
  have hD₂ : E (T 2)=d.val^2 := LaurentPolynomial.eval₂_T_n ι d 2
  have hDinv : E (T (-1))=d⁻¹.val := by
    simpa only [Nat.cast_one,pow_one] using LaurentPolynomial.eval₂_T_neg_n ι d 1
  have hD (p : AmplitudeTwo (LaurentPolynomial K)) : F (D p)=D' (F p) := by
    ext <;> simp [F,D,D',amplitudeMap,evaluatedFrequencyAngle,AmplitudeTwo.angle,hD₁,map_ofNat] <;> ring
  have hA (p : DiskPolynomial (AmplitudeTwo (LaurentPolynomial K))) :
      MvPolynomial.map F (AddMonoidAlgebra.map D p) = AddMonoidAlgebra.map D' (MvPolynomial.map F p) := by
    apply MvPolynomial.ext
    intro b
    simp only [MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply]
    exact hD (p.coeff b)
  have hP : F.comp (AmplitudeTwo.scalar.comp C)=AmplitudeTwo.scalar.comp ι := by
    ext b <;> simp [F,E,amplitudeMap,AmplitudeTwo.scalar,LaurentPolynomial.eval₂_C]
  have hk : E (circularCanonicalCurvature x y)=k := by
    rw [circularCanonicalCurvature,E.map_mul,hD₂]
    rw [show E (circularLinearFrequencyRows x y 1 0 1 0)=_ from
      circularLinearFrequencyRows_eval₂_coefficients x y ι d 1 0 1 0]
  have ht : E (circularCanonicalTorsion x y)=t := by
    rw [circularCanonicalTorsion,E.map_neg,E.map_mul,hD₂]
    rw [show E (circularLinearFrequencyRows x y 1 1 0 0)=_ from
      circularLinearFrequencyRows_eval₂_coefficients x y ι d 1 1 0 0]
  have hκ : F κ=⟨1,k,0⟩ := by ext <;> simp [F,κ,amplitudeMap,hk]
  have hτ : F τ=⟨0,t,0⟩ := by ext <;> simp [F,τ,amplitudeMap,ht]
  have hInv : F (amplitudeInverse κ 1)=amplitudeInverse (F κ) 1 := by ext <;> simp [F,κ,amplitudeMap,amplitudeInverse]
  have hC (b : K) : E (C b)=ι b := LaurentPolynomial.eval₂_C ι d b
  have hσ₁ : E (circularCanonicalTiltFirst x y)=σ₁ := by
    simp only [circularCanonicalTiltFirst,E.map_mul,E.map_neg,E.map_add,hDinv,hC,hk,ht,
      map_ofNat,map_mul,map_sub,map_one,map_pow,σ₁,a,w]
  have hσ₂ : E (circularCanonicalTiltSecond x y)=σ₂ := by
    simp only [circularCanonicalTiltSecond,E.map_mul,E.map_sub,E.map_add,E.map_neg,E.map_pow,hDinv,hC,hk,ht,hσ₁,
      map_ofNat,map_mul,map_pow,map_sub,σ₂,a,w]
  have hσ : F σ=⟨0,σ₁,σ₂⟩ := by ext <;> simp [F,σ,amplitudeMap,hσ₁,hσ₂]
  have h := circularCompatibilityRows_map F x y (AmplitudeTwo.scalar.comp C) D D'
    (AddMonoidAlgebra.map D) (AddMonoidAlgebra.map D') hD hA κ τ (amplitudeInverse κ 1) σ j
  rw [hP,hInv,hκ,hτ,hσ] at h
  change (F (circularCanonicalRowsRaw x y j)).quadratic = _
  rw [circularQuadraticCoefficientRows,DiskCoefficientEvaluation.rows_eq]
  exact congrArg AmplitudeTwo.quadratic h

theorem circularCanonicalObstructionRaw_eval₂_coefficients (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (d : Rˣ) :
    LaurentPolynomial.eval₂ ι d (circularCanonicalObstructionRaw x y) =
      Pressure.detThree (fun j ↦ ![circularLinearCoefficientRows x y ι d 2 1 0 j,
        circularLinearCoefficientRows x y ι d 2 0 1 j,
        circularQuadraticCoefficientRows x y ι d
          (d.val^2*circularLinearCoefficientRows x y ι d 1 0 1 0)
          (-(d.val^2*circularLinearCoefficientRows x y ι d 1 1 0 0)) j]) := by
  simp only [circularCanonicalObstructionRaw,Pressure.detThree,map_sub,map_add,map_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,vecHead,vecTail,Function.comp_apply,
    Fin.succ_zero_eq_one',circularLinearFrequencyRows_eval₂_coefficients,circularCanonicalRowsRaw_eval₂_coefficients]

end GarrenBoozer.Generic
