import GarrenBoozer.Generic.CircularCoefficientEvaluator
import GarrenBoozer.Generic.CircularFrequencyEvaluation
import GarrenBoozer.NearAxis.QuadraticAmplitudePolynomial

namespace GarrenBoozer.Generic

open DiskCoefficientEvaluation NearAxis

/-- The parameter-zero coefficient of a modal recurrence is the static recurrence. -/
theorem frequencyRows_constant_eq {K R : Type*} [Field K] [CommRing R]
    (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* R) (d : R)
    (κ τ ν σ : AmplitudeTwo R) (hκ : κ.constant = 1) (hτ : τ.constant = 0)
    (hν : ν.constant = 1) (hσ : σ.constant = 0) (j : Fin 3) :
    (rows x y (AmplitudeTwo.scalar.comp ι) (evaluatedFrequencyAngle d) κ τ ν σ j).constant =
      ι (circularConstantRows x y j) := by
  let D := evaluatedFrequencyAngle d
  let C := AmplitudeTwo.constantHom (R := R)
  let E := AmplitudeTwo.scalar.comp ι
  have hf : C.comp E = ι := by
    apply RingHom.ext
    intro z
    rfl
  have hAngle (p : DiskPolynomial (AmplitudeTwo R)) :
      MvPolynomial.map C (AddMonoidAlgebra.map D p) = (0 : DiskPolynomial R) := by
    apply MvPolynomial.ext
    intro a
    simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply,
      MvPolynomial.coeff_zero]
    rfl
  change C (rows x y E D κ τ ν σ j) = _
  rw [rows_eq x y E D, circularCompatibilityRows_map C x y E D (fun _ => 0)
    (AddMonoidAlgebra.map D) (fun _ => 0) (fun _ => rfl) hAngle]
  change circularCompatibilityRows x y (C.comp E) (fun _ => 0) (fun _ => 0)
    κ.constant τ.constant ν.constant σ.constant j = _
  rw [hf, hκ, hτ, hν, hσ]
  simpa only [circularConstantRows, RingHom.comp_id, map_one, map_zero] using
    (circularCompatibilityRows_map ι x y (RingHom.id K) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => map_zero ι) (fun _ => map_zero _) 1 0 1 0 j).symm

end GarrenBoozer.Generic
