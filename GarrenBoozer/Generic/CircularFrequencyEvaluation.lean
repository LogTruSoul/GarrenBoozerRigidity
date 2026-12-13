import GarrenBoozer.Generic.CircularEvaluatorNaturality
import GarrenBoozer.Generic.CircularFrequency

namespace GarrenBoozer.Generic

open NearAxis LaurentPolynomial

noncomputable section

variable {K S : Type*} [Field K] [CommRing S]

def amplitudeMap {R : Type*} [CommRing R] (f : R →+* S) :
    AmplitudeTwo R →+* AmplitudeTwo S where
  toFun a := ⟨f a.constant,f a.linear,f a.quadratic⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp

/-- Evaluate the Laurent coefficients at an invertible frequency in a
commutative target ring. In particular the target can be the finite
quotient algebra of a frequency chart. -/
def evalForcedAmplitudes (f : K →+* S) (d : Sˣ) :
    forcedFrequencyAmplitudes K →+* AmplitudeTwo S :=
  (amplitudeMap (LaurentPolynomial.eval₂ f d)).comp (forcedFrequencyAmplitudes K).subtype

def evaluatedFrequencyAngle (d : S) : AmplitudeTwo S →+ AmplitudeTwo S where
  toFun := AmplitudeTwo.angle d
  map_zero' := by ext <;> simp [AmplitudeTwo.angle]
  map_add' a b := by ext <;> simp [AmplitudeTwo.angle, mul_add]

private theorem evalForcedAmplitudes_angle (f : K →+* S) (d : Sˣ)
    (a : forcedFrequencyAmplitudes K) :
    evalForcedAmplitudes f d (forcedFrequencyAngle a) =
      evaluatedFrequencyAngle d.val (evalForcedAmplitudes f d a) := by
  let E := LaurentPolynomial.eval₂ f d
  have he : E (T 1) = d.val := by
    simpa [E] using LaurentPolynomial.eval₂_T_n f d 1
  apply AmplitudeTwo.ext
  · exact map_zero E
  · change E (T 1*a.1.linear) = d.val*E a.1.linear
    rw [map_mul, he]
  · change E ((2*T 1)*a.1.quadratic) = (2*d.val)*E a.1.quadratic
    rw [map_mul, map_mul, he, map_ofNat]

private theorem evalForcedAmplitudes_constant (f : K →+* S) (d : Sˣ) :
    (evalForcedAmplitudes f d).comp constantForcedFrequency = AmplitudeTwo.scalar.comp f := by
  ext a : 1
  change amplitudeMap (LaurentPolynomial.eval₂ f d) (AmplitudeTwo.scalar (C a)) =
    AmplitudeTwo.scalar (f a)
  apply AmplitudeTwo.ext <;> simp [amplitudeMap, AmplitudeTwo.scalar]

/-- Direct evaluation of the triangular second-amplitude recurrence in a
frequency algebra agrees with evaluation after the Laurent recurrence.
No division in the quotient is needed beyond the specified unit. -/
theorem forcedCircularRows_evaluation (x : CircularParameters K) (y : CircularCompletion K)
    (f : K →+* S) (d : Sˣ) (κ τ κInv σ : forcedFrequencyAmplitudes K) (j : Fin 3) :
    let h := evalForcedAmplitudes f d
    let D := evaluatedFrequencyAngle d.val
    h (forcedCircularRows x y κ τ κInv σ j) =
      circularCompatibilityRows x y (AmplitudeTwo.scalar.comp f) D (AddMonoidAlgebra.map D)
        (h κ) (h τ) (h κInv) (h σ) j := by
  intro h D
  have hAngle (p : DiskPolynomial (forcedFrequencyAmplitudes K)) :
      MvPolynomial.map h (AddMonoidAlgebra.map forcedFrequencyAngle p) =
        AddMonoidAlgebra.map D (MvPolynomial.map h p) := by
    apply MvPolynomial.ext
    intro a
    simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
    exact evalForcedAmplitudes_angle f d _
  unfold forcedCircularRows
  rw [circularCompatibilityRows_map h x y constantForcedFrequency forcedFrequencyAngle D
    (AddMonoidAlgebra.map forcedFrequencyAngle) (AddMonoidAlgebra.map D)
    (evalForcedAmplitudes_angle f d) hAngle]
  rw [evalForcedAmplitudes_constant]

end

end GarrenBoozer.Generic
