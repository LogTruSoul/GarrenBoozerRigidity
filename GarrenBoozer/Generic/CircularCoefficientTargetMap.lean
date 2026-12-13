import GarrenBoozer.Generic.CircularCoefficientEvaluator
import GarrenBoozer.Generic.CircularEvaluatorNaturality

/-! Scalar maps commute with the coefficient evaluator's circular targets. -/

namespace GarrenBoozer.Generic.DiskCoefficientEvaluation

variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]

/-- Apply a coefficient homomorphism to all five scalar targets. -/
def Targets.map (f : R →+* S) (p : Targets R) : Targets S :=
  ⟨mapCoefficients f p.pitch, mapCoefficients f p.metric, mapCoefficients f p.jacobian,
    mapCoefficients f p.covU, mapCoefficients f p.covV⟩

/-- A target table can be computed in its base field before mapping it
into any amplitude or frequency coefficient ring. -/
theorem targets_map (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* R) (f : R →+* S) :
    (targets x y ι).map f = targets x y (f.comp ι) := by
  rw [← targetsOfPolynomial_circularTargets x y ι,
    ← targetsOfPolynomial_circularTargets x y (f.comp ι), ← circularTargets_map x y ι f]
  simp only [Targets.map, targetsOfPolynomial, CircularTargets.map, ofPolynomial_map]

end GarrenBoozer.Generic.DiskCoefficientEvaluation
