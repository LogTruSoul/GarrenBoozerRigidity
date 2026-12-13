import GarrenBoozer.Generic.CircularScalarTargets
import GarrenBoozer.Generic.RationalWitnessParameters
import GarrenBoozer.Generic.ZariskiCharts
import Mathlib.RingTheory.Localization.Away.Basic

namespace GarrenBoozer.Generic

open MvPolynomial PrimeSpectrum

noncomputable section

abbrev CircularCoordinateRing := MvPolynomial (Fin 10) ℚ

def CircularParameters.coordinates {R : Type*} (x : CircularParameters R) : Fin 10 → R :=
  ![x.pressureTwo,x.currentTwo,x.eta,x.cosineTwo,x.cubicUVV,x.currentFour,
    x.pressureFour,x.sineTwo,x.cubicUUV,x.cubicVVV]

def CircularParameters.ofCoordinates {R : Type*} (c : Fin 10 → R) : CircularParameters R :=
  ⟨c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7,c 8,c 9⟩

def circularRegularityPolynomial : CircularCoordinateRing :=
  let a := (X 2 : CircularCoordinateRing)
  a*(1+a^4)*X 1*(a^4-3)*(3*a^8-6*a^4-5)

theorem circularRegularityPolynomial_eval_ne_zero {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) :
    (eval₂Hom (algebraMap ℚ K) x.coordinates) circularRegularityPolynomial ≠ 0 ↔ x.Regular := by
  simp [circularRegularityPolynomial,CircularParameters.Regular,CircularParameters.coordinates]

theorem circularRegularityPolynomial_ne_zero : circularRegularityPolynomial ≠ 0 := by
  intro hz
  exact (circularRegularityPolynomial_eval_ne_zero (chartSevenParameters ℚ)).2
    chartSevenParameters_regular (by rw [hz,map_zero])

theorem circularRegularityOpen_dense :
    IsOpen (basicOpen circularRegularityPolynomial : Set (PrimeSpectrum CircularCoordinateRing)) ∧
      Dense (basicOpen circularRegularityPolynomial : Set (PrimeSpectrum CircularCoordinateRing)) :=
  principalOpen_dense _ circularRegularityPolynomial_ne_zero

abbrev RegularCircularCoordinateRing := Localization.Away circularRegularityPolynomial

/-- Specialization of the regular coordinate ring at any regular
parameter point. Each division in the background solve takes place in
this ring before the point is chosen. -/
def regularCircularParameterEval {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.Regular) : RegularCircularCoordinateRing →+* K :=
  IsLocalization.Away.lift (g := eval₂Hom (algebraMap ℚ K) x.coordinates) circularRegularityPolynomial
    (isUnit_iff_ne_zero.mpr ((circularRegularityPolynomial_eval_ne_zero x).2 hx))

def regularCircularParameters : CircularParameters RegularCircularCoordinateRing :=
  CircularParameters.ofCoordinates (fun i => algebraMap CircularCoordinateRing RegularCircularCoordinateRing (X i))

@[simp] theorem regularCircularParameters_eval {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.Regular) :
    regularCircularParameters.map (regularCircularParameterEval x hx) = x := by
  cases x
  simp [regularCircularParameters,regularCircularParameterEval,CircularParameters.ofCoordinates,
    CircularParameters.map,CircularParameters.coordinates,IsLocalization.Away.lift_eq]

end

end GarrenBoozer.Generic
