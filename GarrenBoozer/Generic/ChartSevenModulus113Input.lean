import GarrenBoozer.Generic.ChartSevenCubicQuadraticStage73
import GarrenBoozer.Generic.CircularCoefficientTargetMap
import GarrenBoozer.Generic.DiskTermProducts
import GarrenBoozer.Generic.CubicDiskProducts

namespace GarrenBoozer.Generic.ChartSevenModulus113

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix LaurentPolynomial

noncomputable section

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

abbrev F := ZMod 113
abbrev modulusTail : Fin 7 → F := ![90, 75, 23, 58, 103, 79, 18]
theorem modulusRegular : modulusTail 0 ≠ 0 := by decide +kernel
abbrev R := FrequencyQuotientCoordinates modulusTail
abbrev A := AmplitudeTwo R
def x : CircularParameters F := ⟨-1/9,881/2800,4/5,3,5,1,2,1,3,2⟩
def y : CircularCompletion F := ⟨68,64,53⟩
def d : Rˣ := frequencyRootUnit modulusTail modulusRegular
def S : F →+* R := scalarHom modulusTail
def E : F →+* A := AmplitudeTwo.scalar.comp S
def D : A →+ A := evaluatedFrequencyAngle d.val
def k : R := ⟨![0, 28, 8, 0, 42, 0, 0]⟩
def t : R := ⟨![0, 22, 23, 87, 83, 0, 0]⟩

private def tiltFirst : R :=
  d⁻¹.val * (-(2 * S x.w * (1 - (S x.eta)^4) * k + 2 * (S x.eta)^2 * t))

private def tiltSecond (first : R) : R :=
  S (2⁻¹ : F) * d⁻¹.val *
    (-(S x.w * (first^2 + (7 * (S x.eta)^4 - 3) * k^2) - 4 * (S x.eta)^2 * k * t))

set_option maxRecDepth 8192 in
private theorem tiltFirst_checked : tiltFirst = ⟨![0, 100, 83, 49, 0, 0, 0]⟩ := by
  ext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem tiltSecond_checked : tiltSecond ⟨![0, 100, 83, 49, 0, 0, 0]⟩ = ⟨![100, 59, 41, 83, 44, 48, 37]⟩ := by
  ext i
  fin_cases i <;> decide +kernel

def κ : A := ⟨1, k, 0⟩
def τ : A := ⟨0, t, 0⟩
def ν : A := amplitudeInverse κ 1
def σ : A := ⟨0, ⟨![0, 100, 83, 49, 0, 0, 0]⟩, ⟨![100, 59, 41, 83, 44, 48, 37]⟩⟩

theorem chartSeven_factorQuadraticRows113_input (j : Fin 3) :
    circularQuadraticCoefficientRows x y S d k t j = (rows x y E D κ τ ν σ j).quadratic := by
  change (rows x y E D κ τ ν ⟨0, tiltFirst, tiltSecond tiltFirst⟩ j).quadratic = _
  rw [tiltFirst_checked, tiltSecond_checked]
  rfl

def a : A := E x.eta * ν
def c : A := κ * E x.eta⁻¹
def b : A := σ * c
def q₁ : Shape A := leading a b c (D a) (D b) (D c)
def P : Targets A := targets x y E

theorem mapBaseTargets113 : (targets x y (RingHom.id _)).map E = P := by
  simpa only [P, RingHom.comp_id] using targets_map x y (RingHom.id _) E

end

end GarrenBoozer.Generic.ChartSevenModulus113

#print axioms GarrenBoozer.Generic.ChartSevenModulus113.chartSeven_factorQuadraticRows113_input
