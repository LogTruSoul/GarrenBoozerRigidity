import GarrenBoozer.Generic.LinearCoefficientSpecialization
import GarrenBoozer.Generic.LinearPhysicalPolarization
import Mathlib.Algebra.Field.ZMod

/-! The actual fixed-pressure witness and its two linear recurrence columns
over characteristic 73. -/

namespace GarrenBoozer.Generic.ChartFourLinear73

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

abbrev F := ZMod 73
abbrev parameters : CircularParameters F := ⟨(-1 : F)/7,(1 : F)/3,1,14,2,0,0,0,0,0⟩
abbrev completion : CircularCompletion F := ⟨51,35,9⟩

def columnsAt (d : Fˣ) (k t : Fin 3 → F) : Prop :=
  ∀ j, circularModeCurvatureColumn parameters completion (RingHom.id F) d 1 j = k j ∧
       circularModeTorsionColumn parameters completion (RingHom.id F) d 1 j = t j

end GarrenBoozer.Generic.ChartFourLinear73
