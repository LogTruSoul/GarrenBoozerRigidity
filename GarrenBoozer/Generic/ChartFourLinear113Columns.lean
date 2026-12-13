import GarrenBoozer.Generic.LinearCoefficientSpecialization
import GarrenBoozer.Generic.LinearPhysicalPolarization
import Mathlib.Algebra.Field.ZMod

/-! The actual fixed-pressure four-chart witness over characteristic 113. -/

namespace GarrenBoozer.Generic.ChartFourLinear113

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

abbrev F := ZMod 113
abbrev parameters : CircularParameters F := ⟨(-1 : F)/7,(1 : F)/3,1,59,87,0,0,0,0,0⟩
abbrev completion : CircularCompletion F := ⟨108,7,51⟩

def columnsAt (d : Fˣ) (k t : Fin 3 → F) : Prop :=
  ∀ j, circularModeCurvatureColumn parameters completion (RingHom.id F) d 1 j = k j ∧
       circularModeTorsionColumn parameters completion (RingHom.id F) d 1 j = t j

/-- When the first curvature entry vanishes, only the first torsion
entry contributes to either signed minor. -/
def anchorColumnsAt (d : Fˣ) (k : Fin 3 → F) (t₀ : F) : Prop :=
  (∀ j, circularModeCurvatureColumn parameters completion (RingHom.id F) d 1 j = k j) ∧
    circularModeTorsionColumn parameters completion (RingHom.id F) d 1 0 = t₀

end GarrenBoozer.Generic.ChartFourLinear113
