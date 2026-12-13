import GarrenBoozer.Generic.ChartFourD20113Det
import GarrenBoozer.Generic.ChartFourD30113Det
import GarrenBoozer.Generic.ChartFourD83113Det
import GarrenBoozer.Generic.ChartFourD93113Det
import GarrenBoozer.Generic.ChartFourSplitCoordinates113
import GarrenBoozer.Generic.SymmetricWitnessInputs

namespace GarrenBoozer.Generic

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev F := ZMod 113
private abbrev x := PressureWitness.coefficients (59 : F) 87
private abbrev y : CircularCompletion F := ⟨108,7,51⟩

theorem chartFour_actual_obstruction113 (d : F) (hd : d ∈ chartFourSplitRoots113) :
    LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 d (chartFourSplitRoots113_nonzero d hd))
      (circularCanonicalObstructionRaw x y) = if d = 20 ∨ d = 93 then 39 else 97 := by
  simp only [chartFourSplitRoots113,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact ChartFourD20113.chartFour_actualObstruction113.trans (by decide +kernel)
  · exact ChartFourD30113.chartFour_actualObstruction113.trans (by decide +kernel)
  · exact ChartFourD83113.chartFour_actualObstruction113.trans (by decide +kernel)
  · exact ChartFourD93113.chartFour_actualObstruction113.trans (by decide +kernel)

end GarrenBoozer.Generic
