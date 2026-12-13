import GarrenBoozer.Generic.ChartFourD473Det
import GarrenBoozer.Generic.ChartFourD1973Det
import GarrenBoozer.Generic.ChartFourD5473Det
import GarrenBoozer.Generic.ChartFourD6973Det
import GarrenBoozer.Generic.ChartFourSplitCoordinates73
import GarrenBoozer.Generic.SymmetricWitnessInputs

namespace GarrenBoozer.Generic

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private abbrev ObstructionField := ZMod 73
private abbrev x := PressureWitness.coefficients (14 : ObstructionField) 2
private abbrev y : CircularCompletion ObstructionField := ⟨51,35,9⟩

theorem chartFour_actual_obstruction73 (d : ObstructionField) (hd : d ∈ chartFourSplitRoots73) :
    LaurentPolynomial.eval₂ (RingHom.id ObstructionField) (Units.mk0 d (chartFourSplitRoots73_nonzero d hd))
      (circularCanonicalObstructionRaw x y) = if d = 4 ∨ d = 69 then 70 else 68 := by
  simp only [chartFourSplitRoots73,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact ChartFourD473.chartFour_actualObstruction73.trans (by decide +kernel)
  · exact ChartFourD1973.chartFour_actualObstruction73.trans (by decide +kernel)
  · exact ChartFourD5473.chartFour_actualObstruction73.trans (by decide +kernel)
  · exact ChartFourD6973.chartFour_actualObstruction73.trans (by decide +kernel)

end GarrenBoozer.Generic
