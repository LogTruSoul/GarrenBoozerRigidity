import GarrenBoozer.Generic.ChartSevenLocalizedInputs
import GarrenBoozer.Generic.CircularLinearReduction

namespace GarrenBoozer.Generic

open GoodReductionRing

noncomputable section

variable {p : ℕ} [Fact (Nat.Prime p)]

local notation "red" => (Int.castRingHom (ZMod p))
local notation "L" => ChartSevenLocalRing p

theorem chartSevenLocalLinear_exact (hp : ChartSevenGoodPrime p) (s sInv k t : L)
    (hs : chartSevenLocalExact sInv = (chartSevenLocalExact s)⁻¹) (j : Fin 3) :
    AddMonoidAlgebra.mapRingHom ℤ chartSevenLocalExact ((chartSevenLocalScalars hp).linearRows s sInv k t j) =
      circularLinearFrequencyRows (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ)
        (chartSevenLocalExact s) (chartSevenLocalExact k) (chartSevenLocalExact t) j := by
  rw [CircularRecurrenceScalars.map_linearRows,hs]
  apply CircularRecurrenceScalars.linearRows_eq
  · simp [CircularRecurrenceScalars.map,chartSevenLocalScalars,CircularRecurrenceScalars.fromRing,
      chartSevenLocalExact,chartSevenParameters_pitch]
  · simp [CircularRecurrenceScalars.map,chartSevenLocalScalars,CircularRecurrenceScalars.fromRing,
      chartSevenLocalExact,chartSevenLocalParameters,chartSevenParameters]
  · dsimp only
    intro a b c d
    rw [CircularRecurrenceScalars.map_comp]
    exact congrFun (chartSevenLocalScalars_exact hp _ _ _ a b c d) j

theorem chartSevenLocalLinear_residue (hp : ChartSevenGoodPrime p)
    (hPitch : (chartSevenParameters (ZMod p)).w = 2/7) (s sInv k t : L)
    (hs : residue red sInv = (residue red s)⁻¹) (j : Fin 3) :
    AddMonoidAlgebra.mapRingHom ℤ (residue red) ((chartSevenLocalScalars hp).linearRows s sInv k t j) =
      circularLinearFrequencyRows (chartSevenParameters (ZMod p)) (chartSevenCompletionCandidate (ZMod p))
        (residue red s) (residue red k) (residue red t) j := by
  rw [CircularRecurrenceScalars.map_linearRows,hs]
  apply CircularRecurrenceScalars.linearRows_eq
  · simp [CircularRecurrenceScalars.map,chartSevenLocalScalars,CircularRecurrenceScalars.fromRing,hPitch]
  · simp [CircularRecurrenceScalars.map,chartSevenLocalScalars,CircularRecurrenceScalars.fromRing,
      chartSevenLocalParameters,chartSevenParameters]
  · dsimp only
    intro a b c d
    rw [CircularRecurrenceScalars.map_comp]
    exact congrFun (chartSevenLocalScalars_residue hp hPitch _ _ _ a b c d) j

end

end GarrenBoozer.Generic
