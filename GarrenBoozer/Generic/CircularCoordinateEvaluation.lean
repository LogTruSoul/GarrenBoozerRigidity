import GarrenBoozer.Generic.CircularFrequencyEvaluation
import GarrenBoozer.Generic.FrequencyQuotientEvaluation

namespace GarrenBoozer.Generic

open NearAxis

/-- Evaluate the actual circular recurrence directly in power
coordinates of a frequency chart. No arithmetic on abstract quotient
representatives is needed to compute any of the three amplitudes. -/
noncomputable def circularRowsInQuotientCoordinates {K : Type*} [Field K] {n : ℕ}
    (a : Fin (n+1) → K) (h₀ : a 0 ≠ 0)
    (x : CircularParameters K) (y : CircularCompletion K)
    (κ τ κInv σ : forcedFrequencyAmplitudes K) (j : Fin 3) :
    AmplitudeTwo (FrequencyQuotientCoordinates a) :=
  let f := FrequencyQuotientCoordinates.scalarHom a
  let d := FrequencyQuotientCoordinates.frequencyRootUnit a h₀
  let h := evalForcedAmplitudes f d
  let D := evaluatedFrequencyAngle d.val
  circularCompatibilityRows x y (AmplitudeTwo.scalar.comp f) D (AddMonoidAlgebra.map D)
    (h κ) (h τ) (h κInv) (h σ) j

/-- Direct coordinate evaluation represents the quotient evaluation
of the actual forced Laurent recurrence, at all parameter orders. -/
theorem circularRowsInQuotientCoordinates_represents {K : Type*} [Field K] {n : ℕ}
    (a : Fin (n+1) → K) (h₀ : a 0 ≠ 0)
    (x : CircularParameters K) (y : CircularCompletion K)
    (κ τ κInv σ : forcedFrequencyAmplitudes K) (j : Fin 3) :
    let R := circularRowsInQuotientCoordinates a h₀ x y κ τ κInv σ j
    let S := (forcedCircularRows x y κ τ κInv σ j).val
    let F := FrequencyQuotientCoordinates.representHom a
    let E := quotientLaurentEvaluation (monicModulus a) (by simpa using h₀)
    F R.constant = E S.constant ∧ F R.linear = E S.linear ∧ F R.quadratic = E S.quadratic := by
  intro R S F E
  let f := FrequencyQuotientCoordinates.scalarHom a
  let d := FrequencyQuotientCoordinates.frequencyRootUnit a h₀
  have hR : R = evalForcedAmplitudes f d (forcedCircularRows x y κ τ κInv σ j) :=
    (forcedCircularRows_evaluation x y f d κ τ κInv σ j).symm
  rw [hR]
  exact ⟨coordinateLaurentEvaluation_represents a h₀ S.constant,
    coordinateLaurentEvaluation_represents a h₀ S.linear,
    coordinateLaurentEvaluation_represents a h₀ S.quadratic⟩

end GarrenBoozer.Generic
