import GarrenBoozer.Generic.ChartSevenModeEvaluation
import GarrenBoozer.Generic.CircularCoefficientTargetMap

/-! Field coefficients of the circular witness targets required by the cubic step. -/

namespace GarrenBoozer.Generic

open DiskCoefficientEvaluation Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private abbrev witnessParameters : CircularParameters (ZMod 73) := chartSevenParameters _
private abbrev witnessCompletion : CircularCompletion (ZMod 73) := chartSevenCompletionCandidate _

private theorem witnessTargets_map {R : Type*} [CommRing R] (f : ZMod 73 →+* R) :
    (targets witnessParameters witnessCompletion (RingHom.id _)).map f =
      targets witnessParameters witnessCompletion f := by
  simpa only [RingHom.comp_id] using targets_map witnessParameters witnessCompletion (RingHom.id _) f

set_option maxRecDepth 8192 in
theorem chartSeven_pitch_degreeTwo73 {R : Type*} [CommRing R] (f : ZMod 73 →+* R) (i : Fin 3) :
    (targets witnessParameters witnessCompletion f).pitch.coeff (2-i.val) i.val = f (![16, 0, 16] i) := by
  rw [← witnessTargets_map]
  change f ((targets witnessParameters witnessCompletion (RingHom.id _)).pitch.coeff (2-i.val) i.val) = _
  apply congrArg f
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_metric_degreeThree73 {R : Type*} [CommRing R] (f : ZMod 73 →+* R) (i : Fin 4) :
    (targets witnessParameters witnessCompletion f).metric.coeff (3-i.val) i.val = f (![67, 62, 70, 69] i) := by
  rw [← witnessTargets_map]
  change f ((targets witnessParameters witnessCompletion (RingHom.id _)).metric.coeff (3-i.val) i.val) = _
  apply congrArg f
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_jacobian_degreeTwo73 {R : Type*} [CommRing R] (f : ZMod 73 →+* R) (i : Fin 3) :
    (targets witnessParameters witnessCompletion f).jacobian.coeff (2-i.val) i.val = f (![5, 69, 18] i) := by
  rw [← witnessTargets_map]
  change f ((targets witnessParameters witnessCompletion (RingHom.id _)).jacobian.coeff (2-i.val) i.val) = _
  apply congrArg f
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_covU_degreeThree73 {R : Type*} [CommRing R] (f : ZMod 73 →+* R) (i : Fin 4) :
    (targets witnessParameters witnessCompletion f).covU.coeff (3-i.val) i.val = f (![56, 32, 29, 18] i) := by
  rw [← witnessTargets_map]
  change f ((targets witnessParameters witnessCompletion (RingHom.id _)).covU.coeff (3-i.val) i.val) = _
  apply congrArg f
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem chartSeven_covV_degreeThree73 {R : Type*} [CommRing R] (f : ZMod 73 →+* R) (i : Fin 4) :
    (targets witnessParameters witnessCompletion f).covV.coeff (3-i.val) i.val = f (![16, 44, 30, 17] i) := by
  rw [← witnessTargets_map]
  change f ((targets witnessParameters witnessCompletion (RingHom.id _)).covV.coeff (3-i.val) i.val) = _
  apply congrArg f
  fin_cases i <;> decide +kernel

end GarrenBoozer.Generic
