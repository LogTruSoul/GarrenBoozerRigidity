import GarrenBoozer.Generic.QuotientNorm
import Mathlib.Data.ZMod.Basic

/-! Determinants of the six explicit reduced quotient algebras in the appendix. -/

namespace GarrenBoozer.Generic

set_option maxRecDepth 4096 in
theorem quotient_norm_6_73 :
    (quotientMulMatrix ![(30 : ZMod 73), 0, 36, 0, 2, 0] ![27, 0, 43, 0, 58, 0]).det = 61 := by
  rw [det_quotientMulMatrix_eq_bird]
  decide +kernel

set_option maxRecDepth 4096 in
theorem quotient_norm_6_113 :
    (quotientMulMatrix ![(25 : ZMod 113), 0, 100, 0, 91, 0] ![109, 0, 2, 0, 35, 0]).det = 8 := by
  rw [det_quotientMulMatrix_eq_bird]
  decide +kernel

set_option maxRecDepth 4096 in
theorem quotient_norm_4_73 :
    (quotientMulMatrix ![(9 : ZMod 73), 0, 61, 0] ![30, 0, 27, 0]).det = 19 := by
  rw [det_quotientMulMatrix_eq_bird]
  decide +kernel

set_option maxRecDepth 4096 in
theorem quotient_norm_4_113 :
    (quotientMulMatrix ![(95 : ZMod 113), 0, 56, 0] ![57, 0, 103, 0]).det = 26 := by
  rw [det_quotientMulMatrix_eq_bird]
  decide +kernel

set_option maxRecDepth 4096 in
theorem quotient_norm_7_73 :
    (quotientMulMatrix ![(63 : ZMod 73), 45, 39, 18, 64, 15, 64] ![64, 12, 65, 22, 47, 6, 21]).det = 67 := by
  rw [det_quotientMulMatrix_eq_bird]
  decide +kernel

set_option maxRecDepth 4096 in
theorem quotient_norm_7_113 :
    (quotientMulMatrix ![(90 : ZMod 113), 75, 23, 58, 103, 79, 18] ![32, 91, 2, 33, 36, 20, 69]).det = 69 := by
  rw [det_quotientMulMatrix_eq_bird]
  decide +kernel

end GarrenBoozer.Generic
