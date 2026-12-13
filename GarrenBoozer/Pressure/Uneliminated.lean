import GarrenBoozer.Pressure.UneliminatedData
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul

namespace GarrenBoozer.Pressure

open Matrix

def rawMatrix (p : ℕ) (rows : List (List ℕ)) : Matrix (Fin 33) (Fin 29) (ZMod p) :=
  fun i j => ((rows.getD i.val []).getD j.val 0 : ℕ)

def rawVector (p n : ℕ) (entries : List ℕ) : Fin n → ZMod p :=
  fun i => (entries.getD i.val 0 : ℕ)

theorem no_solution_from_left_null {R : Type*} [Semiring R] {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n R) (b l : m → R)
    (hA : l ᵥ* A = 0) (hb : l ⬝ᵥ b ≠ 0) :
    ¬ ∃ v, A *ᵥ v = b := by
  rintro ⟨v, hv⟩
  apply hb
  rw [← hv, dotProduct_mulVec, hA, zero_dotProduct]

/-- The Appendix A normalized first-order pressure witness at the prime 73. -/
theorem raw_first_order_73 :
    let v := rawVector 73 29 RawData.firstSolution73
    rawMatrix 73 RawData.first73 *ᵥ v = 0 ∧ v 27 = 3 ∧ v 28 = 41 := by
  decide +kernel

/-- The Appendix A normalized first-order pressure witness at the prime 113. -/
theorem raw_first_order_113 :
    let v := rawVector 113 29 RawData.firstSolution113
    rawMatrix 113 RawData.first113 *ᵥ v = 0 ∧ v 27 = 3 ∧ v 28 = 87 := by
  decide +kernel

theorem raw_left_certificate_73 :
    let l := rawVector 73 33 RawData.left73
    l ᵥ* rawMatrix 73 RawData.second73 = 0 ∧ l ⬝ᵥ rawVector 73 33 RawData.rhs73 = 4 := by
  decide +kernel

theorem raw_left_certificate_113 :
    let l := rawVector 113 33 RawData.left113
    l ᵥ* rawMatrix 113 RawData.second113 = 0 ∧ l ⬝ᵥ rawVector 113 33 RawData.rhs113 = 107 := by
  decide +kernel

theorem raw_doubled_mode_obstructed_73 :
    ¬ ∃ v, rawMatrix 73 RawData.second73 *ᵥ v = rawVector 73 33 RawData.rhs73 :=
  no_solution_from_left_null _ _ _ raw_left_certificate_73.1
    (by rw [raw_left_certificate_73.2]; decide)

theorem raw_doubled_mode_obstructed_113 :
    ¬ ∃ v, rawMatrix 113 RawData.second113 *ᵥ v = rawVector 113 33 RawData.rhs113 :=
  no_solution_from_left_null _ _ _ raw_left_certificate_113.1
    (by rw [raw_left_certificate_113.2]; decide)

end GarrenBoozer.Pressure
