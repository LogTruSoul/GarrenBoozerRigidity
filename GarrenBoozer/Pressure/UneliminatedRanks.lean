import GarrenBoozer.Pressure.Uneliminated
import GarrenBoozer.Pressure.UneliminatedRankData
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank certificates for the four uneliminated linear systems in Appendix A.
A column selection has a checked left inverse, and its columns span the
original matrix. Both identities are verified using natural residues. -/

namespace GarrenBoozer.Pressure

open Matrix

private def entries {m n : ℕ} (data : List (List ℕ)) : Fin m → Fin n → ℕ :=
  fun i j => (data.getD i.val []).getD j.val 0

private def liftEntries (p : ℕ) {m n : ℕ} (A : Fin m → Fin n → ℕ) :
    Matrix (Fin m) (Fin n) (ZMod p) :=
  fun i j => A i j

private def pivotIndices (n r : ℕ) [NeZero n] (data : List ℕ) : Fin r → Fin n :=
  fun j => ⟨(data.getD j.val 0) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- The right-hand side appended as the last column of the raw system. -/
def rawAugmentedMatrix {K : Type*} (A : Matrix (Fin 33) (Fin 29) K) (b : Fin 33 → K) :
    Matrix (Fin 33) (Fin 30) K := fun i => Fin.lastCases (b i) (A i)

private theorem augment_eq_lift {p : ℕ} (A : Fin 33 → Fin 29 → ℕ) (b : Fin 33 → ℕ) :
    rawAugmentedMatrix (liftEntries p A) (fun i => (b i : ZMod p)) =
      liftEntries p (rawAugmentedMatrix A b) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [rawAugmentedMatrix, Fin.lastCases_last, liftEntries]
  · simp only [rawAugmentedMatrix, Fin.lastCases_castSucc, liftEntries]

private def productEntry {m n q : ℕ} (A : Fin m → Fin q → ℕ) (B : Fin q → Fin n → ℕ)
    (i : Fin m) (j : Fin n) : ℕ :=
  (List.ofFn fun k => A i k * B k j).sum

private def verifiesProduct (p : ℕ) {m n q : ℕ}
    (A : Fin m → Fin q → ℕ) (B : Fin q → Fin n → ℕ) (C : Fin m → Fin n → ℕ) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange n).all fun j => productEntry A B i j % p == C i j % p

private theorem liftEntries_mul_of_check {p m n q : ℕ}
    {A : Fin m → Fin q → ℕ} {B : Fin q → Fin n → ℕ} {C : Fin m → Fin n → ℕ}
    (check : verifiesProduct p A B C = true) :
    liftEntries p A * liftEntries p B = liftEntries p C := by
  ext i j
  have hrow := List.all_eq_true.mp check i (by simp)
  have hentry := beq_iff_eq.mp (List.all_eq_true.mp hrow j (by simp))
  have hcast := (ZMod.natCast_eq_natCast_iff (productEntry A B i j) (C i j) p).2 hentry
  change (liftEntries p A * liftEntries p B) i j = (C i j : ZMod p)
  rw [← hcast, productEntry, List.sum_ofFn, Nat.cast_sum, Matrix.mul_apply]
  simp [liftEntries, Nat.cast_mul]

private theorem rank_from_factorization {K : Type*} [Field K] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (pivots : Fin r → Fin n)
    (L : Matrix (Fin r) (Fin m) K) (V : Matrix (Fin r) (Fin n) K)
    (hL : L * A.submatrix id pivots = 1) (hV : A.submatrix id pivots * V = A) :
    A.rank = r := by
  apply le_antisymm
  · rw [← hV]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · calc
      r = (1 : Matrix (Fin r) (Fin r) K).rank := by simp [rank_one]
      _ = (L * A.submatrix id pivots).rank := by rw [hL]
      _ ≤ (A.submatrix id pivots).rank := rank_mul_le_right _ _
      _ ≤ A.rank := rank_submatrix_le _ _ _

private def selectColumns {m n r : ℕ} (A : Fin m → Fin n → ℕ) (pivots : Fin r → Fin n) :
    Fin m → Fin r → ℕ := fun i j => A i (pivots j)

private def identityEntries (r : ℕ) : Fin r → Fin r → ℕ :=
  fun i j => if i = j then 1 else 0

private theorem rank_of_checks {p m n r : ℕ} [Fact (Nat.Prime p)]
    (A : Fin m → Fin n → ℕ) (pivots : Fin r → Fin n)
    (L : Fin r → Fin m → ℕ) (V : Fin r → Fin n → ℕ)
    (left : verifiesProduct p L (selectColumns A pivots) (identityEntries r) = true)
    (right : verifiesProduct p (selectColumns A pivots) V A = true) :
    (liftEntries p A).rank = r := by
  have hleft := liftEntries_mul_of_check left
  have hright := liftEntries_mul_of_check right
  have hIdentity : liftEntries p (identityEntries r) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, liftEntries, identityEntries, Matrix.one_apply]
  exact rank_from_factorization (liftEntries p A) pivots (liftEntries p L) (liftEntries p V)
    (hleft.trans hIdentity) hright

theorem raw_first_rank_73 :
    (rawMatrix 73 RawData.first73).rank = 28 := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  exact rank_of_checks (entries RawData.first73)
    (pivotIndices 29 28 RawRankData.first73Pivots)
    (entries RawRankData.first73Left) (entries RawRankData.first73Right)
    (by decide +kernel) (by decide +kernel)

theorem raw_first_augmented_rank_73 :
    (rawAugmentedMatrix (rawMatrix 73 RawData.first73) 0).rank = 28 := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  change (rawAugmentedMatrix (liftEntries 73 (entries RawData.first73))
    (fun i => (((0 : Fin 33 → ℕ) i : ℕ) : ZMod 73))).rank = 28
  rw [augment_eq_lift]
  exact rank_of_checks (rawAugmentedMatrix (entries RawData.first73) 0)
    (pivotIndices 30 28 RawRankData.firstAug73Pivots)
    (entries RawRankData.firstAug73Left) (entries RawRankData.firstAug73Right)
    (by decide +kernel) (by decide +kernel)

theorem raw_second_rank_73 :
    (rawMatrix 73 RawData.second73).rank = 29 := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  exact rank_of_checks (entries RawData.second73)
    (pivotIndices 29 29 RawRankData.second73Pivots)
    (entries RawRankData.second73Left) (entries RawRankData.second73Right)
    (by decide +kernel) (by decide +kernel)

theorem raw_second_augmented_rank_73 :
    (rawAugmentedMatrix (rawMatrix 73 RawData.second73) (rawVector 73 33 RawData.rhs73)).rank = 30 := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  let rhs : Fin 33 → ℕ := fun i => RawData.rhs73.getD i.val 0
  change (rawAugmentedMatrix (liftEntries 73 (entries RawData.second73))
    (fun i => (rhs i : ZMod 73))).rank = 30
  rw [augment_eq_lift]
  exact rank_of_checks (rawAugmentedMatrix (entries RawData.second73) rhs)
    (pivotIndices 30 30 RawRankData.secondAug73Pivots)
    (entries RawRankData.secondAug73Left) (entries RawRankData.secondAug73Right)
    (by decide +kernel) (by decide +kernel)

theorem raw_first_rank_113 :
    (rawMatrix 113 RawData.first113).rank = 28 := by
  let _ : Fact (Nat.Prime 113) := ⟨by decide⟩
  exact rank_of_checks (entries RawData.first113)
    (pivotIndices 29 28 RawRankData.first113Pivots)
    (entries RawRankData.first113Left) (entries RawRankData.first113Right)
    (by decide +kernel) (by decide +kernel)

theorem raw_first_augmented_rank_113 :
    (rawAugmentedMatrix (rawMatrix 113 RawData.first113) 0).rank = 28 := by
  let _ : Fact (Nat.Prime 113) := ⟨by decide⟩
  change (rawAugmentedMatrix (liftEntries 113 (entries RawData.first113))
    (fun i => (((0 : Fin 33 → ℕ) i : ℕ) : ZMod 113))).rank = 28
  rw [augment_eq_lift]
  exact rank_of_checks (rawAugmentedMatrix (entries RawData.first113) 0)
    (pivotIndices 30 28 RawRankData.firstAug113Pivots)
    (entries RawRankData.firstAug113Left) (entries RawRankData.firstAug113Right)
    (by decide +kernel) (by decide +kernel)

theorem raw_second_rank_113 :
    (rawMatrix 113 RawData.second113).rank = 29 := by
  let _ : Fact (Nat.Prime 113) := ⟨by decide⟩
  exact rank_of_checks (entries RawData.second113)
    (pivotIndices 29 29 RawRankData.second113Pivots)
    (entries RawRankData.second113Left) (entries RawRankData.second113Right)
    (by decide +kernel) (by decide +kernel)

theorem raw_second_augmented_rank_113 :
    (rawAugmentedMatrix (rawMatrix 113 RawData.second113) (rawVector 113 33 RawData.rhs113)).rank = 30 := by
  let _ : Fact (Nat.Prime 113) := ⟨by decide⟩
  let rhs : Fin 33 → ℕ := fun i => RawData.rhs113.getD i.val 0
  change (rawAugmentedMatrix (liftEntries 113 (entries RawData.second113))
    (fun i => (rhs i : ZMod 113))).rank = 30
  rw [augment_eq_lift]
  exact rank_of_checks (rawAugmentedMatrix (entries RawData.second113) rhs)
    (pivotIndices 30 30 RawRankData.secondAug113Pivots)
    (entries RawRankData.secondAug113Left) (entries RawRankData.secondAug113Right)
    (by decide +kernel) (by decide +kernel)

end GarrenBoozer.Pressure
