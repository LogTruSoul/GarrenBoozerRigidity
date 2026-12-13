import GarrenBoozer.Pressure.ObstructionCoefficients
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact Bézout certificate for the pressure quartic and the primitive remainder. -/

namespace GarrenBoozer.Pressure

def addCoeffs (add : A → A → A) : List A → List A → List A
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => add x y :: addCoeffs add xs ys

def mulCoeffs (zero : A) (add mul : A → A → A) : List A → List A → List A
  | [], _ => []
  | x :: xs, ys => addCoeffs add (ys.map (mul x)) (zero :: mulCoeffs zero add mul xs ys)

/-- Ascending coefficient lists are evaluated by Horner's rule. -/
def evalCoeffs [Semiring R] (lift : A → R) (x : R) : List A → R
  | [] => 0
  | a :: as => lift a + x * evalCoeffs lift x as

theorem evalCoeffs_add [CommRing R] (lift : A → R) (x : R) (add : A → A → A)
    (hadd : ∀ a b, lift (add a b) = lift a + lift b) (as bs : List A) :
    evalCoeffs lift x (addCoeffs add as bs) = evalCoeffs lift x as + evalCoeffs lift x bs := by
  induction as generalizing bs with
  | nil => simp [evalCoeffs, addCoeffs]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffs, evalCoeffs]
    | cons b bs => simp only [addCoeffs, evalCoeffs, hadd, ih]; ring

theorem evalCoeffs_map_mul [CommRing R] (lift : A → R) (x : R) (mul : A → A → A)
    (hmul : ∀ a b, lift (mul a b) = lift a * lift b) (a : A) (bs : List A) :
    evalCoeffs lift x (bs.map (mul a)) = lift a * evalCoeffs lift x bs := by
  induction bs with
  | nil => simp [evalCoeffs]
  | cons b bs ih => simp only [List.map_cons, evalCoeffs, hmul, ih]; ring

theorem evalCoeffs_mul [CommRing R] (lift : A → R) (x : R) (zero : A)
    (add mul : A → A → A) (hz : lift zero = 0)
    (hadd : ∀ a b, lift (add a b) = lift a + lift b)
    (hmul : ∀ a b, lift (mul a b) = lift a * lift b) (as bs : List A) :
    evalCoeffs lift x (mulCoeffs zero add mul as bs) = evalCoeffs lift x as * evalCoeffs lift x bs := by
  induction as with
  | nil => simp [mulCoeffs, evalCoeffs]
  | cons a as ih =>
    rw [mulCoeffs, evalCoeffs_add _ _ _ hadd, evalCoeffs_map_mul _ _ _ hmul]
    simp only [evalCoeffs, hz, zero_add, ih]
    ring

theorem evalCoeffs_map [Semiring R] [Semiring S] (f : R →+* S) (lift : A → R)
    (x : R) (as : List A) :
    f (evalCoeffs lift x as) = evalCoeffs (fun a => f (lift a)) (f x) as := by
  induction as with
  | nil => simp [evalCoeffs]
  | cons a as ih => simp [evalCoeffs, ih]

private theorem evalCoeffs_eq_of_mem [Semiring R] (f g : A → R) (x : R) (as : List A)
    (h : ∀ a ∈ as, f a = g a) : evalCoeffs f x as = evalCoeffs g x as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [evalCoeffs, evalCoeffs, h a (by simp), ih fun b hb => h b (by simp [hb])]

private theorem evalCoeffs_zero [Semiring R] (f : A → R) (x : R) (as : List A)
    (h : ∀ a ∈ as, f a = 0) : evalCoeffs f x as = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [evalCoeffs, h a (by simp), ih fun b hb => h b (by simp [hb]), mul_zero, zero_add]

def evalInt [CommRing R] (x : R) (p : List ℤ) : R :=
  evalCoeffs (Int.castRingHom R) x p

theorem evalInt_add [CommRing R] (x : R) (p q : List ℤ) :
    evalInt x (addCoeffs (· + ·) p q) = evalInt x p + evalInt x q :=
  evalCoeffs_add _ _ _ (map_add _) _ _

theorem evalInt_mul [CommRing R] (x : R) (p q : List ℤ) :
    evalInt x (mulCoeffs 0 (· + ·) (· * ·) p q) = evalInt x p * evalInt x q :=
  evalCoeffs_mul _ _ _ _ _ (map_zero _) (map_add _) (map_mul _) _ _

def evalBivariate [CommRing R] (c x : R) (p : List (List ℤ)) : R :=
  evalCoeffs (evalInt x) c p

def addBiv : List (List ℤ) → List (List ℤ) → List (List ℤ) :=
  addCoeffs (addCoeffs (· + ·))

def mulBiv : List (List ℤ) → List (List ℤ) → List (List ℤ) :=
  mulCoeffs [] (addCoeffs (· + ·)) (mulCoeffs 0 (· + ·) (· * ·))

theorem evalBivariate_add [CommRing R] (c x : R) (p q : List (List ℤ)) :
    evalBivariate c x (addBiv p q) = evalBivariate c x p + evalBivariate c x q :=
  evalCoeffs_add _ _ _ (evalInt_add _) _ _

theorem evalBivariate_mul [CommRing R] (c x : R) (p q : List (List ℤ)) :
    evalBivariate c x (mulBiv p q) = evalBivariate c x p * evalBivariate c x q :=
  evalCoeffs_mul (evalInt x) c ([] : List ℤ) _ _ rfl (evalInt_add x) (evalInt_mul x) p q

theorem evalBivariate_zero [CommRing R] (c x : R) (p : List (List ℤ))
    (h : p.all (fun row => row.all (· == 0)) = true) : evalBivariate c x p = 0 := by
  apply evalCoeffs_zero
  intro row hrow
  apply evalCoeffs_zero
  intro a ha
  have ha0 := List.all_eq_true.mp (List.all_eq_true.mp h row hrow) a ha
  simp_all

open Coefficients

def resonanceQuartic [CommRing R] (c x : R) : R := evalBivariate c x quartic

def obstructionRemainder [CommRing R] (c x : R) : R :=
  evalBivariate c x primitiveRemainder

def pressureH23 [CommRing R] (x : R) : R := evalInt x h23

theorem resonanceQuartic_formula [CommRing R] (c x : R) :
    resonanceQuartic c x =
      448084224 * c ^ 4 + (74680704 * x + 1059754752) * c ^ 3 +
      (-18670176 * x ^ 2 + 143138016 * x + 866293344) * c ^ 2 +
      (1555848 * x ^ 2 + 72306360 * x + 278609520) * c +
      (1166886 * x ^ 3 + 4244184 * x ^ 2 + 6728862 * x + 26094521) := by
  simp [resonanceQuartic, evalBivariate, evalInt, evalCoeffs, quartic]
  ring

def powCoeffs (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulCoeffs 0 (· + ·) (· * ·) (powCoeffs p n) p

theorem evalInt_pow [CommRing R] (x : R) (p : List ℤ) (n : ℕ) :
    evalInt x (powCoeffs p n) = evalInt x p ^ n := by
  induction n with
  | zero => simp [powCoeffs, evalInt, evalCoeffs]
  | succ n ih => rw [powCoeffs, pow_succ, evalInt_mul, ih]

private def rhsCoeffs : List ℤ :=
  mulCoeffs 0 (· + ·) (· * ·)
    (mulCoeffs 0 (· + ·) (· * ·) (powCoeffs [0, 1] 8) (powCoeffs [4, 7] 12)) h23

private def certificateDifference : List (List ℤ) :=
  addBiv
    (addBiv (mulBiv bezoutA quartic) (mulBiv bezoutB primitiveRemainder))
    [(rhsCoeffs.map (fun a => -resultantScale * a))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem certificateDifference_zero :
    certificateDifference.all (fun row => row.all (· == 0)) = true := by decide

theorem pressure_bezout [CommRing R] (c x : R) :
    evalBivariate c x bezoutA * resonanceQuartic c x +
      evalBivariate c x bezoutB * obstructionRemainder c x =
        (resultantScale : R) * x ^ 8 * (7 * x + 4) ^ 12 * pressureH23 x := by
  have h := evalBivariate_zero c x certificateDifference certificateDifference_zero
  rw [certificateDifference, evalBivariate_add, evalBivariate_add, evalBivariate_mul,
    evalBivariate_mul] at h
  have hr : evalBivariate c x [rhsCoeffs.map (fun a => -resultantScale * a)] =
      -(resultantScale : R) * (x ^ 8 * (7 * x + 4) ^ 12 * pressureH23 x) := by
    unfold evalBivariate
    simp only [evalCoeffs, mul_zero, add_zero]
    unfold evalInt
    rw [evalCoeffs_map_mul _ _ (· * ·) (map_mul _) (-resultantScale)]
    change ((-resultantScale : ℤ) : R) * evalInt x rhsCoeffs = _
    rw [Int.cast_neg, rhsCoeffs, evalInt_mul, evalInt_mul, evalInt_pow, evalInt_pow]
    simp [pressureH23, evalInt, evalCoeffs, add_comm, mul_comm]
  rw [hr] at h
  unfold resonanceQuartic obstructionRemainder
  linear_combination h

private def h23Residues : List (ZMod 17) :=
  [2, 0, 3, 8, 12, 3, 14, 4, 6, 15, 4, 2, 15, 13, 12, 9, 3, 5, 2, 2, 9, 5, 2, 15]

private theorem h23_coefficients_mod_17 : h23.map (Int.castRingHom (ZMod 17)) = h23Residues :=
  by decide

theorem evalCoeffs_map_input [Semiring R] (f : A → B) (g : B → R) (x : R) (as : List A) :
    evalCoeffs g x (as.map f) = evalCoeffs (g ∘ f) x as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [evalCoeffs, ih]

theorem pressureH23_mod_17 (x : ZMod 17) : pressureH23 x = evalCoeffs id x h23Residues := by
  rw [← h23_coefficients_mod_17, evalCoeffs_map_input]
  rfl

theorem pressureH23_mod_17_no_root (x : ZMod 17) : pressureH23 x ≠ 0 := by
  rw [pressureH23_mod_17]
  fin_cases x <;> decide

theorem pressureH23_integer_no_root (x : ℤ) : pressureH23 x ≠ 0 := by
  intro hx
  have h := congrArg (Int.castRingHom (ZMod 17)) hx
  rw [map_zero] at h
  apply pressureH23_mod_17_no_root (x : ZMod 17)
  unfold pressureH23 evalInt at h ⊢
  rw [evalCoeffs_map] at h
  simpa using h

theorem pressure_obstruction_remainder_nonzero (c : ℝ) (x : ℤ) (hx : 4 ≤ x)
    (hp : resonanceQuartic c (x : ℝ) = 0) : obstructionRemainder c (x : ℝ) ≠ 0 := by
  intro hr
  have h := pressure_bezout c (x : ℝ)
  rw [hp, hr, mul_zero, mul_zero, add_zero] at h
  have hscale : (resultantScale : ℝ) ≠ 0 := by norm_num [resultantScale]
  have hxR : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx0 : (x : ℝ) ≠ 0 := by linarith
  have hx7 : 7 * (x : ℝ) + 4 ≠ 0 := by linarith
  have hH : pressureH23 (x : ℝ) ≠ 0 := by
    have hs : ((pressureH23 x : ℤ) : ℝ) = pressureH23 (x : ℝ) := by
      unfold pressureH23 evalInt
      change (Int.castRingHom ℝ) (evalCoeffs (Int.castRingHom ℤ) x h23) = _
      rw [evalCoeffs_map]
      congr 1
    rw [← hs]
    exact_mod_cast pressureH23_integer_no_root x
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hscale (pow_ne_zero _ hx0))
    (pow_ne_zero _ hx7)) hH) h.symm

def negBiv (p : List (List ℤ)) : List (List ℤ) := p.map fun row => row.map (- ·)

def subBiv (p q : List (List ℤ)) : List (List ℤ) := addBiv p (negBiv q)

theorem evalInt_neg [CommRing R] (x : R) (p : List ℤ) :
    evalInt x (p.map (- ·)) = -evalInt x p := by
  induction p with
  | nil => simp [evalInt, evalCoeffs]
  | cons a p ih =>
    unfold evalInt at ih ⊢
    simp only [List.map_cons, evalCoeffs, map_neg, ih]
    ring

theorem evalBivariate_neg [CommRing R] (c x : R) (p : List (List ℤ)) :
    evalBivariate c x (negBiv p) = -evalBivariate c x p := by
  induction p with
  | nil => simp [negBiv, evalBivariate, evalCoeffs]
  | cons a p ih =>
    unfold evalBivariate at ih ⊢
    simp only [negBiv, List.map_cons, evalCoeffs, evalInt_neg,
      show evalCoeffs (evalInt x) c (List.map (List.map (- ·)) p) = _ from ih]
    ring

theorem evalBivariate_sub [CommRing R] (c x : R) (p q : List (List ℤ)) :
    evalBivariate c x (subBiv p q) = evalBivariate c x p - evalBivariate c x q := by
  rw [subBiv, evalBivariate_add, evalBivariate_neg, sub_eq_add_neg]

def pressureTNum [CommRing R] (c x : R) : R := evalBivariate c x tNum

def pressureTDen [CommRing R] (c x : R) : R := evalBivariate c x tDen

def pressureT [Field R] (c x : R) : R := pressureTNum c x / pressureTDen c x

theorem pressureTDen_formula [CommRing R] (c x : R) :
    pressureTDen c x = 42336 * (7 * x + 4) := by
  simp [pressureTDen, evalBivariate, evalInt, evalCoeffs, tDen]
  ring

theorem pressureTNum_formula [CommRing R] (c x : R) :
    pressureTNum c x = -(5334336 * c ^ 3 + (592704 * x + 9716112) * c ^ 2 +
      (444528 * x ^ 2 - 2870028 * x + 2681196) * c +
      436590 * x ^ 2 - 2449167 * x - 997489) := by
  simp [pressureTNum, evalBivariate, evalInt, evalCoeffs, tNum]
  ring

def linearRowPart (j h : Fin 2) : List (List ℤ) :=
  ((linearRows.getD j.val []).getD h.val [])

/-- Cubic rows of the ancillary recurrence evaluated on `d²(B,-A)`, with `d²=-x`. -/
def stagedLinearRows [Field R] (c x t : R) (j : Fin 2) : R :=
  (evalBivariate c x (linearRowPart j 0) + t * evalBivariate c x (linearRowPart j 1)) /
    (linearScale : R)

theorem stagedLinearRows_first (c x t : ℝ) (hx : 4 ≤ x) :
    stagedLinearRows c x t 0 = (-x) * (-96 * (7 * x + 4) / 7) * (t - pressureT c x) := by
  have hx7 : 7 * x + 4 ≠ 0 := by linarith
  unfold stagedLinearRows pressureT
  rw [pressureTDen_formula, pressureTNum_formula]
  simp [linearScale, linearRowPart, linearRows, evalBivariate, evalInt, evalCoeffs]
  field_simp [hx7]
  ring

theorem stagedLinearRows_second_at_pressureT (c x : ℝ) (hx : 4 ≤ x) :
    stagedLinearRows c x (pressureT c x) 1 =
      (-x) * resonanceQuartic c x / (27783 * (7 * x + 4)) := by
  have hx7 : 7 * x + 4 ≠ 0 := by linarith
  unfold stagedLinearRows pressureT
  rw [pressureTDen_formula, pressureTNum_formula, resonanceQuartic_formula]
  simp [linearScale, linearRowPart, linearRows, evalBivariate, evalInt, evalCoeffs]
  field_simp [hx7]
  ring

theorem staged_linear_resonance_iff (c x t : ℝ) (hx : 4 ≤ x) :
    (∀ j, stagedLinearRows c x t j = 0) ↔ t = pressureT c x ∧ resonanceQuartic c x = 0 := by
  have hx0 : -x ≠ 0 := by linarith
  have hfactor : -96 * (7 * x + 4) / 7 ≠ 0 := by linarith
  have hx7 : 27783 * (7 * x + 4) ≠ 0 := by linarith
  constructor
  · intro h
    have h0 := h 0
    rw [stagedLinearRows_first c x t hx] at h0
    have hT := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hx0 hfactor))
    have h1 := h 1
    rw [hT, stagedLinearRows_second_at_pressureT c x hx] at h1
    exact ⟨hT, (mul_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hx7)).resolve_left hx0⟩
  · rintro ⟨rfl, hP⟩ j
    fin_cases j
    · change stagedLinearRows c x (pressureT c x) 0 = 0
      rw [stagedLinearRows_first c x (pressureT c x) hx, sub_self, mul_zero]
    · change stagedLinearRows c x (pressureT c x) 1 = 0
      rw [stagedLinearRows_second_at_pressureT c x hx, hP, mul_zero, zero_div]

theorem resonanceQuartic_at_zero_torsion_coefficient (x : ℝ) :
    resonanceQuartic (-43 / 84 : ℝ) x = 1134 * (7 * x + 4) ^ 2 * (21 * x - 50) := by
  rw [resonanceQuartic_formula]
  ring

theorem pressure_torsion_coefficient_ne_zero (c x : ℝ) (hx : 4 ≤ x)
    (hP : resonanceQuartic c x = 0) : 2 * (84 * c + 43) / 7 ≠ 0 := by
  intro hc
  have hc0 : c = -43 / 84 := by linarith
  rw [hc0, resonanceQuartic_at_zero_torsion_coefficient] at hP
  have hpos : 0 < 1134 * (7 * x + 4) ^ 2 * (21 * x - 50) := by
    have hleft : 0 < 7 * x + 4 := by linarith
    have hright : 0 < 21 * x - 50 := by linarith
    positivity
  exact (ne_of_gt hpos) hP

def columnScale (i : Fin 3) : ℤ := columnScales.getD i.val 0

def entryPart (i j h : Fin 3) : List (List ℤ) :=
  (((columnEntries.getD i.val []).getD j.val []).getD h.val [])

/-- Columns extracted from the staged recurrence, after replacing even powers of `d` by powers
of `-x`. The first index chooses `K(2d)`, `S(2d)`, or `f`, and the second chooses the row. -/
def stagedDoubledColumns [Field R] (c x t : R) (i j : Fin 3) : R :=
  (evalBivariate c x (entryPart i j 0) + t * evalBivariate c x (entryPart i j 1)) /
    (columnScale i : R)

def detThree [CommRing R] (m : Fin 3 → Fin 3 → R) : R :=
  m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) -
    m 1 0 * (m 0 1 * m 2 2 - m 0 2 * m 2 1) +
    m 2 0 * (m 0 1 * m 1 2 - m 0 2 * m 1 1)

def clearedEntry (i j : Fin 3) : List (List ℤ) :=
  addBiv (mulBiv tDen (entryPart i j 0)) (mulBiv tNum (entryPart i j 1))

private def determinantBiv (m : Fin 3 → Fin 3 → List (List ℤ)) : List (List ℤ) :=
  addBiv
    (subBiv (mulBiv (m 0 0) (subBiv (mulBiv (m 1 1) (m 2 2)) (mulBiv (m 1 2) (m 2 1))))
      (mulBiv (m 1 0) (subBiv (mulBiv (m 0 1) (m 2 2)) (mulBiv (m 0 2) (m 2 1)))))
    (mulBiv (m 2 0) (subBiv (mulBiv (m 0 1) (m 1 2)) (mulBiv (m 0 2) (m 1 1))))

private theorem evalDeterminantBiv [CommRing R] (c x : R)
    (m : Fin 3 → Fin 3 → List (List ℤ)) :
    evalBivariate c x (determinantBiv m) = detThree (fun i j => evalBivariate c x (m i j)) := by
  simp only [determinantBiv, evalBivariate_add, evalBivariate_sub, evalBivariate_mul, detThree]

private def determinantDifference : List (List ℤ) :=
  subBiv (determinantBiv clearedEntry) <|
    addBiv (mulBiv [[determinantScale]] (mulBiv tDen primitiveRemainder))
      (mulBiv determinantQuotient quartic)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem determinantDifference_zero :
    determinantDifference.all (fun row => row.all (· == 0)) = true := by decide +kernel

theorem cleared_staged_determinant_remainder [CommRing R] (c x : R) :
    detThree (fun i j => evalBivariate c x (clearedEntry i j)) =
      (determinantScale : R) * (pressureTDen c x * obstructionRemainder c x) +
        evalBivariate c x determinantQuotient * resonanceQuartic c x := by
  have h := evalBivariate_zero c x determinantDifference determinantDifference_zero
  rw [determinantDifference, evalBivariate_sub, evalDeterminantBiv, evalBivariate_add,
    evalBivariate_mul, evalBivariate_mul, evalBivariate_mul, sub_eq_zero] at h
  simpa [resonanceQuartic, obstructionRemainder, pressureTDen, evalBivariate, evalInt, evalCoeffs]
    using h

theorem evalClearedEntry (c x : ℝ) (hden : pressureTDen c x ≠ 0) (i j : Fin 3) :
    evalBivariate c x (clearedEntry i j) =
      ((columnScale i : ℝ) * pressureTDen c x) * stagedDoubledColumns c x (pressureT c x) i j := by
  have hscale : (columnScale i : ℝ) ≠ 0 := by
    fin_cases i <;> norm_num [columnScale, columnScales]
  rw [clearedEntry, evalBivariate_add, evalBivariate_mul, evalBivariate_mul]
  unfold stagedDoubledColumns pressureT pressureTNum pressureTDen at *
  field_simp

theorem staged_doubledMode_determinant_nonzero (c : ℝ) (x : ℤ) (hx : 4 ≤ x)
    (hp : resonanceQuartic c (x : ℝ) = 0) :
    detThree (stagedDoubledColumns c (x : ℝ) (pressureT c (x : ℝ))) ≠ 0 := by
  intro hd
  have hxR : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hden : pressureTDen c (x : ℝ) ≠ 0 := by
    rw [pressureTDen_formula]
    nlinarith
  have h := cleared_staged_determinant_remainder c (x : ℝ)
  rw [hp, mul_zero, add_zero] at h
  have hclear : detThree (fun i j => evalBivariate c (x : ℝ) (clearedEntry i j)) =
      ((columnScale 0 : ℝ) * pressureTDen c (x : ℝ)) *
      ((columnScale 1 : ℝ) * pressureTDen c (x : ℝ)) *
      ((columnScale 2 : ℝ) * pressureTDen c (x : ℝ)) *
      detThree (stagedDoubledColumns c (x : ℝ) (pressureT c (x : ℝ))) := by
    simp only [evalClearedEntry c (x : ℝ) hden, detThree]
    ring
  rw [hclear, hd, mul_zero] at h
  have hn : (determinantScale : ℝ) ≠ 0 := by norm_num [determinantScale]
  exact (mul_ne_zero hn (mul_ne_zero hden (pressure_obstruction_remainder_nonzero c x hx hp)))
    h.symm

theorem detThree_map [CommRing R] [CommRing S] (f : R →+* S) (m : Fin 3 → Fin 3 → R) :
    f (detThree m) = detThree (fun i j => f (m i j)) := by
  simp [detThree]

theorem doubledMode_no_solution_of_det_ne_zero (M : Fin 3 → Fin 3 → ℂ) (hdet : detThree M ≠ 0)
    (amp k₂ t₂ : ℂ) (hAmp : amp ≠ 0) :
    ¬ ∀ j, M 0 j * k₂ + M 1 j * t₂ + amp ^ 2 * M 2 j = 0 := by
  intro h
  have he : ∀ j, M 2 j = -(M 0 j * k₂ + M 1 j * t₂) / amp ^ 2 := by
    intro j
    apply (eq_div_iff (pow_ne_zero 2 hAmp)).2
    linear_combination h j
  apply hdet
  simp only [detThree, he]
  ring

theorem staged_doubledMode_no_solution (c : ℝ) (x : ℤ) (hx : 4 ≤ x)
    (hp : resonanceQuartic c (x : ℝ) = 0) (amp k₂ t₂ : ℂ) (hAmp : amp ≠ 0) :
    let A := stagedDoubledColumns c (x : ℝ) (pressureT c (x : ℝ))
    let M (i j : Fin 3) : ℂ := Complex.ofRealHom (A i j)
    ¬ ∀ j, M 0 j * k₂ + M 1 j * t₂ + amp ^ 2 * M 2 j = 0 := by
  intro A M
  apply doubledMode_no_solution_of_det_ne_zero M _ amp k₂ t₂ hAmp
  change detThree (fun i j => Complex.ofRealHom (A i j)) ≠ 0
  rw [← detThree_map]
  exact Complex.ofReal_ne_zero.mpr (staged_doubledMode_determinant_nonzero c x hx hp)

end GarrenBoozer.Pressure
