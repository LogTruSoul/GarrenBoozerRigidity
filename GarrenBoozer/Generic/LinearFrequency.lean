import GarrenBoozer.Generic.CircularFrequency
import GarrenBoozer.Generic.DeterminantPoles
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! The shared circular evaluator on a first-order Laurent amplitude.
The square-zero amplitude permits a simple frequency pole in its
linear coefficient. Both doubled linear columns and the nonlinear
column then have the pole order required for the determinant. -/

namespace GarrenBoozer.Generic

open NearAxis LaurentPolynomial

noncomputable section

private abbrev FirstFrequency (K : Type*) [CommRing K] :=
  TrivSqZeroExt (LaurentPolynomial K) (LaurentPolynomial K)

variable {K : Type*} [CommRing K]

private def hasFirstPoleBound (a : FirstFrequency K) : Prop :=
  LaurentOrderAtLeast 0 a.fst ∧ LaurentOrderAtLeast (-1) a.snd

def linearFrequencyAmplitudes (K : Type*) [CommRing K] : Subring (FirstFrequency K) where
  carrier := {a | hasFirstPoleBound a}
  zero_mem' := ⟨LaurentOrderAtLeast.zero _, LaurentOrderAtLeast.zero _⟩
  one_mem' := by
    have h : LaurentOrderAtLeast 0 (1 : LaurentPolynomial K) := by
      simpa only [map_one] using laurentOrderAtLeast_C (1 : K)
    exact ⟨h, LaurentOrderAtLeast.zero _⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  neg_mem' := fun ha => ⟨ha.1.neg, ha.2.neg⟩
  mul_mem' := by
    intro a b ha hb
    change hasFirstPoleBound (a*b)
    refine ⟨ha.1.mul hb.1, ?_⟩
    rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
    exact (ha.1.mul hb.2).add (hb.1.mul ha.2)

def constantLinearFrequency : K →+* linearFrequencyAmplitudes K where
  toFun a := ⟨(C a, 0), laurentOrderAtLeast_C a, LaurentOrderAtLeast.zero _⟩
  map_zero' := by apply Subtype.ext; exact TrivSqZeroExt.ext (map_zero C) rfl
  map_one' := by apply Subtype.ext; exact TrivSqZeroExt.ext (map_one C) rfl
  map_add' a b := by
    apply Subtype.ext
    refine TrivSqZeroExt.ext (map_add C a b) ?_
    change (0 : LaurentPolynomial K) = 0+0
    simp
  map_mul' a b := by
    apply Subtype.ext
    refine TrivSqZeroExt.ext (map_mul C a b) ?_
    change (0 : LaurentPolynomial K) =
      (C a : LaurentPolynomial K) • (0 : LaurentPolynomial K)+
        MulOpposite.op (C b : LaurentPolynomial K) • (0 : LaurentPolynomial K)
    simp

def linearFrequencyAngle (scale : K) : linearFrequencyAmplitudes K →+ linearFrequencyAmplitudes K where
  toFun a := ⟨(0, (C scale*T 1)*a.1.snd), LaurentOrderAtLeast.zero _,
    ((((laurentOrderAtLeast_C scale).mul (laurentOrderAtLeast_T 1)).mul a.2.2).mono (by decide))⟩
  map_zero' := by
    apply Subtype.ext
    exact TrivSqZeroExt.ext rfl (by simp)
  map_add' a b := by
    apply Subtype.ext
    refine TrivSqZeroExt.ext ?_ ?_
    · change (0 : LaurentPolynomial K) = 0+0
      simp
    · change (C scale*T 1)*(a.1.snd+b.1.snd) = (C scale*T 1)*a.1.snd+(C scale*T 1)*b.1.snd
      exact mul_add _ _ _

def circularLinearFrequencyRows {K : Type*} [Field K]
    (x : CircularParameters K) (y : CircularCompletion K) (scale k t : K) : Fin 3 → LaurentPolynomial K :=
  let h₁ : LaurentOrderAtLeast 0 (1 : LaurentPolynomial K) := by
    simpa only [map_one] using laurentOrderAtLeast_C (1 : K)
  let hConst (s : K) := (laurentOrderAtLeast_C s).mono (by decide : (-1 : ℤ) ≤ 0)
  let σ := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/scale
  let curvature : linearFrequencyAmplitudes K := ⟨(1, C k), h₁, hConst k⟩
  let torsion : linearFrequencyAmplitudes K := ⟨(0, C t), LaurentOrderAtLeast.zero _, hConst t⟩
  let curvatureInv : linearFrequencyAmplitudes K := ⟨(1, C (-k)), h₁, hConst (-k)⟩
  let tilt : linearFrequencyAmplitudes K := ⟨(0, C σ*T (-1)), LaurentOrderAtLeast.zero _,
    (laurentOrderAtLeast_C σ).mul (laurentOrderAtLeast_T (-1))⟩
  let D := linearFrequencyAngle scale
  fun j => (circularCompatibilityRows x y constantLinearFrequency D (AddMonoidAlgebra.map D)
    curvature torsion curvatureInv tilt j).1.snd

theorem circularLinearFrequencyRows_simplePole {K : Type*} [Field K]
    (x : CircularParameters K) (y : CircularCompletion K) (scale k t : K) (j : Fin 3) :
    LaurentOrderAtLeast (-1) (circularLinearFrequencyRows x y scale k t j) := by
  unfold circularLinearFrequencyRows
  exact (Subtype.property (p := hasFirstPoleBound) _).2

def circularObstructionMatrix {K : Type*} [Field K]
    (x : CircularParameters K) (y : CircularCompletion K)
    (κ τ κInv σ : forcedFrequencyAmplitudes K) (j : Fin 3) : Fin 3 → LaurentPolynomial K :=
  ![circularLinearFrequencyRows x y 2 1 0 j, circularLinearFrequencyRows x y 2 0 1 j,
    (forcedCircularRows x y κ τ κInv σ j).1.quadratic]

theorem circularObstructionMatrix_clearPole {K : Type*} [Field K]
    (x : CircularParameters K) (y : CircularCompletion K) (κ τ κInv σ : forcedFrequencyAmplitudes K) :
    ∃ q : Polynomial K,
      q.toLaurent = T 3*Pressure.detThree (circularObstructionMatrix x y κ τ κInv σ) := by
  apply doubledDeterminant_clearPole
  intro j i
  fin_cases i
  · exact circularLinearFrequencyRows_simplePole x y 2 1 0 j
  · exact circularLinearFrequencyRows_simplePole x y 2 0 1 j
  · exact forcedCircularRows_quadratic_simplePole x y κ τ κInv σ j

end

end GarrenBoozer.Generic
