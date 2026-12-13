import GarrenBoozer.Generic.CircularEvaluator
import GarrenBoozer.Generic.RiccatiPole

/-! The forced quadratic column can be evaluated in a subring whose
quadratic component has at most a simple frequency pole. The same
triangular evaluator is used for the numerical and symbolic rows. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial NearAxis

noncomputable section

variable {K : Type*} [CommRing K]

def forcedFrequencyAmplitudes (K : Type*) [CommRing K] :
    Subring (AmplitudeTwo (LaurentPolynomial K)) where
  carrier := {a | QuadraticPoleBound a}
  zero_mem' :=
    ⟨LaurentOrderAtLeast.zero _, LaurentOrderAtLeast.zero _, LaurentOrderAtLeast.zero _⟩
  one_mem' := by
    change QuadraticPoleBound (AmplitudeTwo.scalar (C (1 : K)))
    exact ⟨laurentOrderAtLeast_C _, LaurentOrderAtLeast.zero _, LaurentOrderAtLeast.zero _⟩
  add_mem' := fun hp hq => QuadraticPoleBound.add hp hq
  mul_mem' := fun hp hq => QuadraticPoleBound.mul hp hq
  neg_mem' := fun h => ⟨h.1.neg, h.2.1.neg, h.2.2.neg⟩

def constantForcedFrequency : K →+* forcedFrequencyAmplitudes K :=
  (AmplitudeTwo.scalar.comp C).codRestrict (forcedFrequencyAmplitudes K) (fun z => by
    exact ⟨laurentOrderAtLeast_C z, LaurentOrderAtLeast.zero _, LaurentOrderAtLeast.zero _⟩)

def forcedFrequencyAngle : forcedFrequencyAmplitudes K →+ forcedFrequencyAmplitudes K where
  toFun a := ⟨AmplitudeTwo.angle (T 1) a.1, QuadraticPoleBound.angle a.2⟩
  map_zero' := by
    apply Subtype.ext
    apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle]
  map_add' a b := by
    apply Subtype.ext
    apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle, mul_add]

def forcedCircularRows {K : Type*} [Field K] (x : CircularParameters K) (y : CircularCompletion K)
    (κ τ κInv σ : forcedFrequencyAmplitudes K) : Fin 3 → forcedFrequencyAmplitudes K :=
  circularCompatibilityRows x y constantForcedFrequency forcedFrequencyAngle
    (AddMonoidAlgebra.map forcedFrequencyAngle) κ τ κInv σ

theorem forcedCircularRows_quadratic_simplePole {K : Type*} [Field K]
    (x : CircularParameters K) (y : CircularCompletion K)
    (κ τ κInv σ : forcedFrequencyAmplitudes K) (j : Fin 3) :
    LaurentOrderAtLeast (-1) ((forcedCircularRows x y κ τ κInv σ j).1.quadratic) :=
  (forcedCircularRows x y κ τ κInv σ j).2.2.2

/-- On the polarization of the paper, the actual inputs obtained by
solving the Riccati equation belong to the same subring. -/
theorem forcedCircularInputs_poleBounds {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.Regular) (A B σ σ₂ : LaurentPolynomial K)
    (hA : LaurentOrderAtLeast (-1) A) (hB : LaurentOrderAtLeast (-1) B)
    (hLinear : (riccatiModeResidual (T 1) (C x.eta) (C x.w) (C x.currentTwo)
      (T 2*B) 0 (-(T 2*A)) 0 σ σ₂).coeff 1 = 0)
    (hQuadratic : (riccatiModeResidual (T 1) (C x.eta) (C x.w) (C x.currentTwo)
      (T 2*B) 0 (-(T 2*A)) 0 σ σ₂).coeff 2 = 0) :
    let κ : AmplitudeTwo (LaurentPolynomial K) := ⟨1, T 2*B, 0⟩
    let τ : AmplitudeTwo (LaurentPolynomial K) := ⟨0, -(T 2*A), 0⟩
    QuadraticPoleBound κ ∧ QuadraticPoleBound τ ∧
      QuadraticPoleBound (amplitudeInverse κ 1) ∧ QuadraticPoleBound ⟨0, σ, σ₂⟩ := by
  intro κ τ
  obtain ⟨hk, ht⟩ := canonicalPolarization_hasPositiveOrder hA hB
  obtain ⟨hσ, hσ₂⟩ := riccati_variations_poleBound x.eta x.w x.currentTwo _ _ σ σ₂
    (circularParameters_riccati x hx) hk ht hLinear hQuadratic
  have hOne : LaurentOrderAtLeast 0 (1 : LaurentPolynomial K) := by
    simpa only [map_one] using laurentOrderAtLeast_C (1 : K)
  have hκ : QuadraticPoleBound κ :=
    ⟨hOne, hk.mono (by decide), LaurentOrderAtLeast.zero _⟩
  have hτ : QuadraticPoleBound τ :=
    ⟨LaurentOrderAtLeast.zero _, ht.mono (by decide), LaurentOrderAtLeast.zero _⟩
  exact ⟨hκ, hτ, hκ.inverse hOne, LaurentOrderAtLeast.zero _, hσ, hσ₂⟩

end

end GarrenBoozer.Generic
