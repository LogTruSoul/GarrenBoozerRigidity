import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Real.Basic

namespace GarrenBoozer.Generic

open PrimeSpectrum

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A cleared denominator or determinant gives a dense principal open of an
integral affine coordinate ring as soon as it is a nonzero element. -/
theorem principalOpen_dense (f : R) (hf : f ≠ 0) :
    IsOpen (basicOpen f : Set (PrimeSpectrum R)) ∧ Dense (basicOpen f : Set (PrimeSpectrum R)) := by
  refine ⟨isOpen_basicOpen, isOpen_basicOpen.dense ?_⟩
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, (mem_basicOpen f _).mpr ?_⟩
  simpa using hf

/-- Several charts defined without reference to a toroidal mode give one open
set. It suffices to show that one of the defining polynomials is nonzero. -/
theorem chartUnion_open_dense {ι : Type*} (f : ι → R) (h : ∃ i, f i ≠ 0) :
    IsOpen (⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R))) ∧
      Dense (⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R))) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨isOpen_iUnion (fun _ => isOpen_basicOpen), (principalOpen_dense (f i) hi).2.mono
    (Set.subset_iUnion (fun i => (basicOpen (f i) : Set (PrimeSpectrum R))) i)⟩

/-- Degree and leading-coefficient conditions, regular background conditions
and a cleared norm are represented by a single product per chart. -/
theorem chartUnion_dense_on_slice {σ τ ι : Type*}
    (restrict : MvPolynomial σ ℚ →+* MvPolynomial τ ℚ) (f : ι → MvPolynomial σ ℚ)
    (h : ∃ i, restrict (f i) ≠ 0) :
    IsOpen (⋃ i, (basicOpen (restrict (f i)) : Set (PrimeSpectrum (MvPolynomial τ ℚ)))) ∧
      Dense (⋃ i, (basicOpen (restrict (f i)) : Set (PrimeSpectrum (MvPolynomial τ ℚ)))) :=
  chartUnion_open_dense (fun i => restrict (f i)) h

noncomputable def realPoint {σ : Type*} (x : σ → ℝ) : PrimeSpectrum (MvPolynomial σ ℚ) :=
  PrimeSpectrum.comap (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x) ⟨⊥, Ideal.isPrime_bot⟩

theorem realPoint_mem_principalOpen {σ : Type*} (x : σ → ℝ) (f : MvPolynomial σ ℚ) :
    realPoint x ∈ basicOpen f ↔ MvPolynomial.eval₂ (algebraMap ℚ ℝ) x f ≠ 0 := by
  rw [mem_basicOpen]
  change ¬ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x f) ∈ (⊥ : Ideal ℝ) ↔ _
  simp

end GarrenBoozer.Generic
