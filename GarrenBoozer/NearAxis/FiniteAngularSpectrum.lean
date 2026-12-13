import GarrenBoozer.NearAxis.FourierAmplitude
import GarrenBoozer.NearAxis.Frequencies
import GarrenBoozer.NearAxis.FourierSupport

namespace GarrenBoozer.NearAxis

open AddCircle
open scoped ComplexConjugate

/-- A nonrigid real pair with finite Fourier support has a common
symmetric bound attained at a positive nonrigid frequency. -/
theorem exists_highest_fourier_frequency_of_finite {T : ℝ} [Fact (0 < T)]
    (k τ : C(AddCircle T, ℂ))
    (hk : ∀ θ, conj (k θ) = k θ) (hτ : ∀ θ, conj (τ θ) = τ θ)
    (hf : {n : ℤ | fourierCoefficientCLM n k ≠ 0 ∨ fourierCoefficientCLM n τ ≠ 0}.Finite)
    (hNonzero : ∃ n : ℤ, 2 ≤ n.natAbs ∧
      (fourierCoefficientCLM n k ≠ 0 ∨ fourierCoefficientCLM n τ ≠ 0)) :
    ∃ M : ℤ, 2 ≤ M ∧ supportedWithin M k ∧ supportedWithin M τ ∧
      (fourierCoefficientCLM M k ≠ 0 ∨ fourierCoefficientCLM M τ ≠ 0) := by
  let s := hf.toFinset
  have hmem (n : ℤ) : n ∈ s ↔ fourierCoefficientCLM n k ≠ 0 ∨ fourierCoefficientCLM n τ ≠ 0 :=
    hf.mem_toFinset
  have hka (n : ℤ) : fourierCoefficientCLM (-n) k = conj (fourierCoefficientCLM n k) := by
    simp only [fourierCoefficientCLM_apply,fourierCoeff_neg_of_real _ hk]
  have hτb (n : ℤ) : fourierCoefficientCLM (-n) τ = conj (fourierCoefficientCLM n τ) := by
    simp only [fourierCoefficientCLM_apply,fourierCoeff_neg_of_real _ hτ]
  have hsym (n : ℤ) (hn : n ∈ s) : -n ∈ s := by
    rw [hmem,hka,hτb]
    simpa using (hmem n).mp hn
  obtain ⟨n,hn,hn₀⟩ := hNonzero
  obtain ⟨M,hM,hM₂,hmax⟩ := exists_largest_nonRigid_frequency hsym
    ⟨n,(hmem n).mpr hn₀,by omega⟩
  have hOutside (j : ℤ) (hj : j ∉ Finset.Icc (-M) M) : j ∉ s := by
    intro hs
    have h₁ := hmax j hs
    have h₂ := hmax (-j) (hsym j hs)
    exact hj (Finset.mem_Icc.mpr ⟨by omega,h₁⟩)
  refine ⟨M,hM₂,?_,?_,(hmem M).mp hM⟩
  · intro j hj
    by_contra hs
    exact hOutside j hj ((hmem j).mpr (Or.inl hs))
  · intro j hj
    by_contra hs
    exact hOutside j hj ((hmem j).mpr (Or.inr hs))

end GarrenBoozer.NearAxis
