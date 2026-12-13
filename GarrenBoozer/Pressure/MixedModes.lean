import GarrenBoozer.Pressure.LinearSymbol
import GarrenBoozer.Pressure.ResonanceRoots
import GarrenBoozer.NearAxis.Frequencies
import GarrenBoozer.NearAxis.FourierSupport
import GarrenBoozer.NearAxis.FourierAmplitude
import GarrenBoozer.NearAxis.FrenetPolynomialRows
import GarrenBoozer.NearAxis.FiniteAngularSpectrum

namespace GarrenBoozer.Pressure

open NearAxis
open scoped BigOperators ComplexConjugate

/-- The first-order symbol restricts the nonzero modes to a finite set.
The set includes the possible rigid and axisymmetric modes. -/
theorem staged_pressure_frequency_support (c t : ℝ) (k τ : ℤ → ℂ)
    (h : ∀ n : ℤ, (n ≤ -2 ∨ 2 ≤ n) →
      stagedPressureLinearCompatible c (↑(n ^ 2 : ℤ)) t (k n) (τ n)) :
    {n : ℤ | k n ≠ 0 ∨ τ n ≠ 0}.Finite := by
  let N : Set ℕ := insert 0 (insert 1 {m : ℕ | resonanceQuartic c ((m : ℝ)^2) = 0})
  have hN : N.Finite := ((resonance_mode_candidates_finite c).insert 1).insert 0
  apply ((hN.image Int.ofNat).union (hN.image fun m : ℕ => -(m : ℤ))).subset
  intro n hn
  have ha : n.natAbs ∈ N := by
    by_cases h₂ : 2 ≤ n.natAbs
    · have hi : (2 : ℤ)^2 ≤ n^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using h₂)
      have hx : (4 : ℝ) ≤ (↑(n^2 : ℤ) : ℝ) := by exact_mod_cast hi
      have hd : n ≤ -2 ∨ 2 ≤ n := by omega
      have hr := ((staged_pressure_linear_resonance_iff c (↑(n^2 : ℤ)) t hx).1
        ⟨k n, τ n, hn, h n hd⟩).2
      have he : (n.natAbs : ℤ)^2 = n^2 :=
        Int.natAbs_eq_iff_sq_eq.mp (Int.natAbs_natCast n.natAbs)
      have heR : (n.natAbs : ℝ)^2 = (↑(n^2 : ℤ) : ℝ) := by
        simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℝ)) he
      refine Or.inr (Or.inr ?_)
      change resonanceQuartic c ((n.natAbs : ℝ)^2) = 0
      rwa [heR]
    · have hl : n.natAbs = 0 ∨ n.natAbs = 1 := by omega
      rcases hl with hl | hl <;> simp [N, hl]
  rcases Int.natAbs_eq n with he | he
  · exact Or.inl ⟨n.natAbs, ha, he.symm⟩
  · exact Or.inr ⟨n.natAbs, ha, he.symm⟩

open AddCircle in
/-- A pair of continuous tangents satisfying the staged symbol has an exact
finite Fourier reconstruction with a common support. -/
theorem staged_pressure_fourier_reconstruction (c t : ℝ) {T : ℝ} [Fact (0 < T)]
    (k τ : C(AddCircle T, ℂ))
    (h : ∀ n : ℤ, (n ≤ -2 ∨ 2 ≤ n) → stagedPressureLinearCompatible c (↑(n^2 : ℤ)) t
      (fourierCoeff (k : AddCircle T → ℂ) n) (fourierCoeff (τ : AddCircle T → ℂ) n)) :
    ∃ s : Finset ℤ, ∀ θ : AddCircle T,
      k θ = ∑ n ∈ s, fourierCoeff (k : AddCircle T → ℂ) n • fourier n θ ∧
      τ θ = ∑ n ∈ s, fourierCoeff (τ : AddCircle T → ℂ) n • fourier n θ := by
  let hf := staged_pressure_frequency_support c t _ _ h
  refine ⟨hf.toFinset, fun θ => ⟨reconstruct_of_fourier_support k _ ?_ θ,
    reconstruct_of_fourier_support τ _ ?_ θ⟩⟩
  · intro n hn
    by_contra hne
    exact hn (hf.mem_toFinset.mpr (Or.inl hne))
  · intro n hn
    by_contra hne
    exact hn (hf.mem_toFinset.mpr (Or.inr hne))

open AddCircle in
/-- Every nonzero nonrigid tangent satisfying the linear equations has
a highest positive frequency and a common symmetric spectral bound.
This bound comes from the continuous angular traces. -/
theorem pressure_exists_highest_frequency (c t : ℝ) {T : ℝ} [Fact (0 < T)]
    (k τ : C(AddCircle T, ℂ))
    (hk : ∀ θ, conj (k θ) = k θ) (hτ : ∀ θ, conj (τ θ) = τ θ)
    (hLinear : ∀ n : ℤ, (n ≤ -2 ∨ 2 ≤ n) → stagedPressureLinearCompatible c (↑(n^2 : ℤ)) t
      (fourierCoefficientCLM n k) (fourierCoefficientCLM n τ))
    (hNonzero : ∃ n : ℤ, (n ≤ -2 ∨ 2 ≤ n) ∧
      (fourierCoefficientCLM n k ≠ 0 ∨ fourierCoefficientCLM n τ ≠ 0)) :
    ∃ M : ℤ, 2 ≤ M ∧ supportedWithin M k ∧ supportedWithin M τ ∧
      (fourierCoefficientCLM M k ≠ 0 ∨ fourierCoefficientCLM M τ ≠ 0) := by
  obtain ⟨n, hn, hn₀⟩ := hNonzero
  exact exists_highest_fourier_frequency_of_finite k τ hk hτ
    (staged_pressure_frequency_support c t _ _ hLinear) ⟨n,by omega,hn₀⟩

open AddCircle MvPolynomial in
/-- First-order shape and its angular derivative inherit the axis
frequency bound from the modewise homogeneous response. -/
theorem pressure_shape_spectrum_of_axis_spectrum {T : ℝ} [Fact (0 < T)]
    (M : ℤ) (hM : 0 ≤ M) (κ τ : C(AddCircle T, ℂ)) (q : DiskJetData (AngularAmplitude T))
    (hK : supportedWithin M κ) (hT : supportedWithin M τ)
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3)
    (hZero : ∀ n : ℤ, n ≠ 0 → fourierCoefficientCLM n κ = 0 → fourierCoefficientCLM n τ = 0 →
      ∀ i a, a.degree ≤ 3 → fourierCoefficientCLM n ((q.shape i).coeff a).linear = 0)
    (hDerivative : ∀ (n : ℤ) i a,
      fourierCoefficientCLM n ((q.toroidal i).coeff a).linear =
        (2*Real.pi*Complex.I*n/T)*fourierCoefficientCLM n ((q.shape i).coeff a).linear) :
    ∀ i a, supportedWithin M ((q.shape i).coeff a).linear ∧
      supportedWithin M ((q.toroidal i).coeff a).linear := by
  intro i a
  have hQ : supportedWithin M ((q.shape i).coeff a).linear := by
    intro n hn
    by_cases hd : a.degree ≤ 3
    · have hn₀ : n ≠ 0 := by
        intro he
        subst n
        exact hn (Finset.mem_Icc.mpr ⟨by omega, hM⟩)
      exact hZero n hn₀ (hK n hn) (hT n hn) i a hd
    · have hz : (q.shape i).coeff a = 0 := coeff_eq_zero_of_totalDegree_lt (by
        rw [← Finsupp.degree_apply]
        have hi := hDegree i
        omega)
      simp only [hz, AmplitudeTwo.linear_zero, map_zero]
  refine ⟨hQ,?_⟩
  intro n hn
  rw [hDerivative,hQ n hn,mul_zero]

open AddCircle MvPolynomial in
/-- The largest nonrigid axis mode bounds the spectrum of all retained
first-order shape and angle-derivative coefficients. -/
theorem pressure_retainedAngular_spectrum (c t : ℝ) {T : ℝ} [Fact (0 < T)]
    (κ τ : C(AddCircle T, ℂ)) (q : DiskJetData (AngularAmplitude T))
    (hκ : ∀ θ, conj (κ θ) = κ θ) (hτ : ∀ θ, conj (τ θ) = τ θ)
    (hLinear : ∀ n : ℤ, (n ≤ -2 ∨ 2 ≤ n) → stagedPressureLinearCompatible c (↑(n^2 : ℤ)) t
      (fourierCoefficientCLM n κ) (fourierCoefficientCLM n τ))
    (hNonzero : ∃ n : ℤ, (n ≤ -2 ∨ 2 ≤ n) ∧
      (fourierCoefficientCLM n κ ≠ 0 ∨ fourierCoefficientCLM n τ ≠ 0))
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3)
    (hZero : ∀ n : ℤ, n ≠ 0 → fourierCoefficientCLM n κ = 0 → fourierCoefficientCLM n τ = 0 →
      ∀ i a, a.degree ≤ 3 → fourierCoefficientCLM n ((q.shape i).coeff a).linear = 0)
    (hDerivative : ∀ (n : ℤ) i a,
      fourierCoefficientCLM n ((q.toroidal i).coeff a).linear =
        (2*Real.pi*Complex.I*n/T)*fourierCoefficientCLM n ((q.shape i).coeff a).linear) :
    ∃ M : ℤ, 2 ≤ M ∧ supportedWithin M κ ∧ supportedWithin M τ ∧
      (∀ i a, supportedWithin M ((q.shape i).coeff a).linear ∧ supportedWithin M ((q.toroidal i).coeff a).linear) ∧
      (fourierCoefficientCLM M κ ≠ 0 ∨ fourierCoefficientCLM M τ ≠ 0) := by
  obtain ⟨M, hM₂, hK, hT, hN⟩ := pressure_exists_highest_frequency c t κ τ hκ hτ hLinear hNonzero
  exact ⟨M,hM₂,hK,hT,pressure_shape_spectrum_of_axis_spectrum M (by omega) κ τ q
    hK hT hDegree hZero hDerivative,hN⟩

/-- Rigidity for finitely supported mixed tangents at the staged pressure
interface. The diagonal of the mixed forcing is its actual single-mode
quadratic forcing. Cross terms may be arbitrary. -/
theorem staged_pressure_mixed_tangent_rigidity (c t : ℝ) (s : Finset ℤ)
    (k τ k₂ τ₂ : ℤ → ℂ) (force : ℤ → ℤ → Fin 3 → ℂ)
    (hsymm : ∀ n ∈ s, -n ∈ s)
    (hinside : ∀ n ∈ s, k n ≠ 0 ∨ τ n ≠ 0)
    (houtside : ∀ n ∉ s, k n = 0 ∧ τ n = 0)
    (hfirst : ∀ n ∈ s, 2 ≤ n →
      stagedPressureLinearCompatible c (↑(n^2 : ℤ)) t (k n) (τ n))
    (hdiagonal : ∀ n ∈ s, 2 ≤ n → ∀ j : Fin 3,
      force n n j = (stagedPressureAmplitude c (↑(n^2 : ℤ)) (k n))^2 *
        Complex.ofRealHom (stagedDoubledColumns c (↑(n^2 : ℤ)) t 2 j))
    (hsecond : ∀ n ∈ s, 2 ≤ n → ∀ j : Fin 3,
      Complex.ofRealHom (stagedDoubledColumns c (↑(n^2 : ℤ)) t 0 j) * k₂ (2*n) +
      Complex.ofRealHom (stagedDoubledColumns c (↑(n^2 : ℤ)) t 1 j) * τ₂ (2*n) +
        (∑ mn ∈ s ×ˢ s, if mn.1+mn.2 = 2*n then force mn.1 mn.2 j else 0) = 0) :
    ∀ n : ℤ, (n ≤ -2 ∨ 2 ≤ n) → k n = 0 ∧ τ n = 0 := by
  intro n hn
  by_cases hmem : n ∈ s
  · obtain ⟨M,hMs,hM,hmax⟩ := exists_largest_nonRigid_frequency hsymm ⟨n,hmem,hn⟩
    have hx : 4 ≤ M^2 := by nlinarith
    have hl := hfirst M hMs hM
    have h₂ : stagedPressureSecondCompatible c (↑(M^2 : ℤ)) t (k M) (k₂ (2*M)) (τ₂ (2*M)) := by
      intro j
      have h := hsecond M hMs hM j
      have hc := convolution_doubledFrequency hMs hMs hmax hmax id id (fun a b => force a b j)
      simp only [id_eq] at hc
      rw [hc, hdiagonal M hMs hM j] at h
      exact h
    obtain ⟨hk,hτ⟩ := staged_pressure_two_orders_rigidity c t (M^2) hx _ _ _ _ hl h₂
    exact False.elim ((hinside M hMs).elim (fun h => h hk) fun h => h hτ)
  · exact houtside n hmem

end GarrenBoozer.Pressure
