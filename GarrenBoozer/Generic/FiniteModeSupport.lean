import GarrenBoozer.Generic.LinearPhysicalPolarization
import GarrenBoozer.NearAxis.FiniteAngularSpectrum

namespace GarrenBoozer.Generic

open AddCircle NearAxis Polynomial
open scoped ComplexConjugate

def CircularFirstModeRows (x : CircularParameters ℝ) (y : CircularCompletion ℝ)
    (m : ℤ) (hm : m ≠ 0) (k t : ℂ) : Prop :=
  let d := (m : ℂ)*Complex.I
  let u := Units.mk0 d (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero)
  ∀ j, circularModeCurvatureColumn x y Complex.ofRealHom u 1 j*k +
    circularModeTorsionColumn x y Complex.ofRealHom u 1 j*t = 0

/-- Nonzero first variation in a toroidal mode gives a root of the
actual chart polynomial, including the charts formed using even parts. -/
theorem CircularFrequencyChart.toroidalMode_isRoot (chart : CircularFrequencyChart)
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ)
    (m : ℤ) (hm : m ≠ 0) (k t : ℂ) (hn : k ≠ 0 ∨ t ≠ 0)
    (h : CircularFirstModeRows x y m hm k t) :
    ((chart.modulus x y 1).map Complex.ofRealHom).IsRoot ((m : ℂ)*Complex.I) := by
  let d := (m : ℂ)*Complex.I
  have hd : d ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
  let u := Units.mk0 d hd
  have hpos (j : Fin 3) :
      LaurentPolynomial.eval₂ Complex.ofRealHom u (circularSignedLinearMinor x y 1 j) = 0 := by
    rw [circularSignedLinearMinor_eval₂]
    exact signed_minors_at_linear_kernel _ _ k t hn h j
  have hneg (j : Fin 3) :=
    realLaurent_toroidal_neg_eq_zero (circularSignedLinearMinor x y 1 j) m hm (hpos j)
  rw [IsRoot,← eval₂_eq_eval_map]
  exact (chart.linear_vanishes_eval₂ x y 1 Complex.ofRealHom d hd hpos hneg).1

/-- The two continuous first variations have finite Fourier support as
soon as their nonrigid coefficients satisfy the first-order modal rows. -/
theorem CircularFrequencyChart.finite_toroidal_firstSupport (chart : CircularFrequencyChart)
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hp : chart.modulus x y 1 ≠ 0)
    {T : ℝ} [Fact (0 < T)] (k t : C(AddCircle T,ℂ))
    (h : ∀ m : ℤ, 2 ≤ m.natAbs → ∀ hm : m ≠ 0,
      CircularFirstModeRows x y m hm (fourierCoefficientCLM m k) (fourierCoefficientCLM m t)) :
    {m : ℤ | fourierCoefficientCLM m k ≠ 0 ∨ fourierCoefficientCLM m t ≠ 0}.Finite := by
  let p := (chart.modulus x y 1).map Complex.ofRealHom
  have hp₁ : p ≠ 0 := by
    intro hz
    apply hp
    exact (Polynomial.map_eq_zero_iff Complex.ofReal_injective).mp hz
  let d (m : ℤ) : ℂ := (m : ℂ)*Complex.I
  have hd : Function.Injective d := by
    intro m n hmn
    have hr : (m : ℂ) = (n : ℂ) := mul_right_cancel₀ Complex.I_ne_zero hmn
    exact_mod_cast hr
  have hFinite : (d ⁻¹' {z | p.IsRoot z}).Finite :=
    (finite_setOfPred_isRoot hp₁).preimage hd.injOn
  refine ((hFinite.insert (-1)).insert 0 |>.insert 1).subset ?_
  intro m hm
  simp only [Set.mem_insert_iff]
  by_cases hm₂ : 2 ≤ m.natAbs
  · have hm₀ : m ≠ 0 := by omega
    exact Or.inr (Or.inr (Or.inr (chart.toroidalMode_isRoot x y m hm₀ _ _ hm (h m hm₂ hm₀))))
  · omega

/-- Once the doubled equations hold at the top frequency, the same chart
norm excludes arbitrary real mixed tangents. The linear equations give
the finite spectrum used to choose that frequency. -/
theorem CircularFrequencyChart.mixedMode_rigidity (chart : CircularFrequencyChart)
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular) (n : ℕ)
    (hDegree : (chart.modulus x y 1).natDegree = n+1) (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0)
    (hn : chart.canonicalCoordinateDet x y hx n h₀ ≠ 0)
    {T : ℝ} [Fact (0 < T)] (k t : C(AddCircle T,ℂ))
    (hk : ∀ θ, conj (k θ) = k θ) (ht : ∀ θ, conj (t θ) = t θ)
    (hFirst : ∀ m : ℤ, 2 ≤ m.natAbs → ∀ hm : m ≠ 0,
      CircularFirstModeRows x y m hm (fourierCoefficientCLM m k) (fourierCoefficientCLM m t))
    (hDoubled : ∀ (m : ℤ) (hm : m ≠ 0), 2 ≤ m → supportedWithin m k → supportedWithin m t →
      let d := (m : ℂ)*Complex.I
      let u := Units.mk0 d (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero)
      ∃ k₂ t₂ : ℂ, ∀ j, circularModeCurvatureColumn x y Complex.ofRealHom u 2 j*k₂ +
        circularModeTorsionColumn x y Complex.ofRealHom u 2 j*t₂ +
        circularModeForcing x y Complex.ofRealHom d (fourierCoefficientCLM m k) (fourierCoefficientCLM m t) j = 0) :
    ∀ m : ℤ, 2 ≤ m.natAbs → fourierCoefficientCLM m k = 0 ∧ fourierCoefficientCLM m t = 0 := by
  intro m hm
  by_contra hne
  have hFinite := chart.finite_toroidal_firstSupport x y (fun hz => h₀ (by rw [hz,coeff_zero])) k t hFirst
  obtain ⟨M,hM,hkM,htM,hNonzero⟩ :=
    exists_highest_fourier_frequency_of_finite k t hk ht hFinite ⟨m,hm,by tauto⟩
  have hM₀ : M ≠ 0 := by omega
  obtain ⟨k₂,t₂,h₂⟩ := hDoubled M hM₀ hM hkM htM
  have hZero := chart.toroidalMode_rigidity x y hx n hDegree h₀ hn M hM₀ _ _ k₂ t₂
    (hFirst M (by omega) hM₀) h₂
  exact hNonzero.elim (fun h => h hZero.1) (fun h => h hZero.2)

end GarrenBoozer.Generic
