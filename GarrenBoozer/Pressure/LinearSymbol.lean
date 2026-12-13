import GarrenBoozer.Pressure.CostBridge

/-! First-order kernel and its polarization for the staged pressure symbol. -/

namespace GarrenBoozer.Pressure

open Coefficients

def stagedPressureK [Field R] (c x t : R) (j : Fin 3) : R :=
  stagedDoubledColumns c (x/4) t 0 j

def stagedPressureS [Field R] (c x t : R) (j : Fin 3) : R :=
  stagedDoubledColumns c (x/4) t 1 j

theorem stagedPressureK_first (c x t : ℝ) : stagedPressureK c x t 0 = stagedAxisA c x := by
  norm_num [stagedPressureK, stagedDoubledColumns, entryPart, columnScale, columnScales,
    columnEntries, evalBivariate, evalInt, evalCoeffs, stagedAxisA]
  ring

theorem stagedPressureS_first (c x t : ℝ) : stagedPressureS c x t 0 = stagedAxisB c := by
  norm_num [stagedPressureS, stagedDoubledColumns, entryPart, columnScale, columnScales,
    columnEntries, evalBivariate, evalInt, evalCoeffs, stagedAxisB]
  ring

theorem stagedLinearRows_polarization (c x t : ℝ) (j : Fin 2) :
    stagedLinearRows c x t j = (-x) *
      (stagedPressureK c x t j.succ * stagedAxisB c - stagedPressureS c x t j.succ * stagedAxisA c x) := by
  fin_cases j <;>
    norm_num [stagedLinearRows, linearRowPart, linearScale, linearRows, stagedPressureK, stagedPressureS,
      stagedDoubledColumns, entryPart, columnScale, columnScales, columnEntries, evalBivariate,
      evalInt, evalCoeffs, stagedAxisA, stagedAxisB, Fin.succ] <;> ring

theorem stagedAxis_row_nonzero (c x : ℝ) (hx : 4 ≤ x) : stagedAxisA c x ≠ 0 ∨ stagedAxisB c ≠ 0 := by
  unfold stagedAxisA stagedAxisB
  by_contra! h
  linarith [h.1, h.2]

theorem exists_nonzero_polarization_amplitude {K : Type*} [Field K] {A B k t : K}
    (hab : A ≠ 0 ∨ B ≠ 0) (hkt : k ≠ 0 ∨ t ≠ 0) (he : A*k + B*t = 0) :
    ∃ amp : K, amp ≠ 0 ∧ k = amp*B ∧ t = amp*(-A) := by
  by_cases hb : B = 0
  · have ha := hab.resolve_right (fun h => h hb)
    have hk : k = 0 := by
      rw [hb, zero_mul, add_zero] at he
      exact (mul_eq_zero.mp he).resolve_left ha
    refine ⟨-(t/A), neg_ne_zero.mpr (div_ne_zero (hkt.resolve_left (fun h => h hk)) ha), ?_, ?_⟩
    · rw [hb, mul_zero, hk]
    · field_simp
  · have hk : k ≠ 0 := by
      intro hz
      rw [hz, mul_zero, zero_add] at he
      exact hkt.resolve_left (fun h => h hz) ((mul_eq_zero.mp he).resolve_left hb)
    refine ⟨k/B, div_ne_zero hk hb, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hb]
    · rw [div_mul_eq_mul_div]
      apply (eq_div_iff hb).2
      linear_combination he

def stagedPressureLinearCompatible (c x t : ℝ) (k τ : ℂ) : Prop :=
  ∀ j : Fin 3, Complex.ofRealHom (stagedPressureK c x t j) * k +
    Complex.ofRealHom (stagedPressureS c x t j) * τ = 0

theorem staged_pressure_linear_polarization (c x t : ℝ) (hx : 4 ≤ x) (k τ : ℂ)
    (hkt : k ≠ 0 ∨ τ ≠ 0) (h : stagedPressureLinearCompatible c x t k τ) :
    ∃ amp : ℂ, amp ≠ 0 ∧ k = amp * Complex.ofRealHom (stagedAxisB c) ∧
      τ = amp * (-Complex.ofRealHom (stagedAxisA c x)) := by
  refine exists_nonzero_polarization_amplitude ?_ hkt ?_
  · rcases stagedAxis_row_nonzero c x hx with ha | hb
    · exact Or.inl (Complex.ofReal_ne_zero.mpr ha)
    · exact Or.inr (Complex.ofReal_ne_zero.mpr hb)
  · have h0 := h 0
    rwa [stagedPressureK_first, stagedPressureS_first] at h0

theorem staged_pressure_linear_resonance_iff (c x t : ℝ) (hx : 4 ≤ x) :
    (∃ k τ : ℂ, (k ≠ 0 ∨ τ ≠ 0) ∧ stagedPressureLinearCompatible c x t k τ) ↔
      t = pressureT c x ∧ resonanceQuartic c x = 0 := by
  constructor
  · rintro ⟨k, τ, hkt, h⟩
    obtain ⟨amp, ha, hk, hτ⟩ := staged_pressure_linear_polarization c x t hx k τ hkt h
    apply (staged_linear_resonance_iff c x t hx).1
    intro j
    rw [stagedLinearRows_polarization]
    have hj := h j.succ
    rw [hk, hτ] at hj
    have hJ : amp * (Complex.ofRealHom (stagedPressureK c x t j.succ) *
        Complex.ofRealHom (stagedAxisB c)-Complex.ofRealHom (stagedPressureS c x t j.succ) *
        Complex.ofRealHom (stagedAxisA c x)) = 0 := by linear_combination hj
    have hR := (mul_eq_zero.mp hJ).resolve_left ha
    rw [← map_mul, ← map_mul, ← map_sub] at hR
    have hz := Complex.ofReal_eq_zero.mp hR
    rw [hz, mul_zero]
  · intro h
    let a := Complex.ofRealHom (stagedAxisA c x)
    let b := Complex.ofRealHom (stagedAxisB c)
    have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (pressure_torsion_coefficient_ne_zero c x hx h.2)
    refine ⟨b, -a, Or.inl hb, ?_⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [stagedPressureK_first, stagedPressureS_first]
      change a*b + b*(-a) = 0
      ring
    · have hi := (staged_linear_resonance_iff c x t hx).2 h i
      rw [stagedLinearRows_polarization] at hi
      have hx0 : -x ≠ 0 := by linarith
      have hj := (mul_eq_zero.mp hi).resolve_left hx0
      have hc := congrArg Complex.ofRealHom hj
      rw [map_sub, map_mul, map_mul, map_zero] at hc
      dsimp [a,b]
      linear_combination hc

/-- The amplitude relative to the staged section `d²(B,-A)`, where `d² = -x`. -/
noncomputable def stagedPressureAmplitude (c x : ℝ) (k : ℂ) : ℂ :=
  k / Complex.ofRealHom ((-x) * stagedAxisB c)

/-- The doubled-mode compatibility equation after homogeneous rescaling of its canonical forcing. -/
def stagedPressureSecondCompatible (c x t : ℝ) (k₁ k₂ t₂ : ℂ) : Prop :=
  ∀ j : Fin 3,
    Complex.ofRealHom (stagedDoubledColumns c x t 0 j) * k₂ +
      Complex.ofRealHom (stagedDoubledColumns c x t 1 j) * t₂ +
        (stagedPressureAmplitude c x k₁)^2 * Complex.ofRealHom (stagedDoubledColumns c x t 2 j) = 0

theorem staged_pressure_two_orders_rigidity (c t : ℝ) (x : ℤ) (hx : 4 ≤ x)
    (k₁ t₁ k₂ t₂ : ℂ) (h₁ : stagedPressureLinearCompatible c (x : ℝ) t k₁ t₁)
    (h₂ : stagedPressureSecondCompatible c (x : ℝ) t k₁ k₂ t₂) : k₁ = 0 ∧ t₁ = 0 := by
  by_contra! hnonzero
  have hkt : k₁ ≠ 0 ∨ t₁ ≠ 0 := by
    by_cases hk : k₁ = 0
    · exact Or.inr (hnonzero hk)
    · exact Or.inl hk
  have hxR : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  obtain ⟨hT, hP⟩ := (staged_pressure_linear_resonance_iff c (x : ℝ) t hxR).1 ⟨k₁, t₁, hkt, h₁⟩
  obtain ⟨amp, hamp, hk, -⟩ := staged_pressure_linear_polarization c (x : ℝ) t hxR k₁ t₁ hkt h₁
  have hb : stagedAxisB c ≠ 0 := pressure_torsion_coefficient_ne_zero c (x : ℝ) hxR hP
  have hk0 : k₁ ≠ 0 := by rw [hk]; exact mul_ne_zero hamp (Complex.ofReal_ne_zero.mpr hb)
  have hx0 : -(x : ℝ) ≠ 0 := by linarith
  have ha : stagedPressureAmplitude c (x : ℝ) k₁ ≠ 0 :=
    div_ne_zero hk0 (Complex.ofReal_ne_zero.mpr (mul_ne_zero hx0 hb))
  subst t
  exact staged_doubledMode_no_solution c x hx hP _ k₂ t₂ ha h₂

end GarrenBoozer.Pressure
