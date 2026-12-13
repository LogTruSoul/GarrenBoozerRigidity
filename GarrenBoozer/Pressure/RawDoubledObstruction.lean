import GarrenBoozer.Pressure.RawLinearResonance
import GarrenBoozer.Pressure.DerivedSecondSymbol

/-! The all-integer obstruction for the compensated raw modal rows.
The actual geometric family still has to supply the precise modal
shape data to which these compensated residuals belong. -/

namespace GarrenBoozer.Pressure

open NearAxis

noncomputable section

/-- Express the compensated modal rows in the staged axis columns,
allowing an additive cubic-strength response. -/
theorem circularPressure_twoAmplitude_stagedRows (c t : ℝ) (m : ℤ) (hm : 2 ≤ m.natAbs)
    (k τ k₂ τ₂ σ σ₂ : ℂ) (e : Fin 3 → ℂ) (hkt : k ≠ 0 ∨ τ ≠ 0)
    (hLinear : stagedPressureLinearCompatible c ((m : ℝ)^2) t k τ)
    (hFirstRic : ((m : ℂ)*Complex.I)*σ+2*τ = 0)
    (hSecondRic : let d := (m : ℂ)*Complex.I
      d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0)
    (hRows : ∀ j : Fin 3,
      circularPressureSecondAmplitudeRows c t ((m : ℂ)*Complex.I) k k₂ σ σ₂ j + e j = 0) :
    let x := (m : ℝ)^2
    let M := stagedDoubledColumns c x t
    let a := stagedPressureAmplitude c x k
    t = pressureT c x ∧ resonanceQuartic c x = 0 ∧ a ≠ 0 ∧
      ∀ j, Complex.ofRealHom (M 0 j)*k₂ + Complex.ofRealHom (M 1 j)*τ₂ +
        a^2*Complex.ofRealHom (M 2 j) + e j = 0 := by
  let d := (m : ℂ)*Complex.I
  let x : ℝ := (m : ℝ)^2
  have hxZraw : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hm)
  have hxZ : 4 ≤ m^2 := by norm_num at hxZraw ⊢; exact hxZraw
  have hx : 4 ≤ x := by dsimp [x]; exact_mod_cast hxZ
  have hh : -(d^2) = (x : ℂ) := by
    dsimp [d, x]
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have hds : d^2 = -(x : ℂ) := neg_eq_iff_eq_neg.mp hh
  have hd : d ≠ 0 := by
    intro hz
    have he : (x : ℂ) = 0 := by rw [← hh, hz]; norm_num
    exact (ne_of_gt (by linarith : 0 < x)) (Complex.ofReal_eq_zero.mp he)
  obtain ⟨hT, hP⟩ := (staged_pressure_linear_resonance_iff c x t hx).1 ⟨k, τ, hkt, hLinear⟩
  obtain ⟨amp, hamp, hk, hτ⟩ := staged_pressure_linear_polarization c x t hx k τ hkt hLinear
  have hb : stagedAxisB c ≠ 0 := pressure_torsion_coefficient_ne_zero c x hx hP
  let A := stagedAxisA (c : ℂ) (x : ℂ)
  let B := stagedAxisB (c : ℂ)
  have hCastA : Complex.ofRealHom (stagedAxisA c x) = A := by
    change (↑(stagedAxisA c x) : ℂ) = _
    push_cast [A, stagedAxisA] <;> rfl
  have hCastB : Complex.ofRealHom (stagedAxisB c) = B := by
    change (↑(stagedAxisB c) : ℂ) = _
    push_cast [B, stagedAxisB] <;> rfl
  have hB : B ≠ 0 := by rw [← hCastB]; exact Complex.ofReal_ne_zero.mpr hb
  rw [hCastB] at hk
  rw [hCastA] at hτ
  let a := stagedPressureAmplitude c x k
  have hDen : Complex.ofRealHom (-x*stagedAxisB c) = d^2*B := by
    rw [map_mul, map_neg, hCastB, hds]
    rfl
  have hK : k = a*(d^2*B) := by
    change k = k / Complex.ofRealHom (-x*stagedAxisB c) * (d^2*B)
    rw [hDen, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hd) hB)]
  have hAmp : amp = a*d^2 := by
    apply mul_right_cancel₀ hB
    rw [← hk, mul_assoc, ← hK]
  have hSigma : σ = a*(2*d*A) := by
    apply mul_left_cancel₀ hd
    change d*σ+2*τ = 0 at hFirstRic
    rw [hτ, hAmp] at hFirstRic
    linear_combination hFirstRic
  have hSigma' : σ = a*(2*d*stagedAxisA (c : ℂ) (-(d^2))) := by rw [hh, hSigma]
  have ha : a ≠ 0 := by
    intro ha
    apply hamp
    rw [hAmp,ha,zero_mul]
  refine ⟨hT,hP,ha,?_⟩
  intro j
  simp only [stagedDoubledColumns_ofReal]
  change stagedDoubledColumns (c : ℂ) (x : ℂ) (t : ℂ) 0 j*k₂+
    stagedDoubledColumns (c : ℂ) (x : ℂ) (t : ℂ) 1 j*τ₂+a^2*
      stagedDoubledColumns (c : ℂ) (x : ℂ) (t : ℂ) 2 j + e j = 0
  have hRow := hRows j
  change circularPressureSecondAmplitudeRows c t d k k₂ σ σ₂ j + e j = 0 at hRow
  rw [circularPressureSecondAmplitudeRows_eq (c : ℂ) (t : ℂ) d k k₂ σ σ₂ τ₂ hSecondRic,
    hK, hSigma', circularPressureQuadraticForcing_eq_staged, hh] at hRow
  exact hRow

/-- The three exact compensated residuals obstruct every nonzero
first-order polarization at the associated doubled integer mode. -/
theorem circularPressure_twoAmplitude_rigidity (c t : ℝ) (m : ℤ) (hm : 2 ≤ m.natAbs)
    (k τ k₂ τ₂ σ σ₂ : ℂ)
    (hLinear : stagedPressureLinearCompatible c ((m : ℝ)^2) t k τ)
    (hFirstRic : ((m : ℂ)*Complex.I)*σ+2*τ = 0)
    (hSecondRic : let d := (m : ℂ)*Complex.I
      d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0)
    (hRows : ∀ j : Fin 3,
      circularPressureSecondAmplitudeRows c t ((m : ℂ)*Complex.I) k k₂ σ σ₂ j = 0) :
    k = 0 ∧ τ = 0 := by
  by_contra hnot
  have hkt : k ≠ 0 ∨ τ ≠ 0 := by
    by_cases h : k = 0
    · exact Or.inr (fun hτ => hnot ⟨h, hτ⟩)
    · exact Or.inl h
  have h := (circularPressure_twoAmplitude_stagedRows c t m hm k τ k₂ τ₂ σ σ₂ 0 hkt
    hLinear hFirstRic hSecondRic (by simpa using hRows)).2.2.2
  have hCompat : stagedPressureSecondCompatible c ((m : ℝ)^2) t k k₂ τ₂ := by
    intro j
    simpa using h j
  have hxZ : 4 ≤ m^2 := by
    have h : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hm)
    norm_num at h ⊢
    exact h
  have hxCast : ((m^2 : ℤ) : ℝ) = (m : ℝ)^2 := by simp
  rw [← hxCast] at hCompat
  exact hnot (staged_pressure_two_orders_rigidity c t (m^2) hxZ k τ k₂ τ₂
    (by simpa only [Int.cast_pow] using hLinear) hCompat)

/-- The raw covariant rows of the stated first and doubled modal shape
extensions force vanishing axis response. Their pure-u binormal terms
and higher transverse shape coefficients may be arbitrary. -/
theorem circularPressure_rigidity_of_retained_modal_rows (c t : ℝ) (m : ℤ) (hm : 2 ≤ m.natAbs)
    (k τ k₂ τ₂ σ σ₂ h₂ h₃ : ℂ) (r₂ r₃ : DiskJetData FirstShapeJet)
    (s₂ s₃ : SecondShapeJet) (sr₂ sr₃ : DiskJetData SecondShapeJet)
    (hRic₁ : (riccatiModeResidual ((m : ℂ)*Complex.I) 1 (1/3) (1/3) k 0 τ 0 σ 0).coeff 1 = 0)
    (hRic₂ : (riccatiModeResidual ((m : ℂ)*Complex.I) 1 (1/3) (1/3) k k₂ τ τ₂ σ σ₂).coeff 2 = 0)
    (hr₂ : r₂.VanishesBelow 3) (hr₃ : r₃.VanishesBelow 4)
    (hsr₂ : sr₂.VanishesBelow 3) (hsr₃ : sr₃.VanishesBelow 4)
    (hRows₂ : circularPressureRawQuadraticRows c ((m : ℂ)*Complex.I) k σ h₂ r₂)
    (hRows₃ : circularPressureRawCubicRows c t ((m : ℂ)*Complex.I) k σ h₃ r₃)
    (hSecond₂ : circularPressureSecondRawQuadraticRows c ((m : ℂ)*Complex.I) k k₂ σ σ₂ s₂ sr₂)
    (hSecond₃ : circularPressureSecondRawCubicRows c t ((m : ℂ)*Complex.I) k k₂ σ σ₂ s₃ sr₃) :
    k = 0 ∧ τ = 0 := by
  let d := (m : ℂ)*Complex.I
  have h₁ := stagedPressureLinearCompatible_of_rawRows c t m k τ σ h₂ h₃ r₂ r₃ hRic₁ hr₂ hr₃ hRows₂ hRows₃
  have hσ : d*σ+2*τ = 0 := by
    rw [riccatiMode_linear d 1 (1/3) (1/3) k 0 τ 0 σ 0 (by norm_num)] at hRic₁
    simpa using hRic₁
  have hτ : τ = -d*σ/2 := by linear_combination hσ/2
  have h₂P : d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0 := by
    rw [hτ] at hRic₂
    exact (circularPressureSecondRiccati_iff d k k₂ σ σ₂ τ₂).mp hRic₂
  have h₂ := circularPressureSecondAmplitudeRow_necessary c d k k₂ σ σ₂ s₂ sr₂ hsr₂ hSecond₂
  obtain ⟨h₃d, h₃a⟩ := circularPressureSecondAmplitudeCubicRows_necessary c t d k k₂ σ σ₂ s₃ sr₃ hsr₃ hSecond₃
  apply circularPressure_twoAmplitude_rigidity c t m hm k τ k₂ τ₂ σ σ₂ h₁ hσ h₂P
  intro j
  fin_cases j
  · exact h₂
  · exact h₃d
  · exact h₃a

end

end GarrenBoozer.Pressure
