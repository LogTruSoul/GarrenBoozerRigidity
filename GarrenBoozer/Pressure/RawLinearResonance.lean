import GarrenBoozer.Pressure.CubicAlgebraicStaged
import Mathlib.Data.Int.Lemmas

/-! Identification of the full first-order symbol from the retained
covariant rows of the normalized particular shape extensions. -/

namespace GarrenBoozer.Pressure

open NearAxis

noncomputable section

theorem circularPressure_linearSymbol_of_rawRows (c t d k τ σ h₂ h₃ : ℂ)
    (r₂ r₃ : DiskJetData FirstShapeJet)
    (hRic : (riccatiModeResidual d 1 (1/3) (1/3) k 0 τ 0 σ 0).coeff 1 = 0)
    (hr₂ : r₂.VanishesBelow 3) (hr₃ : r₃.VanishesBelow 4)
    (hRows₂ : circularPressureRawQuadraticRows c d k σ h₂ r₂)
    (hRows₃ : circularPressureRawCubicRows c t d k σ h₃ r₃) :
    ∀ j : Fin 3, stagedPressureK c (-(d^2)) t j*k + stagedPressureS c (-(d^2)) t j*τ = 0 := by
  have hσ : d*σ+2*τ = 0 := by
    rw [riccatiMode_linear d 1 (1/3) (1/3) k 0 τ 0 σ 0 (by norm_num)] at hRic
    simpa using hRic
  have hQ := circularPressureFirstRow_necessary c d k τ σ h₂ r₂ hRic hr₂ hRows₂
  have hQ' : circularPressureDerivedFirstRow c d k σ = 0 := by
    rw [circularPressureDerivedFirstRow_of_riccati c d k τ σ hRic]
    exact hQ
  obtain ⟨hCd, hCa⟩ := circularPressureDerivedCubicRows_necessary c t d k σ h₃ r₃ hr₃ hRows₃
  intro j
  have hj := congrFun (circularPressureDerivedRows_eq_staged c t d k σ τ hσ).symm j
  rw [hj]
  fin_cases j <;> simp [hQ', hCd, hCa]

private theorem ofReal_eval_bivariate (c x : ℝ) (as : List (List ℤ)) :
    Complex.ofRealHom (evalBivariate c x as) = evalBivariate (c : ℂ) (x : ℂ) as := by
  unfold evalBivariate evalInt
  rw [evalCoeffs_map]
  congr 1
  funext p
  rw [evalCoeffs_map]
  congr 1

theorem stagedDoubledColumns_ofReal (c x t : ℝ) (i j : Fin 3) :
    Complex.ofRealHom (stagedDoubledColumns c x t i j) =
      stagedDoubledColumns (c : ℂ) (x : ℂ) (t : ℂ) i j := by
  simp only [stagedDoubledColumns, map_div₀, map_add, map_mul, ofReal_eval_bivariate,
    map_intCast]
  rfl

theorem stagedPressureLinearCompatible_of_rawRows (c t : ℝ) (m : ℤ)
    (k τ σ h₂ h₃ : ℂ) (r₂ r₃ : DiskJetData FirstShapeJet)
    (hRic : (riccatiModeResidual ((m : ℂ)*Complex.I) 1 (1/3) (1/3) k 0 τ 0 σ 0).coeff 1 = 0)
    (hr₂ : r₂.VanishesBelow 3) (hr₃ : r₃.VanishesBelow 4)
    (hRows₂ : circularPressureRawQuadraticRows c ((m : ℂ)*Complex.I) k σ h₂ r₂)
    (hRows₃ : circularPressureRawCubicRows c t ((m : ℂ)*Complex.I) k σ h₃ r₃) :
    stagedPressureLinearCompatible c ((m : ℝ)^2) t k τ := by
  have hd : -(((m : ℂ)*Complex.I)^2) = ((m : ℝ)^2 : ℝ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have h := circularPressure_linearSymbol_of_rawRows c t _ k τ σ h₂ h₃ r₂ r₃
    hRic hr₂ hr₃ hRows₂ hRows₃
  rw [hd] at h
  intro j
  simpa only [stagedPressureK, stagedPressureS, stagedDoubledColumns_ofReal,
    Complex.ofReal_div, Complex.ofReal_ofNat] using h j

/-- A nonzero polarization satisfying the three raw rows on the
particular shape extensions must have the manuscript's resonance
parameters and polarization. The index ranges over every nonrigid mode. -/
theorem circularPressure_resonance_of_rawRows (c t : ℝ) (m : ℤ) (hm : 2 ≤ m.natAbs)
    (k τ σ h₂ h₃ : ℂ) (r₂ r₃ : DiskJetData FirstShapeJet) (hkt : k ≠ 0 ∨ τ ≠ 0)
    (hRic : (riccatiModeResidual ((m : ℂ)*Complex.I) 1 (1/3) (1/3) k 0 τ 0 σ 0).coeff 1 = 0)
    (hr₂ : r₂.VanishesBelow 3) (hr₃ : r₃.VanishesBelow 4)
    (hRows₂ : circularPressureRawQuadraticRows c ((m : ℂ)*Complex.I) k σ h₂ r₂)
    (hRows₃ : circularPressureRawCubicRows c t ((m : ℂ)*Complex.I) k σ h₃ r₃) :
    let x : ℝ := (m : ℝ)^2
    t = pressureT c x ∧ resonanceQuartic c x = 0 ∧
      ∃ a : ℂ, a ≠ 0 ∧ k = a*Complex.ofRealHom (stagedAxisB c) ∧
        τ = a*(-Complex.ofRealHom (stagedAxisA c x)) := by
  intro x
  have hxZ : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hm)
  have hx : 4 ≤ x := by dsimp [x]; exact_mod_cast hxZ
  have hCompatible : stagedPressureLinearCompatible c x t k τ :=
    stagedPressureLinearCompatible_of_rawRows c t m k τ σ h₂ h₃ r₂ r₃ hRic hr₂ hr₃ hRows₂ hRows₃
  obtain ⟨ht, hP⟩ := (staged_pressure_linear_resonance_iff c x t hx).1 ⟨k, τ, hkt, hCompatible⟩
  exact ⟨ht, hP, staged_pressure_linear_polarization c x t hx k τ hkt hCompatible⟩

end

end GarrenBoozer.Pressure
