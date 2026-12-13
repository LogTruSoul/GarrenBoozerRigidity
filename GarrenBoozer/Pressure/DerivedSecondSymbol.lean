import GarrenBoozer.Pressure.DerivedSecondAmplitude

/-! Assemble the exact doubled harmonic rows from the particular modal shapes. -/

namespace GarrenBoozer.Pressure

open Coefficients Matrix

noncomputable section

/-- The two compensated differential rows and the cubic algebraic row at `2m`. -/
def circularPressureSecondAmplitudeRows (c t d k k₂ σ σ₂ : ℂ) : Fin 3 → ℂ :=
  ![circularPressureSecondAmplitudeRow c d k k₂ σ σ₂,
    circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂,
    circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂]

/-- Nonlinear forcing in the doubled harmonic of the normalized circular branch. -/
def circularPressureQuadraticForcing (c t d k σ : ℂ) : Fin 3 → ℂ :=
  ![circularPressureQuadraticForcingFirstRow c d k σ,
    circularPressureQuadraticForcingDifferentialRow c t d k σ,
    circularPressureQuadraticForcingAlgebraicRow c t d k σ]

theorem circularPressureSecondAmplitudeRows_eq (c t d k k₂ σ σ₂ τ₂ : ℂ)
    (h : d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0) (j : Fin 3) :
    circularPressureSecondAmplitudeRows c t d k k₂ σ σ₂ j =
      stagedDoubledColumns c (-(d^2)) t 0 j*k₂+stagedDoubledColumns c (-(d^2)) t 1 j*τ₂+
      circularPressureQuadraticForcing c t d k σ j := by
  fin_cases j
  · change circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = _
    rw [circularPressureSecondAmplitudeRow_eq c d k k₂ σ σ₂ τ₂ h]
    norm_num [circularPressureQuadraticForcing, stagedDoubledColumns, entryPart, columnScale,
      columnScales, columnEntries, evalBivariate, evalInt, evalCoeffs]
    ring
  · exact circularPressureSecondAmplitudeDifferentialRow_eq c t d k k₂ σ σ₂ τ₂ h
  · exact circularPressureSecondAmplitudeAlgebraicRow_eq c t d k k₂ σ σ₂ τ₂ h

theorem circularPressureQuadraticForcing_smul (c t d k σ amp : ℂ) (j : Fin 3) :
    circularPressureQuadraticForcing c t d (amp*k) (amp*σ) j =
      amp^2*circularPressureQuadraticForcing c t d k σ j := by
  fin_cases j
  · exact circularPressureQuadraticForcingFirstRow_smul c d k σ amp
  · change circularPressureQuadraticForcingDifferentialRow c t d (amp*k) (amp*σ) =
      amp^2*circularPressureQuadraticForcingDifferentialRow c t d k σ
    unfold circularPressureQuadraticForcingDifferentialRow
    ring
  · change circularPressureQuadraticForcingAlgebraicRow c t d (amp*k) (amp*σ) =
      amp^2*circularPressureQuadraticForcingAlgebraicRow c t d k σ
    unfold circularPressureQuadraticForcingAlgebraicRow
    ring

theorem circularPressureQuadraticForcing_eq_staged (c t d amp : ℂ) (j : Fin 3) :
    circularPressureQuadraticForcing c t d (amp*(d^2*stagedAxisB c))
      (amp*(2*d*stagedAxisA c (-(d^2)))) j =
      amp^2*stagedDoubledColumns c (-(d^2)) t 2 j := by
  rw [circularPressureQuadraticForcing_smul]
  congr 1
  fin_cases j
  · exact circularPressureQuadraticForcingFirstRow_eq_staged c t d
  · exact circularPressureQuadraticForcingDifferentialRow_eq_staged c t d
  · exact circularPressureQuadraticForcingAlgebraicRow_eq_staged c t d

end
end GarrenBoozer.Pressure
