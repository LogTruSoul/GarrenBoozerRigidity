import GarrenBoozer.Pressure.DerivedFirstRow
import GarrenBoozer.Pressure.LinearSymbol

/-! Exact identification of the geometric cubic rows with the staged symbol. -/

namespace GarrenBoozer.Pressure
open Matrix
open Coefficients

private theorem stagedPressureK_algebraic (c t d : ℂ) : stagedPressureK c (-(d^2)) t 2 =
    (105840*c^2+37044*c*d^2+522732*c+7938*d^4+171045*d^2-42336*t+243520)/7938 := by
  norm_num [stagedPressureK, stagedDoubledColumns, entryPart, columnScale, columnScales,
    columnEntries, evalBivariate, evalInt, evalCoeffs]
  ring

private theorem stagedPressureS_algebraic (c t d : ℂ) : stagedPressureS c (-(d^2)) t 2 =
    (-63504*c^2+10584*c*d^2+147336*c+2772*d^2+85763)/2646 := by
  norm_num [stagedPressureS, stagedDoubledColumns, entryPart, columnScale, columnScales,
    columnEntries, evalBivariate, evalInt, evalCoeffs]
  ring

/-- On the normalized circular branch, inserting the linearized Riccati relation into the
cubic algebraic curl of the explicit modal shape gives the last staged symbol row. -/
theorem circularPressureDerivedAlgebraicRow_eq_staged (c t d k σ τ : ℂ)
    (h : d*σ + 2*τ = 0) :
    circularPressureDerivedAlgebraicRow c t d k σ =
      stagedPressureK c (-(d^2)) t 2 * k + stagedPressureS c (-(d^2)) t 2 * τ := by
  rw [circularPressureDerivedAlgebraicRow_eq, stagedPressureK_algebraic, stagedPressureS_algebraic]
  linear_combination ((63504*c^2-10584*c*d^2-147336*c-2772*d^2-85763)/5292) * h


private theorem stagedPressureK_differential (c t d : ℂ) : stagedPressureK c (-(d^2)) t 1 =
    (-7560*c^2-19656*c*d^2-43458*c-3969*d^4-9747*d^2+3024*t-22802)/567 := by
  norm_num [stagedPressureK, stagedDoubledColumns, entryPart, columnScale, columnScales,
    columnEntries, evalBivariate, evalInt, evalCoeffs]
  ring

private theorem stagedPressureS_differential (c t d : ℂ) : stagedPressureS c (-(d^2)) t 1 =
    (-465696*c^2-10584*c*d^2+59556*c+24444*d^2-42336*t+287395)/2646 := by
  norm_num [stagedPressureS, stagedDoubledColumns, entryPart, columnScale, columnScales,
    columnEntries, evalBivariate, evalInt, evalCoeffs]
  ring

/-- With the Riccati relation imposed, the cubic differential curl of the explicit
modal shape gives the middle staged symbol row. -/
theorem circularPressureDerivedDifferentialRow_eq_staged (c t d k σ τ : ℂ)
    (h : d*σ + 2*τ = 0) :
    circularPressureDerivedDifferentialRow c t d k σ =
      stagedPressureK c (-(d^2)) t 1 * k + stagedPressureS c (-(d^2)) t 1 * τ := by
  rw [circularPressureDerivedDifferentialRow_eq, stagedPressureK_differential,
    stagedPressureS_differential]
  linear_combination ((465696*c^2+10584*c*d^2-59556*c-24444*d^2+42336*t-287395)/5292) * h


/-- With the Riccati relation imposed, the quadratic curl gives the first staged symbol row. -/
theorem circularPressureDerivedFirstRow_eq_staged (c t d k σ τ : ℂ)
    (h : d*σ + 2*τ = 0) :
    circularPressureDerivedFirstRow c d k σ =
      stagedPressureK c (-(d^2)) t 0 * k + stagedPressureS c (-(d^2)) t 0 * τ := by
  rw [circularPressureDerivedFirstRow_eq c d k τ σ h]
  norm_num [stagedPressureK, stagedPressureS, stagedDoubledColumns, entryPart, columnScale,
    columnScales, columnEntries, evalBivariate, evalInt, evalCoeffs]
  ring

/-- Both columns of the normalized first pressure symbol agree with the covariant
curl rows obtained on the particular modal shapes. -/
theorem circularPressureDerivedRows_eq_staged (c t d k σ τ : ℂ)
    (h : d*σ + 2*τ = 0) :
    (![circularPressureDerivedFirstRow c d k σ,
      circularPressureDerivedDifferentialRow c t d k σ,
      circularPressureDerivedAlgebraicRow c t d k σ] : Fin 3 → ℂ) =
      fun j ↦ stagedPressureK c (-(d^2)) t j * k + stagedPressureS c (-(d^2)) t j * τ := by
  funext j
  fin_cases j
  · exact circularPressureDerivedFirstRow_eq_staged c t d k σ τ h
  · exact circularPressureDerivedDifferentialRow_eq_staged c t d k σ τ h
  · exact circularPressureDerivedAlgebraicRow_eq_staged c t d k σ τ h

end GarrenBoozer.Pressure
