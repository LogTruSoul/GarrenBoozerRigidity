import GarrenBoozer.Generic.ChartSevenCubicQuadraticCurl73

/-! The normal coefficient of the quadratic curl in the cubic factor quotient. -/

namespace GarrenBoozer.Generic
namespace ChartSevenCubic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private theorem F₂10_formula :
    let w := P.pitch.coeff 0 0
    let α₁₀ := D a-τ*b
    let α₀₁ := -τ*c-w*a
    let γ₁₀ := D b+τ*a+w*c
    let γ₂₀ := τ*x₂.coeff 2 0+w*y₂.coeff 1 1
    let α₁₁ := D (x₂.coeff 1 1)-τ*y₂.coeff 1 1+κ*z₂.coeff 1 1+2*w*(x₂.coeff 0 2-x₂.coeff 2 0)
    let γ₁₁ := D (y₂.coeff 1 1)+τ*x₂.coeff 1 1+2*w*y₂.coeff 0 2
    let C₂₀ := c*γ₂₀+x₂.coeff 1 1*α₁₀+y₂.coeff 1 1*γ₁₀-z₂.coeff 1 1*κ*a-P.covV.coeff 2 0
    let A₁₁ := a*α₁₁+b*γ₁₁+2*x₂.coeff 2 0*α₀₁+x₂.coeff 1 1*α₁₀+
      y₂.coeff 1 1*γ₁₀-z₂.coeff 1 1*κ*a-P.covU.coeff 1 1
    F₂.coeff 1 0 = 2*C₂₀-A₁₁ := by
  simp [F₂, q₂, q₁, Shape.curlRow, Shape.rawCovariant, vectorDot, Shape.fieldLine,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients,
    cadd, csub, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    z₂_off, x₂_off, y₂_off, y₂20_checked, pitch10_73, pitch01_73] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem F₂10_checked : F₂.coeff 1 0 = ⟨⟨![0,0,0]⟩, ⟨![9,43,3]⟩, ⟨![54,50,66]⟩⟩ := by
  rw [F₂10_formula]
  simp only [z₂11_checked, x₂20_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked,
    pitch00_73, covU11_73, covV20_73]
  ext i <;> fin_cases i <;> decide +kernel

end ChartSevenCubic73
end GarrenBoozer.Generic
