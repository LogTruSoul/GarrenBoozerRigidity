import GarrenBoozer.Generic.ChartSevenCubicQuadraticBinormal73
import GarrenBoozer.Generic.DiskTermProducts
import GarrenBoozer.Generic.CircularCoefficientTargetMap

/-! The quadratic covariant curl in the characteristic 73 cubic factor quotient. -/

namespace GarrenBoozer.Generic
namespace ChartSevenCubic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

theorem z₂_off (i j : ℕ) (h : i+j ≠ 2) : z₂.coeff i j = 0 := by
  simp only [z₂, cache_eq, coeff_mul_scalar, cneg, cadd, u, v, coeff_term_mul, one_mul, homogeneous]
  split_ifs
  all_goals first | omega | simp only [zero_add, neg_zero, zero_mul]

theorem x₂_off (i j : ℕ) (h : i+j ≠ 2) : x₂.coeff i j = 0 := by
  simp [x₂, coeff_mul_scalar, homogeneous, h]

theorem y₂_off (i j : ℕ) (h : i+j ≠ 2) : y₂.coeff i j = 0 := by
  cases j with
  | zero => simp [y₂, DiskCoefficientEvaluation.primitiveV]
  | succ j => simp [y₂, DiskCoefficientEvaluation.primitiveV, coeff_mul_scalar, cneg, homogeneous,
      show i+j ≠ 1 by omega]

noncomputable def F₂ : Coefficients A := cache 1 (q₂.curlRow 2 1 κ τ P.pitch P.covU P.covV)

private theorem mapBaseTargets73 : (targets x y (RingHom.id _)).map E = P := by
  simpa only [P, RingHom.comp_id] using targets_map x y (RingHom.id _) E

set_option maxRecDepth 8192 in
theorem pitch00_73 : P.pitch.coeff 0 0 = E 42 := by
  rw [← mapBaseTargets73]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).pitch.coeff 0 0 = 42)

set_option maxRecDepth 8192 in
theorem pitch10_73 : P.pitch.coeff 1 0 = 0 := by
  rw [← mapBaseTargets73, ← E.map_zero]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).pitch.coeff 1 0 = 0)

set_option maxRecDepth 8192 in
theorem pitch01_73 : P.pitch.coeff 0 1 = 0 := by
  rw [← mapBaseTargets73, ← E.map_zero]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).pitch.coeff 0 1 = 0)

set_option maxRecDepth 8192 in
theorem covU11_73 : P.covU.coeff 1 1 = E 32 := by
  rw [← mapBaseTargets73]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covU.coeff 1 1 = 32)

set_option maxRecDepth 8192 in
theorem covU02_73 : P.covU.coeff 0 2 = 0 := by
  rw [← mapBaseTargets73, ← E.map_zero]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covU.coeff 0 2 = 0)

set_option maxRecDepth 8192 in
theorem covV20_73 : P.covV.coeff 2 0 = E 39 := by
  rw [← mapBaseTargets73]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covV.coeff 2 0 = 39)

set_option maxRecDepth 8192 in
theorem covV11_73 : P.covV.coeff 1 1 = 0 := by
  rw [← mapBaseTargets73, ← E.map_zero]
  exact congrArg E (by decide +kernel : (targets x y (RingHom.id _)).covV.coeff 1 1 = 0)

private theorem F₂01_formula :
    let w := P.pitch.coeff 0 0
    let α₁₀ := D a-τ*b
    let α₀₁ := -τ*c-w*a
    let γ₁₀ := D b+τ*a+w*c
    let γ₀₁ := D c-w*b
    let γ₁₁ := D (y₂.coeff 1 1)+τ*x₂.coeff 1 1+2*w*y₂.coeff 0 2
    let C₁₁ := c*γ₁₁+x₂.coeff 1 1*α₀₁+2*x₂.coeff 0 2*α₁₀+
      y₂.coeff 1 1*γ₀₁+2*y₂.coeff 0 2*γ₁₀-2*z₂.coeff 0 2*κ*a-P.covV.coeff 1 1
    let α₀₂ := D (x₂.coeff 0 2)-τ*y₂.coeff 0 2+κ*z₂.coeff 0 2-w*x₂.coeff 1 1
    let γ₀₂ := D (y₂.coeff 0 2)+τ*x₂.coeff 0 2-w*y₂.coeff 1 1
    let A₀₂ := a*α₀₂+b*γ₀₂+x₂.coeff 1 1*α₀₁+y₂.coeff 1 1*γ₀₁-P.covU.coeff 0 2
    F₂.coeff 0 1 = C₁₁-2*A₀₂ := by
  simp [F₂, q₂, q₁, Shape.curlRow, Shape.rawCovariant, vectorDot, Shape.fieldLine,
    Shape.toroidalChange, Shape.partial, leading, shapeTerm, add_shape_apply, add_toroidal_apply, mapCoefficients,
    cadd, csub, czero, cmul20, cmul11, cmul02, cmul10, cmul01, cmul00, homogeneous, derivative,
    u, v, DiskCoefficientEvaluation.scalar, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    z₂_off, x₂_off, y₂_off, y₂20_checked, pitch10_73, pitch01_73] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem F₂01_checked : F₂.coeff 0 1 = ⟨⟨![14,0,0]⟩, ⟨![10,63,72]⟩, ⟨![21,30,63]⟩⟩ := by
  rw [F₂01_formula]
  simp only [z₂02_checked, x₂11_checked, x₂02_checked, y₂11_checked, y₂02_checked, pitch00_73,
    covV11_73, covU02_73]
  ext i <;> fin_cases i <;> decide +kernel

noncomputable def h₂ : A := F₂.coeff 0 1*(a*E ((2*x.w)⁻¹))

set_option maxRecDepth 8192 in
theorem h₂_checked : h₂ = ⟨⟨![5,0,0]⟩, ⟨![10,72,4]⟩, ⟨![58,2,36]⟩⟩ := by
  rw [h₂, F₂01_checked]
  ext i <;> fin_cases i <;> decide +kernel

noncomputable def b₀ : A := 2*b*E x.w-D c

end ChartSevenCubic73

end GarrenBoozer.Generic
