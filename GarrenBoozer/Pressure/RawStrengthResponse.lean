import GarrenBoozer.Pressure.FieldResponse
import GarrenBoozer.NearAxis.FrenetPolynomialRows
import GarrenBoozer.NearAxis.DiskRay
import GarrenBoozer.NearAxis.AmplitudeJet

/-! The cubic-strength shape variation in the circular raw covariant
rows, and the resulting two components of the compensated curl. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- At positive transverse order, a strength correction changes the
normalized inverse-square jet by minus twice the correction. The two
old factors are needed only at their constant coefficients. -/
theorem normalizedInverseSquare_perturbation {R : Type*} [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) (b T z : DiskPolynomial R)
    (hb : b.coeff 0 = 1) (hT : T.coeff 0 = 1) (hz : VanishesBelow n z) :
    JetEq n ((b+z)^2*(T-2*z)) (b^2*T) := by
  have hsmall : VanishesBelow 1 (2*b*T-2*b^2) := by
    intro α hα
    have h0 : α = 0 := (Finsupp.degree_eq_zero_iff α).mp (by omega)
    subst α
    change constantCoeff (2*b*T-2*b^2) = 0
    change constantCoeff b = 1 at hb
    change constantCoeff T = 1 at hT
    simp [map_sub, map_mul, map_pow, map_ofNat, hb, hT]
  have hbig := ((hz.mul hz).mul (vanishesBelow_zero (T-4*b-2*z))).mono
    (by omega : n+1 ≤ n+n+0)
  have hdiff : (b+z)^2*(T-2*z)-b^2*T = z*(2*b*T-2*b^2)+(z*z)*(T-4*b-2*z) := by ring
  have h := (hz.mul hsmall).add hbig
  rw [← hdiff] at h
  intro α hα
  have hc := h α (by omega)
  simpa only [coeff_sub, sub_eq_zero] using hc

/-- The same change of inverse square first enters a transverse
covariant target one order higher, because its coordinate factor
vanishes at the axis. -/
theorem inverseSquare_perturbation_covariant {R : Type*} [CommRing R]
    {n : ℕ} (T z L : DiskPolynomial R) (hz : VanishesBelow n z) (hL : VanishesBelow 1 L) :
    JetEq n ((T-2*z)*L) (T*L) := by
  have h := ((hz.mul hL).mul_left 2)
  have he : T*L-(T-2*z)*L = 2*(z*L) := by ring
  rw [← he] at h
  intro α hα
  have hc := h α (by omega)
  exact (sub_eq_zero.mp (by simpa only [coeff_sub] using hc)).symm

/-- In the covariant rows the retained strength response only depends on
the base shape through first order. Terms mixing a cubic correction and
a higher base term have degree at least four. -/
theorem rawCovariant_cubicResponse_ignoreBaseExtension {R : Type*} [CommRing R]
    (q high r : DiskJetData R) (L κ τ : R) (pitch rhs : DiskPolynomial R) (j : Fin 2)
    (hhigh : high.VanishesBelow 2) (hr : r.VanishesBelow 3) :
    homogeneousComponent 3 (((q+high)+r).rawCovariant L κ τ pitch rhs j-(q+high).rawCovariant L κ τ pitch rhs j) =
      homogeneousComponent 3 ((q+r).rawCovariant L κ τ pitch rhs j-q.rawCovariant L κ τ pitch rhs j) := by
  let left := ((q+high)+r).rawCovariant L κ τ pitch rhs j-(q+high).rawCovariant L κ τ pitch rhs j
  let right := (q+r).rawCovariant L κ τ pitch rhs j-q.rawCovariant L κ τ pitch rhs j
  have h : left-right =
      (high.fieldLineChange L κ τ pitch ⬝ᵥ r.partial j) +
      (r.fieldLineChange L κ τ pitch ⬝ᵥ high.partial j) := by
    simp [left, right, DiskJetData.rawCovariant, DiskJetData.fieldLine_add,
      DiskJetData.partial_add, dotProduct, Fin.sum_univ_three, mul_add, add_mul]
    ring
  have h₁ : VanishesBelow 4 (high.fieldLineChange L κ τ pitch ⬝ᵥ r.partial j) :=
    dot_vanishesBelow (hhigh.fieldLineChange L κ τ pitch) (fun i => (hr i).1.pderiv j)
  have h₂ : VanishesBelow 4 (r.fieldLineChange L κ τ pitch ⬝ᵥ high.partial j) :=
    dot_vanishesBelow (hr.fieldLineChange L κ τ pitch) (fun i => (hhigh i).1.pderiv j)
  have hz := (h₁.add h₂).homogeneousComponent_eq_zero (by decide : 3 < 4)
  rw [← h, map_sub, sub_eq_zero] at hz
  exact hz

def cubicDiskForm (z : Fin 4 → K) : DiskPolynomial K :=
  C (z 0)*uPoly^3+C (z 1)*uPoly^2*vPoly+C (z 2)*uPoly*vPoly^2+C (z 3)*vPoly^3

def strengthBinormal (z : Fin 4 → K) : DiskPolynomial K :=
  -(C (3*z 0)*uPoly^2*vPoly+C (z 1)*uPoly*vPoly^2+C (z 2/3)*vPoly^3)

def strengthResponseShape (d : K) (z : Fin 4 → K) : DiskJetData K :=
  ⟨![uPoly+cubicDiskForm z, vPoly+strengthBinormal z, 0],
    ![C d*cubicDiskForm z, C d*strengthBinormal z, 0]⟩

def strengthResponseCurl (d : K) (z : Fin 4 → K) : DiskPolynomial K :=
  let shape := strengthResponseShape d z
  let U := shape.rawCovariant 1 1 0 (C (1/3)) 0 0
  let V := shape.rawCovariant 1 1 0 (C (1/3)) 0 1
  homogeneousComponent 2 (pderiv 0 V-pderiv 1 U)

/-- The normal shape equals the cubic field-strength mode. The binormal
particular shape is the zero-constant primitive of its negative normal
derivative, as required by the linear change of the Jacobian. -/
theorem strengthResponseShape_linearJacobian (z : Fin 4 → K) :
    pderiv 0 (cubicDiskForm z) + pderiv 1 (strengthBinormal z) = 0 := by
  have hThree : pderiv (1 : Fin 2) (3 : DiskPolynomial K) = 0 := (pderiv 1).map_natCast 3
  simp [cubicDiskForm, strengthBinormal, pderiv_X, hThree, map_mul, map_neg, map_ofNat]
  have h : 3*(z 2/3) = z 2 := by ring
  have h' := congrArg (C (σ := Fin 2)) h
  simp only [map_ofNat, map_mul] at h'
  linear_combination -(vPoly^2)*h'

private theorem strengthResponseCurl_coefficients (d : K) (z : Fin 4 → K) :
    let F := strengthResponseCurl d z
    eval ![1, 0] F = -2*z 0-d*z 1-(2/3)*z 2 ∧
    eval ![1, 1] F-eval ![1, 0] F-eval ![0, 1] F = -6*d*z 0-2*d*z 2-2*z 3 ∧
    eval ![0, 1] F = 2*z 0-d*z 1+(2/3)*z 2-3*d*z 3 := by
  let F := strengthResponseCurl d z
  have h (w : Fin 2 → K) : eval w F =
      (w 0)^2*(-2*z 0-d*z 1-(2/3)*z 2) +
      w 0*w 1*(-6*d*z 0-2*d*z 2-2*z 3) + (w 1)^2*(2*z 0-d*z 1+(2/3)*z 2-3*d*z 3) := by
    simp only [F, strengthResponseCurl, ← diskRayHom_coefficient]
    simp [strengthResponseShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      cubicDiskForm, strengthBinormal, dotProduct, Fin.sum_univ_three, pderiv_X, uPoly, vPoly, diskRayHom]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, coeff_two_product, Polynomial.mul_coeff_zero, mul_pow,
      Polynomial.coeff_X_pow, pow_two, Polynomial.coeff_C, Polynomial.coeff_X,
      Polynomial.coeff_one]
    norm_num
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa using h ![1, 0]
  · rw [h ![1, 1], h ![1, 0], h ![0, 1]]
    simp
    ring
  · simpa using h ![0, 1]

/-- On the explicit circular shape variation, the raw covariant curl
gives the staged column with exactly the manuscript's compensation. -/
theorem stagedCubicStrengthResponse_of_rawCovariants (d : K) (z : Fin 4 → K) :
    let F := strengthResponseCurl d z
    let f₂₀ := eval ![1, 0] F
    let f₀₂ := eval ![0, 1] F
    let f₁₁ := eval ![1, 1] F-f₂₀-f₀₂
    ![0, f₂₀ + 3*d*(f₁₁/2), f₀₂] = stagedCubicStrengthResponse d z := by
  intro F f₂₀ f₀₂ f₁₁
  obtain ⟨h₂₀, h₁₁, h₀₂⟩ := strengthResponseCurl_coefficients d z
  change f₂₀ = _ at h₂₀
  change f₁₁ = _ at h₁₁
  change f₀₂ = _ at h₀₂
  rw [h₂₀, h₁₁, h₀₂, stagedCubicStrengthResponse_formula d (-(d^2)/4) (by ring)]
  funext j
  fin_cases j <;> simp <;> ring

end

end GarrenBoozer.Pressure
