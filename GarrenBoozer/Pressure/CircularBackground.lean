import GarrenBoozer.NearAxis.ClosureCoefficients
import GarrenBoozer.NearAxis.LowerShapeCoefficients

/-! Evaluation of the quadratic raw closure on the normalized circular,
reflection-symmetric pressure branch. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Matrix

noncomputable section

private def circleShapeTwo (A B C₂ : ℝ) : DiskJetData ℝ :=
  ⟨![uPoly + diskQuadratic A 0 C₂, vPoly + diskQuadratic 0 B 0, 0], 0⟩

private def circleCovariantU (w β₁ : ℝ) : DiskPolynomial ℝ :=
  C (-w) * vPoly + C (β₁+2*w) * uPoly*vPoly

private def circleCovariantV (w β₁ : ℝ) : DiskPolynomial ℝ :=
  C w*uPoly + C (-2*w)*uPoly^2 + C β₁*vPoly^2

private theorem homogeneousComponent_quadraticForm (a b c : ℝ) :
    homogeneousComponent 2 (diskQuadratic a b c) = diskQuadratic a b c := by
  apply homogeneousComponent_eq_self
  have hu := isHomogeneous_X (R := ℝ) (0 : Fin 2)
  have hv := isHomogeneous_X (R := ℝ) (1 : Fin 2)
  exact (((hu.pow 2).C_mul a).add
    ((hu.C_mul b).mul hv)).add ((hv.pow 2).C_mul c)

/-- The retained curl is computed directly from the cross-section tangents
and pressure covariant rows, with the free binormal correction set to zero. -/
theorem circleQuadratic_curl_of_rawRows (A B C₂ w β₁ : ℝ) :
    (circleShapeTwo A B C₂).curlRow 2 1 1 0 (C w)
      (circleCovariantU w β₁) (circleCovariantV w β₁) =
      C (w*(3*B+6-2*C₂+4*A)+β₁)*uPoly := by
  let u : DiskPolynomial ℝ := uPoly
  let v : DiskPolynomial ℝ := vPoly
  let P := C (2*w*(C₂-A))*u*v
  let Q := C (w*B)*(u^2-v^2)
  let highU := P*(C (2*A)*u)+Q*(C B*v)
  let highV := P*(C (2*C₂)*v)+Q*(C B*u)
  let a := w*(2*C₂-4*A+B-2)-β₁
  let b := w*(2*B+2)
  let c := -w*(2*C₂+B)-β₁
  have hU : (circleShapeTwo A B C₂).rawCovariant 1 1 0 (C w) (circleCovariantU w β₁) 0 =
      diskQuadratic 0 a 0 + highU := by
    simp [circleShapeTwo, circleCovariantU, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial, diskQuadratic,
      dotProduct, Fin.sum_univ_three, u, v, P, Q, highU, a, pderiv_X]
    simp only [map_ofNat]
    ring
  have hV : (circleShapeTwo A B C₂).rawCovariant 1 1 0 (C w) (circleCovariantV w β₁) 1 =
      diskQuadratic b 0 c + highV := by
    simp [circleShapeTwo, circleCovariantV, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial, diskQuadratic,
      dotProduct, Fin.sum_univ_three, u, v, P, Q, highV, b, c, pderiv_X]
    simp only [map_ofNat]
    ring
  have hu : u.IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : v.IsHomogeneous 1 := isHomogeneous_X _ _
  have hP : P.IsHomogeneous 2 := (hu.C_mul _).mul hv
  have hQ : Q.IsHomogeneous 2 := ((hu.pow 2).sub (hv.pow 2)).C_mul _
  have hhighU : VanishesBelow 3 highU :=
    vanishesBelow_of_homogeneous ((hP.mul (hu.C_mul _)).add (hQ.mul (hv.C_mul _)))
  have hhighV : VanishesBelow 3 highV :=
    vanishesBelow_of_homogeneous ((hP.mul (hv.C_mul _)).add (hQ.mul (hu.C_mul _)))
  have hu₂ : homogeneousComponent 2 (diskQuadratic 0 a 0 + highU) = diskQuadratic 0 a 0 := by
    rw [map_add, homogeneousComponent_quadraticForm, hhighU.homogeneousComponent_eq_zero (by decide), add_zero]
  have hv₂ : homogeneousComponent 2 (diskQuadratic b 0 c + highV) = diskQuadratic b 0 c := by
    rw [map_add, homogeneousComponent_quadraticForm, hhighV.homogeneousComponent_eq_zero (by decide), add_zero]
  rw [DiskJetData.curlRow, hU, hV, hu₂, hv₂]
  simp [transverseCurl, diskQuadratic, a, b, c, pderiv_X]
  simp only [map_ofNat]
  ring

/-- The circular quadratic pressure equation fixes the mean strength
coefficient in the branch of Theorem 1. A and C₂ are the two surviving
normal shape coefficients. The stated values are the two metric rows,
while B is the particular binormal coefficient from the Jacobian row. -/
theorem circular_pressure_mean_of_quadratic_closure (B₂₀ c A B C₂ : ℝ)
    (hA : A = (1/3)^2/2+B₂₀+c-1/7-1)
    (hC : C₂ = (1/3)^2/2+B₂₀-c-1/7)
    (hB : B = -1-2*A)
    (h : (circleShapeTwo A B C₂).curlRow 2 1 1 0 (C (1/3))
      (circleCovariantU (1/3) (12/7)) (circleCovariantV (1/3) (12/7)) = 0) :
    B₂₀ = 661/252 := by
  rw [circleQuadratic_curl_of_rawRows] at h
  have he := congrArg (eval (![1, 0] : Fin 2 → ℝ)) h
  simp [uPoly] at he
  linarith

end

end GarrenBoozer.Pressure
