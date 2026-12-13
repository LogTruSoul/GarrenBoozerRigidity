import GarrenBoozer.NearAxis.FrenetPolynomialRows

namespace GarrenBoozer.NearAxis

open Geometry MvPolynomial Matrix

noncomputable section

variable {R : Type*} [CommRing R]

/-- A simultaneous update of the normal and binormal shape at positive
order changes the retained Jacobian by the linearized planar determinant. -/
theorem jacobian_planarUpdate {n : ℕ} (hn : 0 < n) (U V Φ ΔΦ : ShapeVector R)
    (Xu Xv Yu Yv : DiskPolynomial R) (L : R)
    (hΦ₀ : (Φ 0).coeff 0 = 0) (hΦ₁ : (Φ 1).coeff 0 = 0) (hΦ₂ : (Φ 2).coeff 0 = L)
    (hXu : VanishesBelow n Xu) (hXv : VanishesBelow n Xv)
    (hYu : VanishesBelow n Yu) (hYv : VanishesBelow n Yv)
    (hΔΦ : ∀ i, VanishesBelow (n+1) (ΔΦ i)) :
    homogeneousComponent n
      (((U+![Xu,Yu,0]) ⨯₃ (V+![Xv,Yv,0])) ⬝ᵥ (Φ+ΔΦ)-(U ⨯₃ V) ⬝ᵥ Φ) =
      C ((V 1).coeff 0*L)*homogeneousComponent n Xu -
      C ((U 1).coeff 0*L)*homogeneousComponent n Xv -
      C ((V 0).coeff 0*L)*homogeneousComponent n Yu +
      C ((U 0).coeff 0*L)*homogeneousComponent n Yv := by
  let A := (U+![Xu,Yu,0]) ⨯₃ (V+![Xv,Yv,0])
  have hΔ := (dot_vanishesBelow (fun i => vanishesBelow_zero (A i)) hΔΦ).homogeneousComponent_eq_zero
    (by omega : n < 0+(n+1))
  have hQuadratic := (((hXu.mul hYv).sub (hYu.mul hXv)).mul_left (Φ 2)).homogeneousComponent_eq_zero
    (by omega : n < n+n)
  have he : A ⬝ᵥ (Φ+ΔΦ)-(U ⨯₃ V) ⬝ᵥ Φ =
      (V 1*Φ 2-V 2*Φ 1)*Xu - (U 1*Φ 2-U 2*Φ 1)*Xv -
      (V 0*Φ 2-V 2*Φ 0)*Yu + (U 0*Φ 2-U 2*Φ 0)*Yv +
      Φ 2*(Xu*Yv-Yu*Xv)+A ⬝ᵥ ΔΦ := by
    simp [A,cross_apply,dotProduct,Fin.sum_univ_three]
    ring
  change homogeneousComponent n (A ⬝ᵥ (Φ+ΔΦ)-(U ⨯₃ V) ⬝ᵥ Φ) = _
  rw [he,map_add,map_add,map_add,map_sub,map_sub,hΔ,hQuadratic,add_zero,add_zero,
    homogeneousComponent_mul_of_order hXu,homogeneousComponent_mul_of_order hXv,
    homogeneousComponent_mul_of_order hYu,homogeneousComponent_mul_of_order hYv]
  have h₀ : constantCoeff (Φ 0) = 0 := hΦ₀
  have h₁ : constantCoeff (Φ 1) = 0 := hΦ₁
  have h₂ : constantCoeff (Φ 2) = L := hΦ₂
  simp only [← constantCoeff_eq,map_sub,map_mul,h₀,h₁,h₂,mul_zero,sub_zero]

/-- The planar update applied to the actual Jacobian polynomial
of the Frenet shape representation. -/
theorem DiskJetData.rawJacobian_planarUpdate {n : ℕ} (hn : 0 < n)
    {q r : DiskJetData R} (hq : q.VanishesBelow 1) (hr : r.VanishesBelow (n+1))
    (hZ : r.shape 2 = 0) (L κ τ : R) (rhs : DiskPolynomial R) :
    homogeneousComponent n ((q+r).rawJacobian L κ τ rhs) =
      homogeneousComponent n (q.rawJacobian L κ τ rhs) +
      (C ((q.partial 1 1).coeff 0*L)*pderiv 0 (homogeneousComponent (n+1) (r.shape 0)) -
      C ((q.partial 0 1).coeff 0*L)*pderiv 1 (homogeneousComponent (n+1) (r.shape 0)) -
      C ((q.partial 1 0).coeff 0*L)*pderiv 0 (homogeneousComponent (n+1) (r.shape 1)) +
      C ((q.partial 0 0).coeff 0*L)*pderiv 1 (homogeneousComponent (n+1) (r.shape 1))) := by
  let Φ := q.toroidalTangent L κ τ
  have hΦ (i : Fin 3) : (Φ i).coeff 0 = ((![0,0,C L] : ShapeVector R) i).coeff 0 := by
    change constantCoeff ((![0,0,C L] : ShapeVector R) i+q.toroidalChange L κ τ i) = constantCoeff _
    rw [map_add,show constantCoeff (q.toroidalChange L κ τ i) = 0 from
      hq.toroidalChange L κ τ i 0 (by simp),add_zero]
  have hPart (j : Fin 2) : r.partial j = ![pderiv j (r.shape 0),pderiv j (r.shape 1),0] := by
    funext i
    fin_cases i <;> simp [DiskJetData.partial,hZ]
  have h := jacobian_planarUpdate hn (q.partial 0) (q.partial 1) Φ (r.toroidalChange L κ τ)
    (pderiv 0 (r.shape 0)) (pderiv 1 (r.shape 0)) (pderiv 0 (r.shape 1)) (pderiv 1 (r.shape 1)) L
    (by simpa using hΦ 0) (by simpa using hΦ 1) (by simpa using hΦ 2)
    ((hr 0).1.pderiv 0) ((hr 0).1.pderiv 1) ((hr 1).1.pderiv 0) ((hr 1).1.pderiv 1)
    (hr.toroidalChange L κ τ)
  simp only [DiskJetData.rawJacobian,DiskJetData.partial_add,DiskJetData.toroidalTangent_add,hPart,map_sub]
  dsimp only [Φ] at h
  rw [map_sub] at h
  simp only [homogeneousComponent_pderiv] at h
  linear_combination h

end

end GarrenBoozer.NearAxis
