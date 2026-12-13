import GarrenBoozer.Generic.LinearQuadraticSubprincipal
import GarrenBoozer.Generic.LinearFrequencyGeometry

/-! The quadratic raw curl at degree two in the Laurent frequency. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K]

private theorem frequencyRotation_diagonal (A B : K) :
    frequencyDiskRotation (C A*uPoly^2-C B*vPoly^2) = C (-2*(A+B))*uPoly*vPoly := by
  simp [frequencyDiskRotation,uPoly,vPoly,pderiv_X,map_mul,map_add,map_neg,map_ofNat]
  ring

private theorem frequencyRotation_mixed (A : K) :
    frequencyDiskRotation (C A*uPoly*vPoly) = C A*uPoly^2-C A*vPoly^2 := by
  simp [frequencyDiskRotation,uPoly,vPoly,pderiv_X]
  ring

set_option maxHeartbeats 1600000 in
/-- The top raw quadratic covariant variation has one mixed monomial
in the radial component and two pure squares in the other component. -/
theorem circularFrequencyQuadraticRawCovariant_trace_two (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let q := circularFrequencyQuadraticParticular x y s k t
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    let A := s^2*k*a^2/2
    let B := s^2*k*b^2/2
    let Q := -s^2*k
    let M := s*(t-2*a^2*w*k)
    let N := -b^2*M/2
    diskFrequencyLinear 2 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)) =
      C (a*s*M-4*w*a*A-2*w*a*B+w*b*Q)*uPoly*vPoly ∧
    diskFrequencyLinear 2 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)) =
      C (2*w*b*Q)*uPoly^2+C (b*s*N-w*b*Q+2*w*a*B)*vPoly^2 := by
  intro P κ τ q a b w A B Q M N
  let q₁ := principalEllipse x s k t
  let z := circularFrequencyQuadraticTangent x y s k t
  let X := circularFrequencyQuadraticNormal x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let θ := AddMonoidAlgebra.map (constantBaseFrequencyAngle s) (M := Fin 2 →₀ ℕ)
  let rz := singleShapeTerm θ 2 z
  let rx := singleShapeTerm θ 0 X
  let ry := singleShapeTerm θ 1 Y
  let D := q.fieldLine 1 κ τ P.pitch
  let L := diskFrequencyLinear (K:=K) 2
  have hQ : q = ((q₁+rz)+rx)+ry := rfl
  have hShape : q.shape = q₁.shape+rz.shape+rx.shape+ry.shape := rfl
  have hTor : q.toroidal = q₁.toroidal+rz.toroidal+rx.toroidal+ry.toroidal := rfl
  have hz : L z = 0 := by simpa [L,z] using circularFrequencyQuadraticTangent_trace x y s k t 2 (by decide)
  have hx : L X = C A*uPoly^2-C B*vPoly^2 := by
    simpa only [L,X,A,B,a,b,ite_true] using circularFrequencyQuadraticNormal_trace x y s k t 2 (by decide)
  have hy : L Y = C Q*uPoly*vPoly := by
    simpa only [L,Y,Q,ite_true] using circularFrequencyQuadraticBinormal_trace x y s k t 2 (by decide) ha h2
  have hX₁ : diskFrequencyLinear 1 X = C M*uPoly*vPoly := circularFrequencyQuadraticNormal_trace_one x y s k t hs ha h2
  have hY₁ : diskFrequencyLinear 1 Y = C N*vPoly^2 := circularFrequencyQuadraticBinormal_trace_one x y s k t hs ha h2
  have hz₁ : (diskFrequencyLinear 1 z).IsHomogeneous 2 :=
    diskFrequencyLinear_homogeneous (circularFrequencyQuadraticTangent_degree x y s k t) 1
  obtain ⟨hqS,hqD₀,hqD₁,hqD₂⟩ := principalEllipse_trace x s k t 2 (by decide)
  have hqTor (i : Fin 3) : L (q₁.toroidal i) = 0 := by
    fin_cases i
    · simpa using hqD₀
    · simpa using hqD₁
    · exact hqD₂
  have hLS (i : Fin 3) : L (q.shape i) = ![C A*uPoly^2-C B*vPoly^2,C Q*uPoly*vPoly,0] i := by
    rw [hShape,Pi.add_apply,Pi.add_apply,Pi.add_apply,L.map_add,L.map_add,L.map_add,
      show L (q₁.shape i) = 0 from hqS i,zero_add]
    fin_cases i
    · change L 0+L X+L 0 = _
      rw [L.map_zero,zero_add,add_zero,hx]
      rfl
    · change L 0+L 0+L Y = _
      rw [L.map_zero,zero_add,zero_add,hy]
      rfl
    · change L z+L 0+L 0 = 0
      rw [hz,L.map_zero,zero_add,zero_add]
  have hLT (i : Fin 3) : L (q.toroidal i) = ![C s*(C M*uPoly*vPoly),C s*(C N*vPoly^2),C s*diskFrequencyLinear 1 z] i := by
    rw [hTor,Pi.add_apply,Pi.add_apply,Pi.add_apply,L.map_add,L.map_add,L.map_add,hqTor,zero_add]
    fin_cases i
    · change L 0+L (θ X)+L 0 = _
      rw [L.map_zero,zero_add,add_zero]
      change diskFrequencyLinear 2 (AddMonoidAlgebra.map (constantBaseFrequencyAngle s) X) = C s*(C M*uPoly*vPoly)
      rw [diskFrequencyLinear_angle]
      change C s*diskFrequencyLinear 1 X = _
      rw [hX₁]
    · change L 0+L 0+L (θ Y) = _
      rw [L.map_zero,zero_add,zero_add]
      change diskFrequencyLinear 2 (AddMonoidAlgebra.map (constantBaseFrequencyAngle s) Y) = C s*(C N*vPoly^2)
      rw [diskFrequencyLinear_angle]
      change C s*diskFrequencyLinear 1 Y = _
      rw [hY₁]
    · change L (θ z)+L 0+L 0 = _
      rw [L.map_zero,add_zero,add_zero]
      exact diskFrequencyLinear_angle _ _ _
  have u1 := isHomogeneous_X (R:=K) (0:Fin 2)
  have v1 := isHomogeneous_X (R:=K) (1:Fin 2)
  have hS (i : Fin 3) : (L (q.shape i)).IsHomogeneous 2 := by
    rw [hLS]
    fin_cases i
    · exact ((u1.pow 2).C_mul _).sub ((v1.pow 2).C_mul _)
    · exact (u1.C_mul _).mul v1
    · exact isHomogeneous_zero _ _ _
  have hT (i : Fin 3) : (L (q.toroidal i)).IsHomogeneous 2 := by
    rw [hLT]
    fin_cases i
    · exact ((u1.C_mul _).mul v1).C_mul _
    · exact ((v1.pow 2).C_mul _).C_mul _
    · exact hz₁.C_mul _
  have hκ : frequencyLinear 2 κ = 0 := by simp [κ,frequencyLinear_input]
  have hτ : frequencyLinear 2 τ = 0 := by simp [τ,frequencyLinear_input]
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input 1 k 0 (by decide)
  have hτ₀ : frequencyBase τ = 0 := frequencyBase_input 0 t 0 (by decide)
  have hP : L P.pitch = 0 := by
    simpa only [L,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map 2 (circularTargets x y (RingHom.id K)).pitch
  have hP₀ : (diskFrequencyBase P.pitch).coeff 0 = w := by
    rw [coeff_diskFrequencyBase]
    change frequencyBase ((circularTargets x y constantBaseFrequencyOfScalar).pitch.coeff 0) = _
    have h : P.pitch.coeff 0 = constantBaseFrequencyOfScalar w := by
      change constantCoeff (C (constantBaseFrequencyOfScalar w)+
        C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2)) = _
      let c0 : DiskPolynomial (constantBaseFrequencies K) →+* constantBaseFrequencies K := constantCoeff
      have hu : c0 uPoly = 0 := constantCoeff_X _ 0
      have hv : c0 vPoly = 0 := constantCoeff_X _ 1
      have hh : c0 (uPoly^2+vPoly^2) = 0 := by rw [c0.map_add,map_pow c0,map_pow c0,hu,hv]; norm_num
      change c0 (C (constantBaseFrequencyOfScalar w)+C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2)) = _
      rw [c0.map_add,c0.map_mul,hh,mul_zero,add_zero]
      exact constantCoeff_C (Fin 2) _
    rw [show (circularTargets x y constantBaseFrequencyOfScalar).pitch = P.pitch from rfl,h,frequencyBase_ofScalar]
  obtain ⟨hD₀,hD₁,hD₂⟩ := diskFrequencyLinear_fieldLine_components 2 q κ τ P.pitch hκ hτ hP
  change L (D 0) = _ at hD₀
  change L (D 1) = _ at hD₁
  change L (D 2) = _ at hD₂
  simp only [hκ₀,hτ₀,map_zero,map_one,zero_mul,zero_sub,sub_zero,one_mul,add_zero] at hD₀ hD₁ hD₂
  have hShapeZ : L (q.shape 2) = 0 := hLS 2
  rw [hShapeZ,add_zero] at hD₀
  have hDorder (i : Fin 3) : VanishesBelow 2 (L (D i)) := by
    have hO (j) := vanishesBelow_of_homogeneous (hS j)
    have hA (j) := (frequencyDiskRotation_order (hO j)).mul_left (diskFrequencyBase P.pitch)
    fin_cases i
    · change VanishesBelow 2 (L (D 0))
      rw [hD₀]
      exact (vanishesBelow_of_homogeneous (hT 0)).add (hA 0)
    · change VanishesBelow 2 (L (D 1))
      rw [hD₁]
      exact (vanishesBelow_of_homogeneous (hT 1)).add (hA 1)
    · change VanishesBelow 2 (L (D 2))
      rw [hD₂]
      exact ((vanishesBelow_of_homogeneous (hT 2)).sub (hO 0)).add (hA 2)
  have hD₀p : homogeneousComponent 2 (L (D 0)) = C (s*M-2*w*(A+B))*uPoly*vPoly := by
    rw [hD₀,map_add,homogeneousComponent_eq_self (hT 0),hLS 0,Matrix.cons_val_zero,frequencyRotation_diagonal]
    have hAZ : (C (-2*(A+B))*uPoly*vPoly : DiskPolynomial K).IsHomogeneous 2 := (u1.C_mul _).mul v1
    rw [homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hAZ),hP₀,homogeneousComponent_eq_self hAZ,hLT 0]
    simp only [Matrix.cons_val_zero,map_sub,map_mul,map_add,map_neg,map_ofNat]
    ring
  have hD₁p : homogeneousComponent 2 (L (D 1)) = C (w*Q)*uPoly^2+C (s*N-w*Q)*vPoly^2 := by
    rw [hD₁,map_add,homogeneousComponent_eq_self (hT 1),hLS 1,Matrix.cons_val_one,Matrix.cons_val_zero,frequencyRotation_mixed]
    have hAZ : (C Q*uPoly^2-C Q*vPoly^2 : DiskPolynomial K).IsHomogeneous 2 :=
      ((u1.pow 2).C_mul _).sub ((v1.pow 2).C_mul _)
    rw [homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hAZ),hP₀,homogeneousComponent_eq_self hAZ,hLT 1]
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,map_sub,map_mul]
    ring
  have hrz := circularFrequency_single_order s 2 z (circularFrequencyQuadraticTangent_degree x y s k t)
  have hrx := circularFrequency_single_order s 0 X (circularFrequencyQuadraticNormal_degree x y s k t)
  have hry := circularFrequency_single_order s 1 Y (circularFrequencyQuadraticBinormal_degree x y s k t)
  obtain ⟨B0,B1⟩ := principalEllipse_base_velocity x y s k t
  change homogeneousComponent 1 (diskFrequencyBase (q₁.fieldLine 1 κ τ P.pitch 0)) = _ at B0
  change homogeneousComponent 1 (diskFrequencyBase (q₁.fieldLine 1 κ τ P.pitch 1)) = _ at B1
  have hDP (i : Fin 3) : homogeneousComponent 1 (diskFrequencyBase (D i)) =
      homogeneousComponent 1 (diskFrequencyBase (q₁.fieldLine 1 κ τ P.pitch i)) := by
    have he := q₁.fieldLine_add (rz+rx+ry) 1 κ τ P.pitch
    have hr : (rz+rx+ry).VanishesBelow 2 := (hrz.add hrx).add hry
    have hEq : q = q₁+(rz+rx+ry) := by
      simp only [hQ,DiskJetData.add_assoc]
    change homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ P.pitch i)) = _
    rw [hEq,he,Pi.add_apply,(diskFrequencyBase (K:=K)).map_add,map_add,
      (diskFrequencyBase_order (hr.fieldLineChange 1 κ τ P.pitch i)).homogeneousComponent_eq_zero (by decide),add_zero]
  have hAxis (j : Fin 2) (i : Fin 3) : (diskFrequencyBase (q.partial j i)).coeff 0 =
      (pderiv j (diskFrequencyBase (q₁.shape i))).coeff 0 := by
    rw [coeff_diskFrequencyBase,hQ,DiskJetData.partial_axis_add hry,DiskJetData.partial_axis_add hrx,
      DiskJetData.partial_axis_add hrz,← coeff_diskFrequencyBase]
    exact congrArg (fun p : DiskPolynomial K => p.coeff 0) (diskFrequencyBase_pderiv (q₁.shape i) j)
  obtain ⟨hQx,hQy,hQz⟩ := principalEllipse_base x s k t
  change diskFrequencyBase (q₁.shape 0) = _ at hQx
  change diskFrequencyBase (q₁.shape 1) = _ at hQy
  change diskFrequencyBase (q₁.shape 2) = _ at hQz
  have hU : L P.covariantU = 0 := by
    simpa only [L,P,RingHom.comp_id,circularTargets_map_covariantU] using
      diskScalar_zero_of_map 2 (circularTargets x y (RingHom.id K)).covariantU
  have hV : L P.covariantV = 0 := by
    simpa only [L,P,RingHom.comp_id,circularTargets_map_covariantV] using
      diskScalar_zero_of_map 2 (circularTargets x y (RingHom.id K)).covariantV
  have hD0 : homogeneousComponent (1+1) (diskFrequencyLinear 2 (q.fieldLine 1 κ τ P.pitch 0)) =
      C (s*M-2*w*(A+B))*uPoly*vPoly := hD₀p
  have hD1 : homogeneousComponent (1+1) (diskFrequencyLinear 2 (q.fieldLine 1 κ τ P.pitch 1)) =
      C (w*Q)*uPoly^2+C (s*N-w*Q)*vPoly^2 := hD₁p
  have hB0 : homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ P.pitch 0)) = C (-w*a)*vPoly :=
    (hDP 0).trans B0
  have hB1 : homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ P.pitch 1)) = C (w*b)*uPoly :=
    (hDP 1).trans B1
  have hS0 : diskFrequencyLinear 2 (q.shape 0) = C A*uPoly^2-C B*vPoly^2 := hLS 0
  have hS1 : diskFrequencyLinear 2 (q.shape 1) = C Q*uPoly*vPoly := hLS 1
  rw [diskFrequencyLinear_covariant_degree 2 q κ τ _ _ 1 hS hShapeZ hDorder hV,
    diskFrequencyLinear_covariant_degree 2 q κ τ _ _ 0 hS hShapeZ hDorder hU]
  dsimp only []
  simp only [hAxis,hQx,hQy,hQz,hD0,hD1,hB0,hB1,hS0,hS1]
  constructor <;> simp only [pderiv_X,uPoly,vPoly,pderiv_mul,pderiv_pow,pderiv_C,map_add,map_sub,map_mul,map_neg,map_pow,
    Pi.single_apply,ite_true,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
    zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero,coeff_C,AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply,map_zero,map_ofNat] <;> ring

/-- The degree-two coefficient of the exact raw quadratic curl is purely
normal. In particular the coefficient supplying the free binormal term
has upper frequency degree one. -/
theorem circularFrequencyQuadraticRawCurl_trace_two (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let q := circularFrequencyQuadraticParticular x y s k t
    diskFrequencyLinear 2 (q.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV) =
      C (s^2*(2*x.w*(2*x.eta^4-1)/x.eta*k-x.eta*t))*uPoly := by
  intro P κ τ q
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let A := s^2*k*a^2/2
  let B := s^2*k*b^2/2
  let Q := -s^2*k
  let M := s*(t-2*a^2*w*k)
  let N := -b^2*M/2
  obtain ⟨hA,hC⟩ := circularFrequencyQuadraticRawCovariant_trace_two x y s k t hs ha h2
  change diskFrequencyLinear 2 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)) =
    C (a*s*M-4*w*a*A-2*w*a*B+w*b*Q)*uPoly*vPoly at hA
  change diskFrequencyLinear 2 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)) =
    C (2*w*b*Q)*uPoly^2+C (b*s*N-w*b*Q+2*w*a*B)*vPoly^2 at hC
  rw [DiskJetData.curlRow,transverseCurl,map_sub (diskFrequencyLinear (K:=K) 2),diskFrequencyLinear_pderiv,
    diskFrequencyLinear_pderiv,hA,hC]
  have hPD (i : Fin 2) (j : ℕ) : pderiv i (j : DiskPolynomial K) = 0 := by
    rw [← map_natCast C j,pderiv_C]
  simp only [pderiv_X,uPoly,vPoly,pderiv_mul,pderiv_pow,pderiv_C,map_add,map_sub,map_mul,map_neg,map_pow,
    Pi.single_apply,ite_true,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
    zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero,Nat.cast_ofNat,map_ofNat]
  have hPD2 (i : Fin 2) : pderiv i (2 : DiskPolynomial K) = 0 := hPD i 2
  have hPD4 (i : Fin 2) : pderiv i (4 : DiskPolynomial K) = 0 := hPD i 4
  simp only [hPD2,hPD4,mul_zero,zero_mul,zero_add,add_zero]
  have h : 3*w*b*Q+4*w*a*A+2*w*a*B-a*s*M = s^2*(2*w*(2*a^4-1)/a*k-a*t) := by
    dsimp [a,b,w,Q,A,B,M]
    field_simp [ha,h2]
    ring
  have H := congrArg (C (σ:=Fin 2)) h
  simp only [map_add,map_mul,map_neg,map_pow,map_sub,map_ofNat] at H
  linear_combination uPoly*H

end

end GarrenBoozer.Generic
