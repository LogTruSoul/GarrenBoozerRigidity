import GarrenBoozer.Generic.LinearCubicMixedTrace
import GarrenBoozer.Generic.LinearQuadraticResidues

/-! Cancellation in the degree-zero quadratic curl for a pure torsion variation. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem transverseCoefficient_component (p : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (homogeneousComponent (i+j) p) i j = transverseCoefficient p i j := by
  unfold transverseCoefficient
  rw [coeff_homogeneousComponent]
  simp [map_add,Finsupp.degree_single]

private theorem transverseCoefficient_rotation_02 (p : DiskPolynomial K) :
    transverseCoefficient (frequencyDiskRotation p) 0 2 = -transverseCoefficient p 1 1 := by
  rw [frequencyDiskRotation,transverseCoefficient_sub,transverseCoefficient_u_zero,
    show transverseCoefficient (vPoly*pderiv 0 p) 0 2 = transverseCoefficient (pderiv 0 p) 0 1 from
      transverseCoefficient_v_succ _ 0 1,transverseCoefficient_pderiv_u]
  simp

private theorem transverseCoefficient_rotation_11 (p : DiskPolynomial K) :
    transverseCoefficient (frequencyDiskRotation p) 1 1 =
      2*transverseCoefficient p 0 2-2*transverseCoefficient p 2 0 := by
  rw [frequencyDiskRotation,transverseCoefficient_sub,transverseCoefficient_u_succ,
    transverseCoefficient_v_succ,transverseCoefficient_pderiv_u,transverseCoefficient_pderiv_v]
  norm_num

private theorem transverseCoefficient_traceZero_product (P Q : DiskPolynomial (constantBaseFrequencies K))
    (i j : Fin 2) :
    let E := diskFrequencyLinear (K:=K) 0
    let B := diskFrequencyBase (K:=K)
    transverseCoefficient (E (homogeneousComponent 1 (pderiv i P*pderiv j Q))) 0 1 =
      (pderiv i (B P)).coeff 0*transverseCoefficient (pderiv j (homogeneousComponent 2 (E Q))) 0 1 +
      (pderiv j (E Q)).coeff 0*transverseCoefficient (pderiv i (homogeneousComponent 2 (B P))) 0 1 +
      (pderiv i (E P)).coeff 0*transverseCoefficient (pderiv j (homogeneousComponent 2 (B Q))) 0 1 +
      (pderiv j (B Q)).coeff 0*transverseCoefficient (pderiv i (homogeneousComponent 2 (E P))) 0 1 := by
  intro E B
  rw [show E = diskFrequencyLinear (K:=K) 0 from rfl,diskFrequencyLinear_homogeneous_derivative_product]
  simp only [transverseCoefficient_add,transverseCoefficient_scalar]
  rfl

set_option maxHeartbeats 400000 in
private theorem disksFieldLine_torsion_trace (q : DiskJetData (constantBaseFrequencies K))
    (κ τ : constantBaseFrequencies K) (p : DiskPolynomial (constantBaseFrequencies K)) (t : K)
    (hκ : frequencyLinear 0 κ=0) (hκ₀ : frequencyBase κ=1) (hτ : frequencyLinear 0 τ=t)
    (hτ₀ : frequencyBase τ=0) (hp : diskFrequencyLinear 0 p=0) :
    let E := diskFrequencyLinear (K:=K) 0
    let B := diskFrequencyBase (K:=K)
    let D := q.fieldLine 1 κ τ p
    E (D 0) = E (q.toroidal 0)-C t*B (q.shape 1)+E (q.shape 2)+B p*frequencyDiskRotation (E (q.shape 0)) ∧
    E (D 1) = E (q.toroidal 1)+C t*B (q.shape 0)+B p*frequencyDiskRotation (E (q.shape 1)) ∧
    E (D 2) = E (q.toroidal 2)-E (q.shape 0)+B p*frequencyDiskRotation (E (q.shape 2)) := by
  intro E B D
  have hline (i : Fin 3) : E (D i) = E (q.toroidalChange 1 κ τ i)+B p*frequencyDiskRotation (E (q.shape i)) := by
    have hZ : E ((![0,0,C 1] : ShapeVector (constantBaseFrequencies K)) i) = 0 := by
      fin_cases i
      · exact E.map_zero
      · exact E.map_zero
      · exact diskFrequencyLinear_const 0 1
    change E (( (![0,0,C 1] : ShapeVector (constantBaseFrequencies K)) + q.fieldLineChange 1 κ τ p) i) = _
    rw [Pi.add_apply,E.map_add,hZ,zero_add,DiskJetData.fieldLineChange,E.map_add]
    congr 1
    change diskFrequencyLinear 0 (p*(uPoly*pderiv 1 (q.shape i)-vPoly*pderiv 0 (q.shape i))) = _
    rw [diskFrequencyLinear_mul,hp,zero_mul,add_zero,diskFrequencyLinear_angular]
    rfl
  rw [hline 0,hline 1,hline 2]
  have hτq (g : DiskPolynomial (constantBaseFrequencies K)) : E (C τ*g) = C t*B g := by
    change diskFrequencyLinear 0 (C τ*g) = _
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hτ,hτ₀,map_zero,zero_mul,zero_add]
  have hκq (g : DiskPolynomial (constantBaseFrequencies K)) : E (C κ*g) = E g := by
    change diskFrequencyLinear 0 (C κ*g) = _
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hκ,hκ₀,map_zero,map_one,one_mul,zero_mul,add_zero]
  have hF₀ : q.toroidalChange 1 κ τ 0 = q.toroidal 0-C (1*τ)*q.shape 1+C (1*κ)*q.shape 2 := rfl
  have hF₁ : q.toroidalChange 1 κ τ 1 = q.toroidal 1+C (1*τ)*q.shape 0 := rfl
  have hF₂ : q.toroidalChange 1 κ τ 2 = q.toroidal 2-C (1*κ)*q.shape 0 := rfl
  rw [hF₀,hF₁,hF₂]
  simp only [one_mul,E.map_add,E.map_sub,hτq,hκq,and_self]

private theorem torsion_curl_product_projection (P Q : DiskPolynomial (constantBaseFrequencies K))
    (p₁ p₂ q₁ q₂ r₁ r₂ h₁ h₂ : K)
    (hP : homogeneousComponent 1 (diskFrequencyBase P) = C p₁*uPoly+C p₂*vPoly)
    (hQ : homogeneousComponent 1 (diskFrequencyBase Q) = C q₁*uPoly+C q₂*vPoly)
    (hR : homogeneousComponent 1 (diskFrequencyLinear 0 P) = C r₁*uPoly+C r₂*vPoly)
    (hH : homogeneousComponent 1 (diskFrequencyLinear 0 Q) = C h₁*uPoly+C h₂*vPoly) :
    let E := diskFrequencyLinear (K:=K) 0
    let B := diskFrequencyBase (K:=K)
    transverseCoefficient (E (homogeneousComponent 1 (pderiv 0 P*pderiv 1 Q-pderiv 1 P*pderiv 0 Q))) 0 1 =
      2*p₁*transverseCoefficient (E Q) 0 2 + h₂*transverseCoefficient (B P) 1 1 +
      2*r₁*transverseCoefficient (B Q) 0 2 + q₂*transverseCoefficient (E P) 1 1 -
      (p₂*transverseCoefficient (E Q) 1 1 + 2*h₁*transverseCoefficient (B P) 0 2 +
       r₂*transverseCoefficient (B Q) 1 1 + 2*q₁*transverseCoefficient (E P) 0 2) := by
  intro E B
  rw [map_sub,E.map_sub,transverseCoefficient_sub]
  change transverseCoefficient (diskFrequencyLinear 0 (homogeneousComponent 1 (pderiv 0 P*pderiv 1 Q))) 0 1-
    transverseCoefficient (diskFrequencyLinear 0 (homogeneousComponent 1 (pderiv 1 P*pderiv 0 Q))) 0 1 = _
  rw [transverseCoefficient_traceZero_product,transverseCoefficient_traceZero_product]
  simp only [pderiv_axis_homogeneous_one, hP,hQ,hR,hH, map_add,pderiv_C_mul,uPoly,vPoly,pderiv_X,
    Pi.single_eq_same,Pi.single_eq_of_ne (show (0:Fin 2) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (1:Fin 2) ≠ 0 by decide),
    mul_zero,mul_one,add_zero,zero_add,coeff_C,ite_eq_left rfl,ite_true]
  simp only [transverseCoefficient_pderiv_u,transverseCoefficient_pderiv_v,Nat.cast_zero,Nat.cast_one,
    zero_add,one_mul,Nat.reduceAdd,transverseCoefficient_component _ 1 1,transverseCoefficient_component _ 0 2]
  ring

set_option maxHeartbeats 1100000 in
theorem circularFrequencyQuadraticCurl_torsion_trace_zero (x : CircularParameters K) (y : CircularCompletion K)
    (s t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    frequencyLinear 0 (transverseCoefficient (circularFrequencyQuadraticCurl x y s 0 t) 0 1) = 0 := by
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let σ := -(2*w*(1-a^4)*0+2*a^2*t)/s
  let Z := circularFrequencyQuadraticTangent x y s 0 t
  let X := circularFrequencyQuadraticNormal x y s 0 t
  let Y := circularFrequencyQuadraticBinormal x y s 0 t
  let q₁ := principalEllipse x s 0 t
  let κ := baseFrequencyInput (F:=K) 1 0 0 (by decide)
  let κInv := baseFrequencyInput (F:=K) 1 (-0) 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let α := constantBaseFrequencyOfScalar a*κInv
  let γ := κ*constantBaseFrequencyOfScalar b
  let β := baseFrequencyInput 0 σ (-1) (by decide)*γ
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let θ := AddMonoidAlgebra.map (constantBaseFrequencyAngle s) (M:=Fin 2 →₀ ℕ)
  let rz := singleShapeTerm θ 2 Z
  let rx := singleShapeTerm θ 0 X
  let ry := singleShapeTerm θ 1 Y
  let q := circularFrequencyQuadraticParticular x y s 0 t
  let B := diskFrequencyBase (K:=K)
  let E := diskFrequencyLinear (K:=K) 0
  let R := diskFrequencyLinear (K:=K) (-1)
  let D := q.fieldLine 1 κ τ P.pitch
  let D₁ := q₁.fieldLine 1 κ τ P.pitch
  let U₂ := quadraticDiskForm (w*t) 0 (-w*t)
  let V₂ := quadraticDiskForm 0 (-2*b^2*w*t) 0
  let Z₂ := quadraticDiskForm 0 t 0
  let BXuv := transverseCoefficient (B X) 1 1
  let BYvv := transverseCoefficient (B Y) 0 2
  have ha' : a ≠ 0 := ha
  have hκb : frequencyBase κ = 1 := frequencyBase_input _ _ _ _
  have hκe : frequencyLinear 0 κ = 0 := by simp [κ,frequencyLinear_input]
  have hκInvb : frequencyBase κInv = 1 := frequencyBase_input _ _ _ _
  have hκInve : frequencyLinear 0 κInv = 0 := by simp [κInv,frequencyLinear_input]
  have hτb : frequencyBase τ = 0 := frequencyBase_input _ _ _ _
  have hτe : frequencyLinear 0 τ = t := by simp [τ,frequencyLinear_input]
  have hMul (p q : constantBaseFrequencies K) : frequencyBase (p*q) = frequencyBase p*frequencyBase q :=
    (frequencyBaseHom (K:=K)).map_mul p q
  have ha₀ : frequencyBase α = a := by simp [α,hMul,hκInvb,frequencyBase_ofScalar]
  have hb₀ : frequencyBase β = 0 := by simp [β,hMul,frequencyBase_input]
  have hc₀ : frequencyBase γ = b := by simp [γ,hMul,hκb,frequencyBase_ofScalar]
  have ha₁ : frequencyLinear 0 α = 0 := by simp [α,frequencyLinear_mul,hκInve,frequencyLinear_ofScalar]
  have hb₁ : frequencyLinear 0 β = 0 := by simp [β,γ,frequencyLinear_mul,frequencyLinear_input,frequencyBase_input]
  have hc₁ : frequencyLinear 0 γ = 0 := by simp [γ,frequencyLinear_mul,hκe,frequencyLinear_ofScalar]
  have hq : q = q₁+(rz+rx+ry) := by
    change ((q₁+rz)+rx)+ry = _
    simp only [DiskJetData.add_assoc]
  have hx := circularFrequencyQuadraticNormal_degree x y s 0 t
  have hy := circularFrequencyQuadraticBinormal_degree x y s 0 t
  have hz := circularFrequencyQuadraticTangent_degree x y s 0 t
  have hOrd : (rz+rx+ry).VanishesBelow 2 := ((circularFrequency_single_order s 2 Z hz).add
    (circularFrequency_single_order s 0 X hx)).add (circularFrequency_single_order s 1 Y hy)
  have hEshape (i : Fin 3) : E (q₁.shape i) = 0 := by
    fin_cases i
    · change diskFrequencyLinear 0 (C α*uPoly) = 0
      simp only [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyLinear_X,uPoly,ha₁,map_zero,mul_zero,zero_mul,add_zero]
    · change diskFrequencyLinear 0 (C β*uPoly+C γ*vPoly) = 0
      simp only [map_add,diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyLinear_X,uPoly,vPoly,hb₁,hc₁,
        map_zero,mul_zero,zero_mul,add_zero]
    · change E 0 = 0
      exact E.map_zero
  have hBshape₀ : B (q₁.shape 0) = C a*uPoly := by
    change B (C α*uPoly) = _
    rw [B.map_mul,show B (C α) = C a from by rw [show B = diskFrequencyBase from rfl,diskFrequencyBase_C,ha₀]]
    rw [show B uPoly = uPoly from diskFrequencyBase_X 0]
  have hBshape₁ : B (q₁.shape 1) = C b*vPoly := by
    change diskFrequencyBase (C β*uPoly+C γ*vPoly) = _
    rw [show diskFrequencyBase (C β*uPoly+C γ*vPoly) = B (C β*uPoly+C γ*vPoly) from rfl,
      B.map_add,B.map_mul,B.map_mul,show B (C β) = 0 from by rw [show B = diskFrequencyBase from rfl,diskFrequencyBase_C,hb₀,map_zero],
      show B (C γ) = C b from by rw [show B = diskFrequencyBase from rfl,diskFrequencyBase_C,hc₀],
      show B vPoly = vPoly from diskFrequencyBase_X 1,zero_mul,zero_add]
  have hBshape₂ : B (q₁.shape 2) = 0 := B.map_zero
  have hShapes : q.shape 0 = q₁.shape 0+X ∧ q.shape 1 = q₁.shape 1+Y ∧ q.shape 2 = Z := by
    rw [hq]
    change q₁.shape 0+(0+X+0) = _ ∧ q₁.shape 1+(0+0+Y) = _ ∧ 0+(Z+0+0) = _
    simp
  have hTs : q.toroidal 0 = q₁.toroidal 0+θ X ∧ q.toroidal 1 = q₁.toroidal 1+θ Y ∧ q.toroidal 2=θ Z := by
    rw [hq]
    change q₁.toroidal 0+(0+θ X+0) = _ ∧ q₁.toroidal 1+(0+0+θ Y) = _ ∧ 0+(θ Z+0+0) = _
    simp
  have hX : E X = U₂ := by
    have h := circularFrequencyQuadraticNormal_curvature_trace_zero x y s 0 t hs ha
    change diskFrequencyLinear 0 (C κ*X) = _ at h
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hκe,hκb,map_zero,map_one,zero_mul,one_mul,add_zero] at h
    simpa only [E,U₂,quadraticDiskForm,a,b,w,mul_zero,zero_add,zero_mul,map_zero,add_zero,zero_sub,neg_mul] using h
  have hY : E Y = V₂ := by
    have h := circularFrequencyQuadraticBinormal_inverse_trace_zero x y s 0 t hs ha
    change diskFrequencyLinear 0 (C κInv*Y) = _ at h
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hκInve,hκInvb,map_zero,map_one,zero_mul,one_mul,add_zero] at h
    simpa only [E,V₂,quadraticDiskForm,a,b,w,mul_zero,zero_add,zero_mul,map_zero,add_zero,mul_assoc] using h
  have hZ : E Z = Z₂ := by
    simpa only [Z₂,quadraticDiskForm,map_zero,zero_mul,zero_add,add_zero,mul_zero,sub_zero] using
      circularFrequencyQuadraticTangent_trace_zero x y s 0 t hs ha (by norm_num)
  have hS₀ : E (q.shape 0) = U₂ := by rw [hShapes.1,E.map_add,hEshape 0,zero_add,hX]
  have hS₁ : E (q.shape 1) = V₂ := by rw [hShapes.2.1,E.map_add,hEshape 1,zero_add,hY]
  have hS₂ : E (q.shape 2) = Z₂ := by rw [hShapes.2.2,hZ]
  have hBX : transverseCoefficient (B (q.shape 0)) 1 1 = BXuv := by
    rw [hShapes.1,B.map_add,hBshape₀,transverseCoefficient_add,transverseCoefficient_scalar]
    simp [BXuv,transverseCoefficient,uPoly,coeff_X]
  have hBY : transverseCoefficient (B (q.shape 1)) 0 2 = BYvv := by
    rw [hShapes.2.1,B.map_add,hBshape₁,transverseCoefficient_add,transverseCoefficient_scalar,
      show transverseCoefficient (vPoly : DiskPolynomial K) 0 2 = 0 from by
        rw [show (vPoly : DiskPolynomial K) = vPoly*1 from (mul_one _).symm,transverseCoefficient_v_succ]
        simp [transverseCoefficient,MvPolynomial.coeff_one,eq_comm]]
    rw [mul_zero,zero_add]
  have hPitch : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map 0 (circularTargets x y (RingHom.id K)).pitch
  have hPitch₀ : (B P.pitch).coeff 0=w := by rw [show B = diskFrequencyBase from rfl,coeff_diskFrequencyBase,frequencyPitch_coeff,frequencyBase_ofScalar]
  have hProd (f : DiskPolynomial K) (hf : f.IsHomogeneous 2) :
      homogeneousComponent 2 (B P.pitch*frequencyDiskRotation f) = C w*frequencyDiskRotation f := by
    have ho : (frequencyDiskRotation f).IsHomogeneous 2 := by
      unfold frequencyDiskRotation
      apply IsHomogeneous.sub
      · simpa only [Nat.reduceAdd] using (isHomogeneous_X (R:=K) (0:Fin 2)).mul (hf.pderiv (i:=1))
      · simpa only [Nat.reduceAdd] using (isHomogeneous_X (R:=K) (1:Fin 2)).mul (hf.pderiv (i:=0))
    rw [homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous ho),hPitch₀,homogeneousComponent_eq_self ho]
  have hQuad (A B H : K) : (quadraticDiskForm A B H).IsHomogeneous 2 := by
    let hu := isHomogeneous_X (R:=K) (0:Fin 2)
    let hv := isHomogeneous_X (R:=K) (1:Fin 2)
    exact (((hu.pow 2).C_mul A).add ((hu.C_mul B).mul hv)).add ((hv.pow 2).C_mul H)
  have hU₂h : U₂.IsHomogeneous 2 := hQuad _ _ _
  have hV₂h : V₂.IsHomogeneous 2 := hQuad _ _ _
  have hD₂ (i : Fin 3) : homogeneousComponent 1 (E (D i)) = homogeneousComponent 1 (E (D₁ i)) := by
    change homogeneousComponent 1 (E (q.fieldLine 1 κ τ P.pitch i)) = _
    rw [hq,DiskJetData.fieldLine_add,Pi.add_apply,E.map_add,map_add,
      (diskFrequencyLinear_order (hOrd.fieldLineChange 1 κ τ P.pitch i) 0).homogeneousComponent_eq_zero (by decide),add_zero]
  have hDB₂ (i : Fin 3) : homogeneousComponent 1 (B (D i)) = homogeneousComponent 1 (B (D₁ i)) := by
    change homogeneousComponent 1 (B (q.fieldLine 1 κ τ P.pitch i)) = _
    rw [hq,DiskJetData.fieldLine_add,Pi.add_apply,B.map_add,map_add,
      (diskFrequencyBase_order (hOrd.fieldLineChange 1 κ τ P.pitch i)).homogeneousComponent_eq_zero (by decide),add_zero]
  have hVel : D₁ 2 = C 1-C (κ*α)*uPoly := by
    change C 1+(0-C (1*κ)*(C α*uPoly)+P.pitch*(uPoly*pderiv 1 0-vPoly*pderiv 0 0)) = _
    simp only [one_mul,map_zero,mul_zero,sub_zero,zero_sub,add_zero,sub_eq_add_neg,map_mul]
    ring
  have hVelB : homogeneousComponent 1 (B (D 2)) = C (-a)*uPoly := by
    rw [hDB₂ 2,hVel,B.map_sub,B.map_mul,show B (C 1) = 1 from by rw [map_one,B.map_one],
      show B (C (κ*α)) = C a from by rw [show B = diskFrequencyBase from rfl,diskFrequencyBase_C,hMul,hκb,ha₀,one_mul],
      diskFrequencyBase_X,map_sub,homogeneousComponent_eq_zero 1 1 (by rw [totalDegree_one]; decide),
      homogeneousComponent_eq_self ((isHomogeneous_X (R:=K) (0:Fin 2)).C_mul a),zero_sub,map_neg,neg_mul]
  have hVelZ : homogeneousComponent 1 (E (D 2))=0 := by
    rw [hD₂ 2,hVel,E.map_sub,show E (C 1) = 0 from diskFrequencyLinear_const 0 1]
    change homogeneousComponent 1 (0-diskFrequencyLinear 0 (C (κ*α)*uPoly)) = _
    simp only [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyLinear_X,diskFrequencyBase_X,
      frequencyLinear_mul,hκe,ha₁,mul_zero,zero_mul,add_zero,map_zero,sub_zero,uPoly]
  have hDB0 : homogeneousComponent 1 (B (D 0))=C (-w*a)*vPoly := (hDB₂ 0).trans (principalEllipse_base_velocity x y s 0 t).1
  have hDB1 : homogeneousComponent 1 (B (D 1))=C (w*b)*uPoly := (hDB₂ 1).trans (principalEllipse_base_velocity x y s 0 t).2
  have hDL0 : homogeneousComponent 1 (E (D 0))=C (-t*b)*vPoly := by
    rw [hD₂ 0,show E= diskFrequencyLinear (K:=K) 0 from rfl,← diskFrequencyLinear_component]
    simpa only [D₁,a,b,w,mul_zero,add_zero] using (principalEllipse_velocity_trace_zero x y s 0 t hs).1
  have hDL1 : homogeneousComponent 1 (E (D 1))=C (-t*a)*uPoly := by
    rw [hD₂ 1,show E= diskFrequencyLinear (K:=K) 0 from rfl,← diskFrequencyLinear_component]
    have hv := (principalEllipse_velocity_trace_zero x y s 0 t hs).2
    change _ = C (-t*a)*uPoly
    change diskFrequencyLinear 0 (homogeneousComponent 1 (D₁ 1)) = C (-(2*w*(1-a^4)*0+2*a^2*t)*b+t*a+w*b*0)*uPoly at hv
    rw [hv]
    congr 2
    dsimp only [b]
    field_simp [ha']
    ring
  obtain ⟨hU,hV,hL⟩ := disksFieldLine_torsion_trace q κ τ P.pitch t hκe hκb hτe hτb hPitch
  change E (D 0) = _ at hU
  change E (D 1) = _ at hV
  have hrX : transverseCoefficient (R X) 0 2 = 0 := by
    rw [show R X=C (w^2*b^2*σ)*uPoly*vPoly from circularFrequencyQuadraticNormal_residue x y s 0 t,
      mul_comm (C _),mul_assoc,transverseCoefficient_u_zero]
  have hrY : transverseCoefficient (R Y) 1 1 = σ*b^2*BXuv :=
    circularFrequencyQuadraticBinormal_residue_uv x y s 0 t
  have hθ (p : DiskPolynomial (constantBaseFrequencies K)) : E (θ p) = C s*R p := diskFrequencyLinear_angle p 0 s
  have hT₀ : transverseCoefficient (E (q₁.toroidal 0)) 0 2 = 0 := by
    change transverseCoefficient (diskFrequencyLinear 0 (C (constantBaseFrequencyAngle s α)*uPoly)) 0 2 = _
    have hA : frequencyLinear 0 (constantBaseFrequencyAngle s α)=0 := by
      rw [frequencyLinear_angle_trace]
      simp [α,κInv,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input]
    simp only [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyLinear_X,uPoly,hA,map_zero,mul_zero,zero_mul,zero_add]
    simp [transverseCoefficient]
  have hT₁ : transverseCoefficient (E (q₁.toroidal 1)) 1 1 = 0 := by
    change transverseCoefficient (diskFrequencyLinear 0 (C (constantBaseFrequencyAngle s β)*uPoly+C (constantBaseFrequencyAngle s γ)*vPoly)) 1 1 = _
    rw [map_add,diskFrequencyLinear_mul,diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyLinear_scalar,
      show diskFrequencyLinear 0 uPoly=0 from diskFrequencyLinear_X 0 0,show diskFrequencyLinear 0 vPoly=0 from diskFrequencyLinear_X 0 1,
      mul_zero,mul_zero,zero_add,zero_add,show diskFrequencyBase uPoly=uPoly from diskFrequencyBase_X 0,
      show diskFrequencyBase vPoly=vPoly from diskFrequencyBase_X 1,transverseCoefficient_add,transverseCoefficient_scalar,
      transverseCoefficient_scalar]
    have hu : transverseCoefficient (uPoly : DiskPolynomial K) 1 1=0 := by
      rw [show (uPoly : DiskPolynomial K)=uPoly*1 from (mul_one _).symm,transverseCoefficient_u_succ]
      simp [transverseCoefficient,MvPolynomial.coeff_one,eq_comm]
    have hv : transverseCoefficient (vPoly : DiskPolynomial K) 1 1=0 := by
      rw [show (vPoly : DiskPolynomial K)=vPoly*1 from (mul_one _).symm,transverseCoefficient_v_succ]
      simp [transverseCoefficient,MvPolynomial.coeff_one,eq_comm]
    rw [hu,hv,mul_zero,mul_zero,add_zero]
  have hProdU : transverseCoefficient (diskFrequencyBase P.pitch*frequencyDiskRotation U₂) 0 2 = 0 := by
    have hh : transverseCoefficient (B P.pitch*frequencyDiskRotation U₂) 0 2 = 0 := by
      rw [← transverseCoefficient_component _ 0 2,show 0+2=2 by decide,hProd U₂ hU₂h,
        transverseCoefficient_scalar,transverseCoefficient_rotation_02,(quadraticDiskForm_transverseCoefficients _ _ _).2.1]
      ring
    exact hh
  have hDv02 : transverseCoefficient (E (D 0)) 0 2 = -t*BYvv := by
    rw [hU,hTs.1,E.map_add,hθ,hS₂,hS₀,transverseCoefficient_add,transverseCoefficient_add,transverseCoefficient_sub,
      transverseCoefficient_add,transverseCoefficient_scalar,transverseCoefficient_scalar,hT₀,hrX,hBY,hProdU,
      (quadraticDiskForm_transverseCoefficients _ _ _).2.2]
    ring
  have hDv11 : transverseCoefficient (E (D 1)) 1 1 = -t*BXuv := by
    rw [hV,hTs.2.1,E.map_add,hθ,hS₁,transverseCoefficient_add,transverseCoefficient_add,transverseCoefficient_add,
      transverseCoefficient_scalar,transverseCoefficient_scalar,hT₁,hrY,hBX,
      ← transverseCoefficient_component _ 1 1,hProd V₂ hV₂h,transverseCoefficient_scalar,transverseCoefficient_rotation_11]
    rw [(quadraticDiskForm_transverseCoefficients _ _ _).2.2,(quadraticDiskForm_transverseCoefficients _ _ _).1]
    dsimp only [σ,b]
    field_simp [hs,ha']
    ring
  have hOrd₂ (p : DiskPolynomial K) (hp : p.IsHomogeneous 2) : homogeneousComponent 1 p=0 :=
    (vanishesBelow_of_homogeneous hp).homogeneousComponent_eq_zero (by decide)
  have hBS0 : homogeneousComponent 1 (B (q.shape 0)) = C a*uPoly := by
    rw [hShapes.1,B.map_add,hBshape₀,map_add,
      homogeneousComponent_eq_self ((isHomogeneous_X (R:=K) (0:Fin 2)).C_mul a),
      show homogeneousComponent 1 (B X)=0 from hOrd₂ _ (hx.map (frequencyBaseHom (K:=K))),add_zero]
  have hBS1 : homogeneousComponent 1 (B (q.shape 1)) = C b*vPoly := by
    rw [hShapes.2.1,B.map_add,hBshape₁,map_add,
      homogeneousComponent_eq_self ((isHomogeneous_X (R:=K) (1:Fin 2)).C_mul b),
      show homogeneousComponent 1 (B Y)=0 from hOrd₂ _ (hy.map (frequencyBaseHom (K:=K))),add_zero]
  have hBS2 : homogeneousComponent 1 (B (q.shape 2)) = 0 := by
    rw [hShapes.2.2,show homogeneousComponent 1 (B Z)=0 from hOrd₂ _ (hz.map (frequencyBaseHom (K:=K)))]
  have hES0 : homogeneousComponent 1 (E (q.shape 0)) = 0 := by rw [hS₀,hOrd₂ _ hU₂h]
  have hES1 : homogeneousComponent 1 (E (q.shape 1)) = 0 := by rw [hS₁,hOrd₂ _ hV₂h]
  have hES2 : homogeneousComponent 1 (E (q.shape 2)) = 0 := by rw [hS₂,hOrd₂ _ (hQuad _ _ _)]
  let C₁ := fun i : Fin 3 => pderiv 0 (D i)*pderiv 1 (q.shape i)-pderiv 1 (D i)*pderiv 0 (q.shape i)
  have hC0 : transverseCoefficient (E (homogeneousComponent 1 (C₁ 0))) 0 1 = t*b*BXuv+2*a*t*BYvv := by
    have h := torsion_curl_product_projection (D 0) (q.shape 0) 0 (-w*a) a 0 0 (-t*b) 0 0
      (by simpa only [map_zero,zero_mul,zero_add] using hDB0)
      (by simpa only [map_zero,zero_mul,add_zero] using hBS0)
      (by simpa only [map_zero,zero_mul,zero_add] using hDL0)
      (by simpa only [map_zero,zero_mul,zero_add] using hES0)
    change transverseCoefficient (E (homogeneousComponent 1 (C₁ 0))) 0 1 = _ at h
    rw [hS₀,hBX,hDv02,(quadraticDiskForm_transverseCoefficients _ _ _).2.1] at h
    rw [h]
    ring
  have hC1 : transverseCoefficient (E (homogeneousComponent 1 (C₁ 1))) 0 1 = -t*b*BXuv-2*a*t*BYvv := by
    have h := torsion_curl_product_projection (D 1) (q.shape 1) (w*b) 0 0 b (-t*a) 0 0 0
      (by simpa only [map_zero,zero_mul,add_zero] using hDB1)
      (by simpa only [map_zero,zero_mul,zero_add] using hBS1)
      (by simpa only [map_zero,zero_mul,add_zero] using hDL1)
      (by simpa only [map_zero,zero_mul,zero_add] using hES1)
    change transverseCoefficient (E (homogeneousComponent 1 (C₁ 1))) 0 1 = _ at h
    rw [hS₁,hBY,hDv11,(quadraticDiskForm_transverseCoefficients _ _ _).2.2] at h
    rw [h]
    ring
  have hC2 : transverseCoefficient (E (homogeneousComponent 1 (C₁ 2))) 0 1 = 0 := by
    have h := torsion_curl_product_projection (D 2) (q.shape 2) (-a) 0 0 0 0 0 0 0
      (by simpa only [map_zero,zero_mul,add_zero] using hVelB)
      (by simpa only [map_zero,zero_mul,zero_add] using hBS2)
      (by simpa only [map_zero,zero_mul,zero_add] using hVelZ)
      (by simpa only [map_zero,zero_mul,zero_add] using hES2)
    change transverseCoefficient (E (homogeneousComponent 1 (C₁ 2))) 0 1 = _ at h
    have hz02 : transverseCoefficient Z₂ 0 2=0 := (quadraticDiskForm_transverseCoefficients _ _ _).2.2
    simpa only [show diskFrequencyLinear 0 (q.shape 2)=Z₂ from hS₂,hz02,
      zero_mul,mul_zero,zero_add,add_zero,sub_zero] using h
  have hUP : E P.covariantU=0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantU] using
      diskScalar_zero_of_map 0 (circularTargets x y (RingHom.id K)).covariantU
  have hVP : E P.covariantV=0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantV] using
      diskScalar_zero_of_map 0 (circularTargets x y (RingHom.id K)).covariantV
  have hCurl : circularFrequencyQuadraticCurl x y s 0 t =
      homogeneousComponent 1 ((∑ i,C₁ i)-transverseCurl P.covariantU P.covariantV) :=
    diskCurl_homogeneous_velocityPairing q 1 1 κ τ P.pitch P.covariantU P.covariantV
  have hRhs : E (homogeneousComponent 1 (transverseCurl P.covariantU P.covariantV)) = 0 := by
    change diskFrequencyLinear 0 (homogeneousComponent 1 (transverseCurl P.covariantU P.covariantV)) = 0
    rw [diskFrequencyLinear_component,transverseCurl,map_sub,diskFrequencyLinear_pderiv,diskFrequencyLinear_pderiv,
      show diskFrequencyLinear 0 P.covariantU = 0 from hUP,show diskFrequencyLinear 0 P.covariantV = 0 from hVP]
    simp
  have hCurlE : E (circularFrequencyQuadraticCurl x y s 0 t) =
      E (homogeneousComponent 1 (C₁ 0))+E (homogeneousComponent 1 (C₁ 1))+E (homogeneousComponent 1 (C₁ 2)) := by
    rw [hCurl,map_sub,E.map_sub,hRhs,sub_zero]
    simp only [Fin.sum_univ_three,map_add]
  rw [show frequencyLinear 0 (transverseCoefficient (circularFrequencyQuadraticCurl x y s 0 t) 0 1) =
    transverseCoefficient (E (circularFrequencyQuadraticCurl x y s 0 t)) 0 1 from by
      rw [show E = diskFrequencyLinear (K:=K) 0 from rfl,transverseCoefficient,transverseCoefficient,coeff_diskFrequencyLinear],
    hCurlE,transverseCoefficient_add,transverseCoefficient_add,hC0,hC1,hC2]
  ring

theorem circularQuadraticFreeWeightedTraceZero_torsion (x : CircularParameters K) (y : CircularCompletion K)
    (s t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) : circularQuadraticFreeWeightedTraceZero x y s 0 t = 0 := by
  unfold circularQuadraticFreeWeightedTraceZero circularFrequencyQuadraticFree
  simp only [zero_mul,sub_zero,neg_zero,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input,
    ite_true,mul_zero,zero_mul,zero_add,add_zero,circularFrequencyQuadraticCurl_torsion_trace_zero x y s t hs ha]

theorem circularSignedLinearMinor_algebraic_next_top_exact (x : CircularParameters K) (y : CircularCompletion K)
    (s : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    (circularSignedLinearMinor x y s 2).coeff 5 = 0 := by
  rw [circularSignedLinearMinor_algebraic_next_top_factor x y s hs ha hw,
    circularQuadraticFreeWeightedTraceZero_torsion x y s 1 hs ha,mul_zero]

end

end GarrenBoozer.Generic
