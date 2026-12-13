import GarrenBoozer.Generic.LinearCubicJacobianLow

/-! The degree-three frequency trace of the raw cubic curl. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 900000 in
theorem circularFrequencyCubicCurl_trace_three_of_shape
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    let z := circularFrequencyCubicTangent x y s k t
    let X := circularFrequencyCubicNormal x y s k t
    let Y := circularFrequencyCubicBinormal x y s k t
    let Z₃ := diskFrequencyLinear 3 z
    let X₃ := diskFrequencyLinear 3 X
    let Y₃ := diskFrequencyLinear 3 Y
    let D₀ := C s*diskFrequencyLinear 2 X+Z₃+C w*frequencyDiskRotation X₃
    let D₁ := C s*diskFrequencyLinear 2 Y+C w*frequencyDiskRotation Y₃
    let U₂ := C s*(C (s^2*k*a^2/2)*uPoly^2-C (s^2*k*b^2/2)*vPoly^2)
    let V₂ := C s*(C (-s^2*k)*uPoly*vPoly)
    let q := circularFrequencyQuadraticCompleted x y s k t
    let BX := homogeneousComponent 2 (diskFrequencyBase (q.shape 0))
    let BY := homogeneousComponent 2 (diskFrequencyBase (q.shape 1))
    diskFrequencyLinear 3 (circularFrequencyCubicCurl x y s k t) =
      C (w*a)*pderiv 0 X₃+C (w*b)*pderiv 1 Y₃-C a*pderiv 1 Z₃-C a*pderiv 1 D₀+C b*pderiv 0 D₁+
      (pderiv 0 U₂*pderiv 1 BX-pderiv 1 U₂*pderiv 0 BX)+
      (pderiv 0 V₂*pderiv 1 BY-pderiv 1 V₂*pderiv 0 BY) := by
  intro a b w z X Y Z₃ X₃ Y₃ D₀ D₁ U₂ V₂ q₂ BX BY
  let E := diskFrequencyLinear (K:=K) 3
  let L := diskFrequencyBase (K:=K)
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let θ := AddMonoidAlgebra.map (constantBaseFrequencyAngle s) (M := Fin 2 →₀ ℕ)
  let rz := singleShapeTerm θ 2 z
  let rx := singleShapeTerm θ 0 X
  let ry := singleShapeTerm θ 1 Y
  let q := circularFrequencyCubicParticular x y s k t
  let D := q.fieldLine 1 κ τ P.pitch
  have h2 : (2:K) ≠ 0 := by norm_num
  have haZ := circularFrequencyCubicTangent_degree x y s k t
  have haX := circularFrequencyCubicNormal_degree x y s k t
  have haY := circularFrequencyCubicBinormal_degree x y s k t
  have hrz := circularFrequency_singleShape_order s 2 z haZ
  have hrx := circularFrequency_singleShape_order s 0 X haX
  have hry := circularFrequency_singleShape_order s 1 Y haY
  have hQ : q = q₂+((rz+rx)+ry) := by
    change ((q₂+rz)+rx)+ry = _
    simp only [DiskJetData.add_assoc]
  have hTail := (hrz.add hrx).add hry
  obtain ⟨hS,hTU,hTV,hTZ⟩ := circularFrequencyQuadraticCompleted_trace_high x y s k t 3 (by decide) hs ha h2
  have hFirst (i : Fin 3) : E (q.shape i) = ![X₃,Y₃,Z₃] i := by
    change E (q₂.shape i+rz.shape i+rx.shape i+ry.shape i) = _
    rw [E.map_add,E.map_add,E.map_add,show E (q₂.shape i) = 0 from hS i,zero_add]
    fin_cases i
    · change E 0+X₃+E 0 = X₃
      rw [E.map_zero,zero_add,add_zero]
    · change E 0+E 0+Y₃ = Y₃
      rw [E.map_zero,zero_add,zero_add]
    · change Z₃+E 0+E 0 = Z₃
      rw [E.map_zero,add_zero,add_zero]
  have hShape (i : Fin 3) : (E (q.shape i)).IsHomogeneous 3 := by
    rw [hFirst]
    fin_cases i
    · exact diskFrequencyLinear_homogeneous haX 3
    · exact diskFrequencyLinear_homogeneous haY 3
    · exact diskFrequencyLinear_homogeneous haZ 3
  have hT (i : Fin 3) : E (q.toroidal i) =
      ![U₂+C s*diskFrequencyLinear 2 X,V₂+C s*diskFrequencyLinear 2 Y,C s*diskFrequencyLinear 2 z] i := by
    change E (q₂.toroidal i+rz.toroidal i+rx.toroidal i+ry.toroidal i) = _
    rw [E.map_add,E.map_add,E.map_add]
    fin_cases i
    · change E (q₂.toroidal 0)+E 0+diskFrequencyLinear 3 (θ X)+E 0 = _
      rw [E.map_zero,add_zero,add_zero,show E (q₂.toroidal 0) = U₂ from by
        simpa only [U₂,a,b,show (3:ℤ)-1=2 by decide,ite_true] using hTU,
        diskFrequencyLinear_angle]
      rfl
    · change E (q₂.toroidal 1)+E 0+E 0+diskFrequencyLinear 3 (θ Y) = _
      rw [E.map_zero,add_zero,add_zero,show E (q₂.toroidal 1) = V₂ from by
        simpa only [V₂,show (3:ℤ)-1=2 by decide,ite_true] using hTV,
        diskFrequencyLinear_angle]
      rfl
    · change E (q₂.toroidal 2)+diskFrequencyLinear 3 (θ z)+E 0+E 0 = _
      rw [E.map_zero,add_zero,add_zero,show E (q₂.toroidal 2) = 0 from hTZ,zero_add,diskFrequencyLinear_angle]
      rfl
  have hκ : frequencyLinear 3 κ = 0 := (baseFrequencyInput_degree 1 k 0 (by decide)) 3 (by decide)
  have hτ : frequencyLinear 3 τ = 0 := (baseFrequencyInput_degree 0 t 0 (by decide)) 3 (by decide)
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input _ _ _ _
  have hτ₀ : frequencyBase τ = 0 := frequencyBase_input _ _ _ _
  have hP : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map 3 (circularTargets x y (RingHom.id K)).pitch
  have hP₀ : (L P.pitch).coeff 0 = w := by
    rw [coeff_diskFrequencyBase]
    let c₀ : DiskPolynomial (constantBaseFrequencies K) →+* constantBaseFrequencies K := constantCoeff
    change frequencyBase (c₀ (C (constantBaseFrequencyOfScalar w)+
      C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2))) = _
    rw [c₀.map_add,c₀.map_mul,c₀.map_add,map_pow c₀,map_pow c₀,show c₀ uPoly = 0 from constantCoeff_X _ 0,
      show c₀ vPoly = 0 from constantCoeff_X _ 1,zero_pow (by decide),zero_add,mul_zero,add_zero,
      constantCoeff_C,frequencyBase_ofScalar]
  obtain ⟨hDU,hDV,hDZ⟩ := diskFrequencyLinear_fieldLine_components 3 q κ τ P.pitch hκ hτ hP
  change E (D 0) = _ at hDU
  change E (D 1) = _ at hDV
  change E (D 2) = _ at hDZ
  simp only [hκ₀,hτ₀,map_one,map_zero,one_mul,zero_mul,sub_zero,add_zero] at hDU hDV hDZ
  change E (D 0) = E (q.toroidal 0)+E (q.shape 2)+L P.pitch*frequencyDiskRotation (E (q.shape 0)) at hDU
  change E (D 1) = E (q.toroidal 1)+L P.pitch*frequencyDiskRotation (E (q.shape 1)) at hDV
  change E (D 2) = E (q.toroidal 2)-E (q.shape 0)+L P.pitch*frequencyDiskRotation (E (q.shape 2)) at hDZ
  rw [hT 0,hFirst 2,hFirst 0] at hDU
  rw [hT 1,hFirst 1] at hDV
  rw [hT 2,hFirst 0,hFirst 2] at hDZ
  change E (D 0) = (U₂+C s*diskFrequencyLinear 2 X)+Z₃+L P.pitch*frequencyDiskRotation X₃ at hDU
  change E (D 1) = V₂+C s*diskFrequencyLinear 2 Y+L P.pitch*frequencyDiskRotation Y₃ at hDV
  change E (D 2) = C s*diskFrequencyLinear 2 z-X₃+L P.pitch*frequencyDiskRotation Z₃ at hDZ
  have hu := isHomogeneous_X (R:=K) (0 : Fin 2)
  have hv := isHomogeneous_X (R:=K) (1 : Fin 2)
  have hU₂ : U₂.IsHomogeneous 2 := (((hu.pow 2).C_mul _).sub ((hv.pow 2).C_mul _)).C_mul s
  have hV₂ : V₂.IsHomogeneous 2 := ((hu.C_mul _).mul hv).C_mul s
  have hRot {f : DiskPolynomial K} (hf : f.IsHomogeneous 3) : (frequencyDiskRotation f).IsHomogeneous 3 := by
    have hp (i : Fin 2) : (pderiv i f).IsHomogeneous 2 := by
      have hh : homogeneousComponent 2 (pderiv i f) = pderiv i f := by
        rw [homogeneousComponent_pderiv,homogeneousComponent_eq_self hf]
      rw [← hh]
      exact homogeneousComponent_isHomogeneous _ _
    exact (hu.mul (hp 1)).sub (hv.mul (hp 0))
  have hDR {f : DiskPolynomial K} (hf : f.IsHomogeneous 3) :
      VanishesBelow 3 (L P.pitch*frequencyDiskRotation f) ∧
        homogeneousComponent 3 (L P.pitch*frequencyDiskRotation f) = C w*frequencyDiskRotation f := by
    have ho := vanishesBelow_of_homogeneous (hRot hf)
    refine ⟨ho.mul_left _,?_⟩
    rw [homogeneousComponent_mul_of_order ho,hP₀,homogeneousComponent_eq_self (hRot hf)]
  have hx₂ : (diskFrequencyLinear 2 X).IsHomogeneous 3 := diskFrequencyLinear_homogeneous haX 2
  have hy₂ : (diskFrequencyLinear 2 Y).IsHomogeneous 3 := diskFrequencyLinear_homogeneous haY 2
  have hz₂ : (diskFrequencyLinear 2 z).IsHomogeneous 3 := diskFrequencyLinear_homogeneous haZ 2
  have hx₃ : X₃.IsHomogeneous 3 := diskFrequencyLinear_homogeneous haX 3
  have hy₃ : Y₃.IsHomogeneous 3 := diskFrequencyLinear_homogeneous haY 3
  have hz₃ : Z₃.IsHomogeneous 3 := diskFrequencyLinear_homogeneous haZ 3
  have hEÛ (i : Fin 3) : VanishesBelow 2 (E (D i)) := by
    fin_cases i
    · change VanishesBelow 2 (E (D 0))
      rw [hDU]
      exact (((vanishesBelow_of_homogeneous hU₂).add ((vanishesBelow_of_homogeneous (hx₂.C_mul s)).mono (by decide))).add
        ((vanishesBelow_of_homogeneous hz₃).mono (by decide))).add ((hDR hx₃).1.mono (by decide))
    · change VanishesBelow 2 (E (D 1))
      rw [hDV]
      exact ((vanishesBelow_of_homogeneous hV₂).add ((vanishesBelow_of_homogeneous (hy₂.C_mul s)).mono (by decide))).add
        ((hDR hy₃).1.mono (by decide))
    · change VanishesBelow 2 (E (D 2))
      rw [hDZ]
      exact (((vanishesBelow_of_homogeneous (hz₂.C_mul s)).sub (vanishesBelow_of_homogeneous hx₃)).add (hDR hz₃).1).mono (by decide)
  have hDV2 (i : Fin 3) : homogeneousComponent 2 (E (D i)) = ![U₂,V₂,0] i := by
    have hDrop (p : DiskPolynomial K) (hp : p.IsHomogeneous 3) : homogeneousComponent 2 p = 0 :=
      (vanishesBelow_of_homogeneous hp).homogeneousComponent_eq_zero (by decide)
    fin_cases i
    · change homogeneousComponent 2 (E (D 0)) = U₂
      rw [hDU,map_add,map_add,map_add,homogeneousComponent_eq_self hU₂,hDrop _ (hx₂.C_mul s),hDrop _ hz₃,
        (hDR hx₃).1.homogeneousComponent_eq_zero (by decide),add_zero,add_zero,add_zero]
    · change homogeneousComponent 2 (E (D 1)) = V₂
      rw [hDV,map_add,map_add,homogeneousComponent_eq_self hV₂,hDrop _ (hy₂.C_mul s),
        (hDR hy₃).1.homogeneousComponent_eq_zero (by decide),add_zero,add_zero]
    · change homogeneousComponent 2 (E (D 2)) = 0
      rw [hDZ,map_add,map_sub,hDrop _ (hz₂.C_mul s),hDrop _ hx₃,
        (hDR hz₃).1.homogeneousComponent_eq_zero (by decide),sub_zero,add_zero]
  have hD03 : homogeneousComponent 3 (E (D 0)) = D₀ := by
    rw [hDU,map_add,map_add,map_add,homogeneousComponent_eq_zero 3 _ (hU₂.totalDegree_le.trans_lt (by decide)),
      homogeneousComponent_eq_self (hx₂.C_mul s),homogeneousComponent_eq_self hz₃,(hDR hx₃).2,zero_add]
  have hD13 : homogeneousComponent 3 (E (D 1)) = D₁ := by
    rw [hDV,map_add,map_add,homogeneousComponent_eq_zero 3 _ (hV₂.totalDegree_le.trans_lt (by decide)),
      homogeneousComponent_eq_self (hy₂.C_mul s),(hDR hy₃).2,zero_add]
  let q₁ := principalEllipse x s k t
  let r1 := singleShapeTerm θ 2 (circularFrequencyQuadraticTangent x y s k t)
  let r2 := singleShapeTerm θ 0 (circularFrequencyQuadraticNormal x y s k t)
  let r3 := singleShapeTerm θ 1 (circularFrequencyQuadraticBinormal x y s k t)
  let rf := freeBinormalData 0 (circularFrequencyQuadraticFree x y s k t)
    (constantBaseFrequencyAngle s (circularFrequencyQuadraticFree x y s k t))
  let tail := (r1+r2+r3+rf)+((rz+rx)+ry)
  have hQ₁ : q = q₁+tail := by
    rw [hQ,show q₂ = (((q₁+r1)+r2)+r3)+rf from rfl]
    simp only [tail,DiskJetData.add_assoc]
  have ht : tail.VanishesBelow 2 :=
    ((((circularFrequency_single_order s 2 _ (circularFrequencyQuadraticTangent_degree x y s k t)).add
      (circularFrequency_single_order s 0 _ (circularFrequencyQuadraticNormal_degree x y s k t))).add
      (circularFrequency_single_order s 1 _ (circularFrequencyQuadraticBinormal_degree x y s k t))).add
      (freeBinormalData_order 0 _ _)).add (hTail.mono (by decide))
  have hVel (i : Fin 3) : homogeneousComponent 1 (L (D i)) =
      homogeneousComponent 1 (L (q₁.fieldLine 1 κ τ P.pitch i)) := by
    change homogeneousComponent 1 (L (q.fieldLine 1 κ τ P.pitch i)) = _
    rw [hQ₁,DiskJetData.fieldLine_add,Pi.add_apply,L.map_add,map_add,
      (diskFrequencyBase_order (ht.fieldLineChange 1 κ τ P.pitch i)).homogeneousComponent_eq_zero (by decide),add_zero]
  obtain ⟨hVU,hVV⟩ := principalEllipse_base_velocity x y s k t
  have hVZ : homogeneousComponent 1 (L (q₁.fieldLine 1 κ τ P.pitch 2)) = C (-a)*uPoly := by
    let κa := κ*(constantBaseFrequencyOfScalar a*κInv)
    have he : q₁.fieldLine 1 κ τ P.pitch 2 = C 1-C κa*uPoly := by
      change C 1+(0-C (1*κ)*(C (constantBaseFrequencyOfScalar a*κInv)*uPoly)+
        P.pitch*(uPoly*pderiv 1 0-vPoly*pderiv 0 0)) = _
      simp only [one_mul,map_zero,mul_zero,sub_zero,zero_sub,add_zero,sub_eq_add_neg,κa,map_mul]
      ring
    have hK : frequencyBase κa = a := by
      change frequencyBaseHom κa = _
      rw [show κa = κ*(constantBaseFrequencyOfScalar a*κInv) from rfl,
        (frequencyBaseHom (K:=K)).map_mul,(frequencyBaseHom (K:=K)).map_mul]
      change frequencyBase κ*(frequencyBase (constantBaseFrequencyOfScalar a)*frequencyBase κInv) = _
      rw [hκ₀,frequencyBase_ofScalar,show frequencyBase κInv = 1 from frequencyBase_input _ _ _ _,mul_one,one_mul]
    rw [he,L.map_sub,L.map_mul,show L (C 1) = 1 from by rw [map_one,L.map_one],
      show L (C κa) = C a from by rw [show L = diskFrequencyBase from rfl,diskFrequencyBase_C,hK],diskFrequencyBase_X,map_sub,
      homogeneousComponent_eq_zero 1 1 (by rw [totalDegree_one]; decide),homogeneousComponent_eq_self (hu.C_mul a),zero_sub,map_neg,neg_mul]
  have hDOne (i : Fin 3) : homogeneousComponent 1 (L (D i)) = ![C (-w*a)*vPoly,C (w*b)*uPoly,C (-a)*uPoly] i := by
    rw [hVel]
    fin_cases i
    · exact hVU
    · exact hVV
    · exact hVZ
  have hSOne (i : Fin 3) : homogeneousComponent 1 (L (q.shape i)) = ![C a*uPoly,C b*vPoly,0] i := by
    rw [hQ₁,show (q₁+tail).shape i = q₁.shape i+tail.shape i from rfl,L.map_add,map_add,
      (diskFrequencyBase_order (ht i).1).homogeneousComponent_eq_zero (by decide),add_zero]
    obtain ⟨hU,hV,hZ⟩ := principalEllipse_base x s k t
    fin_cases i
    · change homogeneousComponent 1 (L (q₁.shape 0)) = C a*uPoly
      rw [show L (q₁.shape 0) = C a*uPoly from hU,homogeneousComponent_eq_self (hu.C_mul a)]
    · change homogeneousComponent 1 (L (q₁.shape 1)) = C b*vPoly
      rw [show L (q₁.shape 1) = C b*vPoly from hV,homogeneousComponent_eq_self (hv.C_mul b)]
    · change homogeneousComponent 1 (L (q₁.shape 2)) = 0
      rw [show L (q₁.shape 2) = 0 from hZ,map_zero]
  let BZ := homogeneousComponent 2 (L (q₂.shape 2))
  have hSTwo (i : Fin 3) : homogeneousComponent 2 (L (q.shape i)) = ![BX,BY,BZ] i := by
    rw [hQ,show (q₂+((rz+rx)+ry)).shape i = q₂.shape i+((rz+rx)+ry).shape i from rfl,L.map_add,map_add,
      (diskFrequencyBase_order (hTail i).1).homogeneousComponent_eq_zero (by decide),add_zero]
    fin_cases i <;> rfl
  have hProd (i j : Fin 2) (l : Fin 3) :
      E (homogeneousComponent 2 (pderiv i (D l)*pderiv j (q.shape l))) =
      C ((pderiv i (![C (-w*a)*vPoly,C (w*b)*uPoly,C (-a)*uPoly] l)).coeff 0)*pderiv j (![X₃,Y₃,Z₃] l)+
      pderiv i (![U₂,V₂,0] l)*pderiv j (![BX,BY,BZ] l)+
      C ((pderiv j (![C a*uPoly,C b*vPoly,0] l)).coeff 0)*pderiv i (homogeneousComponent 3 (E (D l))) := by
    have hh := diskFrequencyLinear_curl_product_two 3 (D l) (q.shape l) i j (hEÛ l) (hShape l)
    change E (homogeneousComponent 2 (pderiv i (D l)*pderiv j (q.shape l))) =
      C ((pderiv i (L (D l))).coeff 0)*pderiv j (E (q.shape l))+
      pderiv i (homogeneousComponent 2 (E (D l)))*pderiv j (homogeneousComponent 2 (L (q.shape l)))+
      C ((pderiv j (L (q.shape l))).coeff 0)*pderiv i (homogeneousComponent 3 (E (D l))) at hh
    rwa [pderiv_axis_homogeneous_one (L (D l)),hDOne,hFirst,hDV2,hSTwo,pderiv_axis_homogeneous_one (L (q.shape l)),hSOne] at hh
  have hU : E P.covariantU = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantU] using
      diskScalar_zero_of_map 3 (circularTargets x y (RingHom.id K)).covariantU
  have hV : E P.covariantV = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantV] using
      diskScalar_zero_of_map 3 (circularTargets x y (RingHom.id K)).covariantV
  have hTarget : E (homogeneousComponent 2 (transverseCurl P.covariantU P.covariantV)) = 0 := by
    change diskFrequencyLinear 3 (homogeneousComponent 2 (pderiv 0 P.covariantV-pderiv 1 P.covariantU)) = _
    rw [diskFrequencyLinear_component,map_sub,diskFrequencyLinear_pderiv,diskFrequencyLinear_pderiv,
      show diskFrequencyLinear 3 P.covariantV = 0 from hV,show diskFrequencyLinear 3 P.covariantU = 0 from hU,
      map_zero,map_zero,sub_zero,map_zero]
  have hU0 (c : K) : (pderiv 0 (C c*uPoly)).coeff 0 = c := by simp [uPoly,pderiv_X]
  have hU1 (c : K) : (pderiv 1 (C c*uPoly)).coeff 0 = 0 := by simp [uPoly,pderiv_X]
  have hV0 (c : K) : (pderiv 0 (C c*vPoly)).coeff 0 = 0 := by simp [vPoly,pderiv_X]
  have hV1 (c : K) : (pderiv 1 (C c*vPoly)).coeff 0 = c := by simp [vPoly,pderiv_X]
  have hZ : (0 : DiskPolynomial K).coeff 0 = 0 := by simp
  change E (q.curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV) = _
  rw [diskCurl_homogeneous_velocityPairing q 2]
  change E (homogeneousComponent 2 ((∑ l : Fin 3, (pderiv 0 (D l)*pderiv 1 (q.shape l)-
    pderiv 1 (D l)*pderiv 0 (q.shape l)))-transverseCurl P.covariantU P.covariantV)) = _
  simp only [map_sub,map_add,map_sum,hProd,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,vecHead,vecTail,Function.comp_apply,Fin.succ_zero_eq_one',hD03,hD13,hU0,hU1,hV0,hV1,hTarget,
    hZ,zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub,map_zero]
  simp only [map_neg,map_mul,neg_mul]
  ring

end

end GarrenBoozer.Generic
