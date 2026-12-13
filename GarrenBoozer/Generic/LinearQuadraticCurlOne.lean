import GarrenBoozer.Generic.LinearQuadraticBinormalLow

/-! The exponent-one quadratic raw curl. The background terms enter only
through the curvature-rescaled normal and binormal offsets. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem pitchBase_axis (x : CircularParameters K) (y : CircularCompletion K) :
    (diskFrequencyBase (circularTargets x y constantBaseFrequencyOfScalar).pitch).coeff 0 = x.w := by
  rw [coeff_diskFrequencyBase]
  let c₀ : DiskPolynomial (constantBaseFrequencies K) →+* constantBaseFrequencies K := constantCoeff
  change frequencyBase (c₀ (C (constantBaseFrequencyOfScalar x.w)+
    C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2))) = _
  have hu : c₀ uPoly = 0 := constantCoeff_X _ 0
  have hv : c₀ vPoly = 0 := constantCoeff_X _ 1
  rw [c₀.map_add,c₀.map_mul,c₀.map_add,map_pow c₀,map_pow c₀,hu,hv,zero_pow (by decide),
    zero_add,mul_zero,add_zero,constantCoeff_C,frequencyBase_ofScalar]

def circularFrequencyQuadraticCovariantTraceOne (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (j : Fin 2) : DiskPolynomial K :=
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let M := s*(t-2*a^2*w*k)
  let N := -b^2*M/2
  let Z₁ := C (s*k*a^2/2)*uPoly^2-C (s*k*b^2/2)*vPoly^2
  let X₁ := C M*uPoly*vPoly
  let Y₁ := C N*vPoly^2
  let X := circularFrequencyQuadraticNormal x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let BX := diskFrequencyBase X
  let BY := diskFrequencyBase Y
  let X₀ := diskFrequencyLinear 0 X
  let Y₀ := diskFrequencyLinear 0 Y
  C (-w*a)*vPoly*pderiv j X₁+C (-s*a*k)*uPoly*pderiv j BX+
  C (w*b)*uPoly*pderiv j Y₁+C (s*b*k)*vPoly*pderiv j BY-C a*uPoly*pderiv j Z₁+
  (if j = 0 then C a*(C s*X₀+Z₁+C w*(C M*uPoly^2-C M*vPoly^2))
   else C b*(C s*Y₀+C w*(C (2*N)*uPoly*vPoly)))

set_option maxHeartbeats 1000000 in
private theorem circularFrequencyQuadratic_trace_one_bundle
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let Q := circularFrequencyQuadraticParticular x y s k t
    (∀ j : Fin 2, diskFrequencyLinear 1
      (homogeneousComponent 2 (Q.rawCovariant 1 κ τ P.pitch (![P.covariantU,P.covariantV] j) j)) =
      circularFrequencyQuadraticCovariantTraceOne x y s k t j) ∧
    diskFrequencyLinear 1 (circularFrequencyQuadraticCurl x y s k t) =
      C (s*(-2*(5*x.eta^4*x.w^2-4*x.w^2-1)/x.eta*k+
        x.w*(5*x.eta^4-4)/x.eta^3*t))*vPoly := by
  intro P κ τ Q
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let E := diskFrequencyLinear (K:=K) 1
  let L := diskFrequencyLinear (K:=K) 0
  let B := diskFrequencyBase (K:=K)
  let M := s*(t-2*a^2*w*k)
  let N := -b^2*M/2
  let Z₁ := C (s*k*a^2/2)*uPoly^2-C (s*k*b^2/2)*vPoly^2
  let Z₀ := C (t-2*a^2*w*k)*uPoly*vPoly
  let X₁ := C M*uPoly*vPoly
  let Y₁ := C N*vPoly^2
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let q := principalEllipse x s k t
  let Z := circularFrequencyQuadraticTangent x y s k t
  let X := circularFrequencyQuadraticNormal x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let θ := AddMonoidAlgebra.map (constantBaseFrequencyAngle s) (M := Fin 2 →₀ ℕ)
  let rz := singleShapeTerm θ 2 Z
  let rx := singleShapeTerm θ 0 X
  let ry := singleShapeTerm θ 1 Y
  let D := Q.fieldLine 1 κ τ P.pitch
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hZ := circularFrequencyQuadraticTangent_degree x y s k t
  have hX := circularFrequencyQuadraticNormal_degree x y s k t
  have hY := circularFrequencyQuadraticBinormal_degree x y s k t
  have hZ₁ : E Z = Z₁ := by
    simpa only [E,Z,Z₁,a,b,ite_true] using circularFrequencyQuadraticTangent_trace x y s k t 1 (by decide)
  have hZ₀ : L Z = Z₀ := circularFrequencyQuadraticTangent_trace_zero x y s k t hs ha h2
  have hX₁ : E X = X₁ := circularFrequencyQuadraticNormal_trace_one x y s k t hs ha h2
  have hY₁ : E Y = Y₁ := circularFrequencyQuadraticBinormal_trace_one x y s k t hs ha h2
  have hQ : Q = ((q+rz)+rx)+ry := rfl
  obtain ⟨hqS,hqT₀,hqT₁,hqT₂⟩ := principalEllipse_trace x s k t 1 (by decide)
  obtain ⟨hqS₀,hqS₁,hqS₂⟩ := principalEllipse_base x s k t
  have hSh : Q.shape = q.shape+![X,Y,Z] := by
    funext i
    change (q.shape i+(Pi.single 2 Z : ShapeVector _) i)+(Pi.single 0 X : ShapeVector _) i+
      (Pi.single 1 Y : ShapeVector _) i = _
    fin_cases i <;> simp [Pi.add_apply]
  have hTor : Q.toroidal = q.toroidal+![θ X,θ Y,θ Z] := by
    funext i
    change (q.toroidal i+(Pi.single 2 (θ Z) : ShapeVector _) i)+(Pi.single 0 (θ X) : ShapeVector _) i+
      (Pi.single 1 (θ Y) : ShapeVector _) i = _
    fin_cases i <;> simp [Pi.add_apply]
  have hAngle (p : DiskPolynomial (constantBaseFrequencies K)) : E (θ p) = C s*L p :=
    diskFrequencyLinear_angle p 1 s
  have hSh₁ (i : Fin 3) : E (Q.shape i) = ![X₁,Y₁,Z₁] i := by
    rw [hSh,Pi.add_apply,E.map_add,show E (q.shape i) = 0 from hqS i,zero_add]
    fin_cases i
    · exact hX₁
    · exact hY₁
    · exact hZ₁
  have hSh₀ (i : Fin 3) : homogeneousComponent 2 (B (Q.shape i)) = ![B X,B Y,B Z] i := by
    have hPro (p : DiskPolynomial (constantBaseFrequencies K)) (hp : p.IsHomogeneous 2) :
        homogeneousComponent 2 (B p) = B p := homogeneousComponent_eq_self (hp.map (frequencyBaseHom (K:=K)))
    have hDrop (p : DiskPolynomial K) (hp : p.IsHomogeneous 1) : homogeneousComponent 2 p = 0 :=
      homogeneousComponent_eq_zero 2 _ (hp.totalDegree_le.trans_lt (by decide))
    have hu := isHomogeneous_X (R:=K) (0:Fin 2)
    have hv := isHomogeneous_X (R:=K) (1:Fin 2)
    rw [hSh,Pi.add_apply,B.map_add,map_add]
    fin_cases i
    · change homogeneousComponent 2 (B (q.shape 0))+homogeneousComponent 2 (B X) = B X
      rw [show B (q.shape 0) = C a*uPoly from hqS₀,hDrop _ (hu.C_mul a),hPro X hX,zero_add]
    · change homogeneousComponent 2 (B (q.shape 1))+homogeneousComponent 2 (B Y) = B Y
      rw [show B (q.shape 1) = C b*vPoly from hqS₁,hDrop _ (hv.C_mul b),hPro Y hY,zero_add]
    · change homogeneousComponent 2 (B (q.shape 2))+homogeneousComponent 2 (B Z) = B Z
      rw [show B (q.shape 2) = 0 from hqS₂,map_zero,hPro Z hZ,zero_add]
  have hTor₁ (i : Fin 3) : E (Q.toroidal i) =
      ![C (-s*a*k)*uPoly+C s*L X,C (s*b*k)*vPoly+C s*L Y,C s*Z₀] i := by
    rw [hTor,Pi.add_apply,E.map_add]
    fin_cases i
    · change E (q.toroidal 0)+E (θ X) = _
      rw [show E (q.toroidal 0) = C (-s*a*k)*uPoly from by simpa only [E,a,ite_true] using hqT₀,hAngle]
      rfl
    · change E (q.toroidal 1)+E (θ Y) = _
      rw [show E (q.toroidal 1) = C (s*b*k)*vPoly from by simpa only [E,b,a,ite_true] using hqT₁,hAngle]
      rfl
    · change E (q.toroidal 2)+E (θ Z) = _
      rw [show E (q.toroidal 2) = 0 from hqT₂,hAngle,hZ₀,zero_add]
      rfl
  have hκ : frequencyLinear 1 κ = 0 := by simp [κ,frequencyLinear_input]
  have hτ : frequencyLinear 1 τ = 0 := by simp [τ,frequencyLinear_input]
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input _ _ _ _
  have hτ₀ : frequencyBase τ = 0 := frequencyBase_input _ _ _ _
  have hPitch : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map 1 (circularTargets x y (RingHom.id K)).pitch
  obtain ⟨hD₀,hD₁,hD₂⟩ := diskFrequencyLinear_fieldLine_components 1 Q κ τ P.pitch hκ hτ hPitch
  change E (D 0) = _ at hD₀
  change E (D 1) = _ at hD₁
  change E (D 2) = _ at hD₂
  simp only [hκ₀,hτ₀,map_zero,map_one,zero_mul,zero_sub,sub_zero,one_mul,add_zero] at hD₀ hD₁ hD₂
  change E (D 0) = E (Q.toroidal 0)+E (Q.shape 2)+B P.pitch*frequencyDiskRotation (E (Q.shape 0)) at hD₀
  change E (D 1) = E (Q.toroidal 1)+B P.pitch*frequencyDiskRotation (E (Q.shape 1)) at hD₁
  change E (D 2) = E (Q.toroidal 2)-E (Q.shape 0)+B P.pitch*frequencyDiskRotation (E (Q.shape 2)) at hD₂
  rw [hSh₁,hSh₁,hTor₁] at hD₀
  rw [hSh₁,hTor₁] at hD₁
  rw [hSh₁,hSh₁,hTor₁] at hD₂
  change E (D 0) = (C (-s*a*k)*uPoly+C s*L X)+Z₁+B P.pitch*frequencyDiskRotation X₁ at hD₀
  change E (D 1) = (C (s*b*k)*vPoly+C s*L Y)+B P.pitch*frequencyDiskRotation Y₁ at hD₁
  change E (D 2) = C s*Z₀-X₁+B P.pitch*frequencyDiskRotation Z₁ at hD₂
  have hStop : (B P.pitch).coeff 0 = w := pitchBase_axis x y
  have hu := isHomogeneous_X (R:=K) (0:Fin 2)
  have hv := isHomogeneous_X (R:=K) (1:Fin 2)
  have hShapeSpectrum : ∀ i, (E (Q.shape i)).IsHomogeneous 2 := by
    intro i
    rw [hSh₁]
    fin_cases i
    · exact (hu.C_mul _).mul hv
    · exact (hv.pow 2).C_mul _
    · exact ((hu.pow 2).C_mul _).sub ((hv.pow 2).C_mul _)
  have hDrop2 (p : DiskPolynomial K) (hp : p.IsHomogeneous 2) : homogeneousComponent 1 p = 0 :=
    (vanishesBelow_of_homogeneous hp).homogeneousComponent_eq_zero (by decide)
  have hDrop1 (p : DiskPolynomial K) (hp : p.IsHomogeneous 1) : homogeneousComponent 2 p = 0 :=
    homogeneousComponent_eq_zero 2 _ (hp.totalDegree_le.trans_lt (by decide))
  have hSpecBase (p : DiskPolynomial (constantBaseFrequencies K)) (hp : p.IsHomogeneous 2) :
      (B p).IsHomogeneous 2 := hp.map (frequencyBaseHom (K:=K))
  have hSpecZero (p : DiskPolynomial (constantBaseFrequencies K)) (hp : p.IsHomogeneous 2) :
      (L p).IsHomogeneous 2 := diskFrequencyLinear_homogeneous hp 0
  have hSBaseOne (i : Fin 3) : homogeneousComponent 1 (B (Q.shape i)) = ![C a*uPoly,C b*vPoly,0] i := by
    rw [hSh,Pi.add_apply,B.map_add,map_add]
    fin_cases i
    · change homogeneousComponent 1 (B (q.shape 0))+homogeneousComponent 1 (B X) = C a*uPoly
      rw [show B (q.shape 0) = C a*uPoly from hqS₀,hDrop2 _ (hSpecBase X hX),add_zero,homogeneousComponent_eq_self (hu.C_mul a)]
    · change homogeneousComponent 1 (B (q.shape 1))+homogeneousComponent 1 (B Y) = C b*vPoly
      rw [show B (q.shape 1) = C b*vPoly from hqS₁,hDrop2 _ (hSpecBase Y hY),add_zero,homogeneousComponent_eq_self (hv.C_mul b)]
    · change homogeneousComponent 1 (B (q.shape 2))+homogeneousComponent 1 (B Z) = 0
      rw [show B (q.shape 2) = 0 from hqS₂,hDrop2 _ (hSpecBase Z hZ),map_zero,add_zero]
  have hDZ (i : Fin 3) : homogeneousComponent 1 (B (D i)) = homogeneousComponent 1 (B (q.fieldLine 1 κ τ P.pitch i)) := by
    change homogeneousComponent 1 (B (Q.fieldLine 1 κ τ P.pitch i)) = _
    have hr := ((circularFrequency_single_order s 2 Z hZ).add
      (circularFrequency_single_order s 0 X hX)).add (circularFrequency_single_order s 1 Y hY)
    rw [show Q = q+((rz+rx)+ry) from by simp only [hQ,DiskJetData.add_assoc],DiskJetData.fieldLine_add,Pi.add_apply,
      B.map_add,map_add,(diskFrequencyBase_order (hr.fieldLineChange 1 κ τ P.pitch i)).homogeneousComponent_eq_zero (by decide),add_zero]
  obtain ⟨hDB₀,hDB₁⟩ := principalEllipse_base_velocity x y s k t
  have hDB₂ : homogeneousComponent 1 (B (q.fieldLine 1 κ τ P.pitch 2)) = C (-a)*uPoly := by
    let κa := κ*(constantBaseFrequencyOfScalar a*κInv)
    have he : q.fieldLine 1 κ τ P.pitch 2 = C 1-C κa*uPoly := by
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
    rw [he,B.map_sub,B.map_mul,show B (C 1) = 1 from by rw [map_one,B.map_one],
      show B (C κa) = C a from by rw [show B = diskFrequencyBase from rfl,diskFrequencyBase_C,hK],diskFrequencyBase_X,map_sub,
      homogeneousComponent_eq_zero 1 1 (by rw [totalDegree_one]; decide),
      homogeneousComponent_eq_self (hu.C_mul a),zero_sub,map_neg,neg_mul]
  have hDBaseOne (i : Fin 3) : homogeneousComponent 1 (B (D i)) =
      ![C (-w*a)*vPoly,C (w*b)*uPoly,C (-a)*uPoly] i := by
    rw [hDZ]
    fin_cases i
    · exact hDB₀
    · exact hDB₁
    · exact hDB₂
  have hPH (p : DiskPolynomial K) (hp : p.IsHomogeneous 2) :
      VanishesBelow 2 (B P.pitch * p) ∧ homogeneousComponent 2 (B P.pitch * p) = C w*p := by
    have hOrd := vanishesBelow_of_homogeneous hp
    refine ⟨hOrd.mul_left _, ?_⟩
    rw [homogeneousComponent_mul_of_order hOrd,hStop,homogeneousComponent_eq_self hp]
  have hRotX : frequencyDiskRotation X₁ = C M*uPoly^2-C M*vPoly^2 := by
    simp [frequencyDiskRotation,X₁,uPoly,vPoly,pderiv_X,pow_two,mul_assoc,mul_comm,mul_left_comm]
  have hRotY : frequencyDiskRotation Y₁ = C (2*N)*uPoly*vPoly := by
    simp [frequencyDiskRotation,Y₁,uPoly,vPoly,pderiv_X,pow_two,map_mul,map_ofNat]
    ring
  have hRotZ : frequencyDiskRotation Z₁ = C (-s*k*(a^2+b^2))*uPoly*vPoly := by
    simp [frequencyDiskRotation,Z₁,uPoly,vPoly,pderiv_X,pow_two,map_mul,map_add,map_sub,map_neg,map_ofNat,div_eq_mul_inv]
    have hh : (C ((2:K)⁻¹) : DiskPolynomial K)*2 = 1 := by
      rw [← map_ofNat C 2,← map_mul,inv_mul_cancel₀ h2,map_one]
    linear_combination -C s*C k*(C a^2+C b^2)*uPoly*vPoly*hh
  have hDX := hPH _ (((hu.pow 2).C_mul M).sub ((hv.pow 2).C_mul M))
  have hDY := hPH _ ((hu.C_mul (2*N)).mul hv)
  have hDZ₁ := hPH _ ((hu.C_mul (-s*k*(a^2+b^2))).mul hv)
  rw [hRotX] at hD₀
  rw [hRotY] at hD₁
  rw [hRotZ] at hD₂
  have hZ₁h : Z₁.IsHomogeneous 2 := ((hu.pow 2).C_mul _).sub ((hv.pow 2).C_mul _)
  have hZ₀h : Z₀.IsHomogeneous 2 := (hu.C_mul _).mul hv
  have hX₁h : X₁.IsHomogeneous 2 := (hu.C_mul _).mul hv
  have hDOne (i : Fin 3) : homogeneousComponent 1 (E (D i)) = ![C (-s*a*k)*uPoly,C (s*b*k)*vPoly,0] i := by
    fin_cases i
    · change homogeneousComponent 1 (E (D 0)) = C (-s*a*k)*uPoly
      rw [hD₀]
      simp only [map_add,homogeneousComponent_eq_self (hu.C_mul (-s*a*k)),hDrop2 _ ((hSpecZero X hX).C_mul s),
        hDrop2 _ hZ₁h,
        hDX.1.homogeneousComponent_eq_zero (by decide : 1 < 2),add_zero]
    · change homogeneousComponent 1 (E (D 1)) = C (s*b*k)*vPoly
      rw [hD₁]
      simp only [map_add,homogeneousComponent_eq_self (hv.C_mul (s*b*k)),hDrop2 _ ((hSpecZero Y hY).C_mul s),
        hDY.1.homogeneousComponent_eq_zero (by decide : 1 < 2),add_zero]
    · change homogeneousComponent 1 (E (D 2)) = 0
      rw [hD₂]
      simp only [map_add,map_sub,hDrop2 _ (hZ₀h.C_mul s),hDrop2 _ hX₁h,
        hDZ₁.1.homogeneousComponent_eq_zero (by decide : 1 < 2),zero_sub,neg_zero,zero_add]
  have hDTwo₀ : homogeneousComponent 2 (E (D 0)) = C s*L X+Z₁+C w*(C M*uPoly^2-C M*vPoly^2) := by
    rw [hD₀]
    simp only [map_add,hDrop1 _ (hu.C_mul (-s*a*k)),zero_add,
      homogeneousComponent_eq_self ((hSpecZero X hX).C_mul s),
      show homogeneousComponent 2 Z₁ = Z₁ from
        homogeneousComponent_eq_self (((hu.pow 2).C_mul (s*k*a^2/2)).sub ((hv.pow 2).C_mul (s*k*b^2/2))),hDX.2]
  have hDTwo₁ : homogeneousComponent 2 (E (D 1)) = C s*L Y+C w*(C (2*N)*uPoly*vPoly) := by
    rw [hD₁]
    simp only [map_add,hDrop1 _ (hv.C_mul (s*b*k)),zero_add,homogeneousComponent_eq_self ((hSpecZero Y hY).C_mul s),hDY.2]
  have hR (p : DiskPolynomial K) : E (MvPolynomial.map constantBaseFrequencyOfScalar p) = 0 := diskScalar_zero_of_map 1 p
  have hU : E P.covariantU = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantU] using hR (circularTargets x y (RingHom.id K)).covariantU
  have hV : E P.covariantV = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantV] using hR (circularTargets x y (RingHom.id K)).covariantV
  have hCov (j : Fin 2) : E (homogeneousComponent 2
      (Q.rawCovariant 1 κ τ P.pitch (![P.covariantU,P.covariantV] j) j)) =
        circularFrequencyQuadraticCovariantTraceOne x y s k t j := by
    have hQord : Q.VanishesBelow 1 := by
      rw [hQ]
      exact (((leadingPlanarEllipse_order _ _ _ _ _ _).add
        ((circularFrequency_single_order s 2 Z hZ).mono (by decide))).add
        ((circularFrequency_single_order s 0 X hX).mono (by decide))).add
        ((circularFrequency_single_order s 1 Y hY).mono (by decide))
    have hAxis (i : Fin 3) : (E (D i)).coeff 0 = 0 := by
      change (diskFrequencyLinear 1 (Q.fieldLine 1 κ τ P.pitch i)).coeff 0 = 0
      rw [coeff_diskFrequencyLinear,Q.fieldLine_coeff_axis hQord 1 κ τ P.pitch]
      fin_cases i
      · exact LinearDegreeLE.zero 0 1 (by decide)
      · exact LinearDegreeLE.zero 0 1 (by decide)
      · change frequencyLinear 1 ((C 1 : DiskPolynomial (constantBaseFrequencies K)).coeff 0) = 0
        rw [coeff_C,ite_eq_left rfl]
        exact LinearDegreeLE.one 0 1 (by decide)
    have hCV (i : Fin 3) : E (homogeneousComponent 2 (D i*pderiv j (Q.shape i))) =
        ![C (-w*a)*vPoly,C (w*b)*uPoly,C (-a)*uPoly] i*pderiv j (![X₁,Y₁,Z₁] i)+
        ![C (-s*a*k)*uPoly,C (s*b*k)*vPoly,0] i*pderiv j (![B X,B Y,B Z] i)+
        C ((pderiv j (![C a*uPoly,C b*vPoly,0] i)).coeff 0)*homogeneousComponent 2 (E (D i)) := by
      have hh := diskFrequencyLinear_covariant_product_two 1 (D i) (Q.shape i) j (hAxis i) (hShapeSpectrum i)
      change E (homogeneousComponent 2 (D i*pderiv j (Q.shape i))) =
        homogeneousComponent 1 (B (D i))*pderiv j (E (Q.shape i))+
        homogeneousComponent 1 (E (D i))*pderiv j (homogeneousComponent 2 (B (Q.shape i)))+
        C ((pderiv j (B (Q.shape i))).coeff 0)*homogeneousComponent 2 (E (D i)) at hh
      rwa [hDBaseOne,hSh₁,hDOne,hSh₀,pderiv_axis_homogeneous_one (B (Q.shape i)),hSBaseOne] at hh
    let R := ![P.covariantU,P.covariantV] j
    have hE : E (homogeneousComponent 2 R) = 0 := by
      rw [show E = diskFrequencyLinear (K:=K) 1 from rfl,diskFrequencyLinear_component]
      fin_cases j
      · change homogeneousComponent 2 (E P.covariantU) = 0
        rw [hU,map_zero]
      · change homogeneousComponent 2 (E P.covariantV) = 0
        rw [hV,map_zero]
    have hU0 (r : K) : (pderiv 0 (C r*uPoly)).coeff 0 = r := by simp [uPoly,pderiv_X]
    have hU1 (r : K) : (pderiv 1 (C r*uPoly)).coeff 0 = 0 := by simp [uPoly,pderiv_X]
    have hV0 (r : K) : (pderiv 0 (C r*vPoly)).coeff 0 = 0 := by simp [vPoly,pderiv_X]
    have hV1 (r : K) : (pderiv 1 (C r*vPoly)).coeff 0 = r := by simp [vPoly,pderiv_X]
    have hP0 (i : Fin 2) : (pderiv i (0 : DiskPolynomial K)).coeff 0 = 0 := by simp
    have hCoeff0 : (0 : DiskPolynomial K).coeff 0 = 0 := by simp
    change E (homogeneousComponent 2 ((∑ i : Fin 3, D i*pderiv j (Q.shape i))-R)) = _
    have hh : E (homogeneousComponent 2 (∑ i : Fin 3, D i*pderiv j (Q.shape i))) =
        circularFrequencyQuadraticCovariantTraceOne x y s k t j := by
      simp only [map_sum,map_add,hCV,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,vecHead,vecTail,Function.comp_apply,Fin.succ_zero_eq_one']
      have hJ0 (h : 0 < 2) : (⟨0,h⟩ : Fin 2) = 0 := rfl
      have hJ1 (h : 1 < 2) : (⟨1,h⟩ : Fin 2) = 1 := rfl
      fin_cases j
      · change _ = C (-w*a)*vPoly*pderiv 0 X₁+C (-s*a*k)*uPoly*pderiv 0 (B X)+
          C (w*b)*uPoly*pderiv 0 Y₁+C (s*b*k)*vPoly*pderiv 0 (B Y)-C a*uPoly*pderiv 0 Z₁+
          C a*(C s*L X+Z₁+C w*(C M*uPoly^2-C M*vPoly^2))
        simp only [hJ0,hU0,hV0,hP0,hCoeff0,map_zero,zero_mul,mul_zero,zero_add,add_zero,hDTwo₀,map_neg,map_mul,neg_mul]
        ring
      · change _ = C (-w*a)*vPoly*pderiv 1 X₁+C (-s*a*k)*uPoly*pderiv 1 (B X)+
          C (w*b)*uPoly*pderiv 1 Y₁+C (s*b*k)*vPoly*pderiv 1 (B Y)-C a*uPoly*pderiv 1 Z₁+
          C b*(C s*L Y+C w*(C (2*N)*uPoly*vPoly))
        simp only [hJ1,hU1,hV1,hP0,hCoeff0,map_zero,zero_mul,mul_zero,zero_add,add_zero,hDTwo₁,map_neg,map_mul,neg_mul]
        ring
    rw [map_sub,E.map_sub,hE,sub_zero,hh]
  have hTarget : E (transverseCurl P.covariantU P.covariantV) = 0 := by
    change diskFrequencyLinear 1 (pderiv 0 P.covariantV-pderiv 1 P.covariantU) = _
    rw [map_sub,diskFrequencyLinear_pderiv,diskFrequencyLinear_pderiv,show diskFrequencyLinear 1 P.covariantV = 0 from hV,
      show diskFrequencyLinear 1 P.covariantU = 0 from hU,map_zero,map_zero,sub_zero]
  have hC (i j : Fin 2) (l : Fin 3) :
      E (homogeneousComponent 1 (pderiv i (D l)*pderiv j (Q.shape l))) =
      C ((pderiv i (![C (-w*a)*vPoly,C (w*b)*uPoly,C (-a)*uPoly] l)).coeff 0)*pderiv j (![X₁,Y₁,Z₁] l)+
      C ((pderiv i (![C (-s*a*k)*uPoly,C (s*b*k)*vPoly,0] l)).coeff 0)*pderiv j (![B X,B Y,B Z] l)+
      C ((pderiv j (![C a*uPoly,C b*vPoly,0] l)).coeff 0)*pderiv i (homogeneousComponent 2 (E (D l))) := by
    rw [show E = diskFrequencyLinear (K:=K) 1 from rfl,diskFrequencyLinear_homogeneous_derivative_product]
    change _ = _
    have hz : (pderiv j (E (Q.shape l))).coeff 0 = 0 :=
      ((vanishesBelow_of_homogeneous (hShapeSpectrum l)).pderiv j) 0 (by simp)
    have hp := homogeneousComponent_eq_self (hShapeSpectrum l)
    change C ((pderiv i (B (D l))).coeff 0)*pderiv j (homogeneousComponent 2 (E (Q.shape l)))+
      C ((pderiv j (E (Q.shape l))).coeff 0)*pderiv i (homogeneousComponent 2 (B (D l)))+
      C ((pderiv i (E (D l))).coeff 0)*pderiv j (homogeneousComponent 2 (B (Q.shape l)))+
      C ((pderiv j (B (Q.shape l))).coeff 0)*pderiv i (homogeneousComponent 2 (E (D l))) = _
    rw [hz,map_zero (C : K →+* DiskPolynomial K),zero_mul,add_zero,hp,hSh₁,hSh₀,pderiv_axis_homogeneous_one (B (D l)),hDBaseOne,
      pderiv_axis_homogeneous_one (E (D l)),hDOne,pderiv_axis_homogeneous_one (B (Q.shape l)),hSBaseOne]
  have hCurl : E (circularFrequencyQuadraticCurl x y s k t) =
      C (-s*a*k)*pderiv 1 (B X)+C (w*a)*pderiv 0 X₁-C a*pderiv 1 (C s*L X+Z₁+C w*(C M*uPoly^2-C M*vPoly^2))+
      C (w*b)*pderiv 1 Y₁-C (s*b*k)*pderiv 0 (B Y)+C b*pderiv 0 (C s*L Y+C w*(C (2*N)*uPoly*vPoly))-
      C a*pderiv 1 Z₁ := by
    have hU0 (r : K) : (pderiv 0 (C r*uPoly)).coeff 0 = r := by simp [uPoly,pderiv_X]
    have hU1 (r : K) : (pderiv 1 (C r*uPoly)).coeff 0 = 0 := by simp [uPoly,pderiv_X]
    have hV0 (r : K) : (pderiv 0 (C r*vPoly)).coeff 0 = 0 := by simp [vPoly,pderiv_X]
    have hV1 (r : K) : (pderiv 1 (C r*vPoly)).coeff 0 = r := by simp [vPoly,pderiv_X]
    have hP0 (i : Fin 2) : (pderiv i (0 : DiskPolynomial K)).coeff 0 = 0 := by simp
    have hCoeff0 : (0 : DiskPolynomial K).coeff 0 = 0 := by simp
    change E (Q.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV) = _
    rw [diskCurl_homogeneous_velocityPairing Q 1]
    change E (homogeneousComponent 1 ((∑ l : Fin 3, (pderiv 0 (D l)*pderiv 1 (Q.shape l)-
      pderiv 1 (D l)*pderiv 0 (Q.shape l)))-transverseCurl P.covariantU P.covariantV)) = _
    simp only [map_sub,map_sum,map_add,hC,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,vecHead,vecTail,Function.comp_apply,Fin.succ_zero_eq_one',hDTwo₀,hDTwo₁,
      hU0,hU1,hV0,hV1,hP0,hCoeff0,zero_mul,mul_zero,zero_add,add_zero,map_zero,zero_sub,sub_zero]
    have hT : E (homogeneousComponent 1 (transverseCurl P.covariantU P.covariantV)) = 0 := by
      rw [show E = diskFrequencyLinear (K:=K) 1 from rfl,diskFrequencyLinear_component,hTarget,map_zero]
    rw [hT,sub_zero]
    simp only [map_neg,map_mul,neg_mul]
    ring
  let A := -w^2*a^2*k+w*t
  let Cb := w^2*(2*a^2-b^2)*k-w*t
  have hXWeighted : L X+C k*B X = C A*uPoly^2+C Cb*vPoly^2 := by
    have h := circularFrequencyQuadraticNormal_curvature_trace_zero x y s k t hs ha
    change diskFrequencyLinear 0 (C κ*X) = C A*uPoly^2+C Cb*vPoly^2 at h
    rwa [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hκ₀,map_one,one_mul,
      show frequencyLinear 0 κ = k by simp [κ,frequencyLinear_input]] at h
  have hYWeighted : L Y-C k*B Y = C (-2*b^2*A)*uPoly*vPoly := by
    have h := circularFrequencyQuadraticBinormal_inverse_trace_zero x y s k t hs ha
    change diskFrequencyLinear 0 (C κInv*Y) = C (-2*b^2*A)*uPoly*vPoly at h
    rwa [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,
      show frequencyBase κInv = 1 from frequencyBase_input _ _ _ _,map_one,one_mul,
      show frequencyLinear 0 κInv = -k by simp [κInv,frequencyLinear_input],map_neg,neg_mul,← sub_eq_add_neg] at h
  have hGroup : E (circularFrequencyQuadraticCurl x y s k t) =
      -(C (s*a))*pderiv 1 (L X+C k*B X)+C (s*b)*pderiv 0 (L Y-C k*B Y)+
      C (w*a)*pderiv 0 X₁-C (a*w)*pderiv 1 (C M*uPoly^2-C M*vPoly^2)+
      C (w*b)*pderiv 1 Y₁+C (b*w)*pderiv 0 (C (2*N)*uPoly*vPoly)-C (2*a)*pderiv 1 Z₁ := by
    rw [hCurl]
    simp only [map_add,map_sub,pderiv_C_mul,map_mul,map_ofNat,map_neg]
    ring
  refine ⟨hCov,?_⟩
  rw [hGroup,hXWeighted,hYWeighted]
  have he := quadraticCurlTraceOne_recombination a w s k t ha
  dsimp only at he
  let c := MvPolynomial.C (σ:=Fin 2) (R:=K)
  have HE := congrArg c he
  simp only [c,X₁,Y₁,Z₁,A,Cb,M,N,uPoly,vPoly,pderiv_X,pderiv_C,pderiv_mul,pderiv_pow,
    map_add,map_sub,map_mul,map_neg,map_ofNat,map_pow,Pi.single_apply,ite_true,
    ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
    zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero,zero_sub,Nat.reduceSub,Nat.cast_ofNat] at HE ⊢
  have hPD (i : Fin 2) : pderiv i (2 : DiskPolynomial K) = 0 := by rw [← map_ofNat C 2,pderiv_C]
  simp only [hPD,zero_mul,mul_zero,add_zero,zero_add]
  linear_combination vPoly*HE

theorem circularFrequencyQuadraticRawCovariant_trace_one
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let Q := circularFrequencyQuadraticParticular x y s k t
    ∀ j : Fin 2, diskFrequencyLinear 1
      (homogeneousComponent 2 (Q.rawCovariant 1 κ τ P.pitch (![P.covariantU,P.covariantV] j) j)) =
      circularFrequencyQuadraticCovariantTraceOne x y s k t j :=
  (circularFrequencyQuadratic_trace_one_bundle x y s k t hs ha).1

theorem circularFrequencyQuadraticRawCurl_trace_one
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    diskFrequencyLinear 1 (circularFrequencyQuadraticCurl x y s k t) =
      C (s*(-2*(5*x.eta^4*x.w^2-4*x.w^2-1)/x.eta*k+
        x.w*(5*x.eta^4-4)/x.eta^3*t))*vPoly :=
  (circularFrequencyQuadratic_trace_one_bundle x y s k t hs ha).2

theorem circularFrequencyQuadraticCurl_v_trace_one (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    frequencyLinear 1 (transverseCoefficient (circularFrequencyQuadraticCurl x y s k t) 0 1) =
      s*(-2*(5*x.eta^4*x.w^2-4*x.w^2-1)/x.eta*k+x.w*(5*x.eta^4-4)/x.eta^3*t) := by
  have h := circularFrequencyQuadraticRawCurl_trace_one x y s k t hs ha
  have hc := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 0 1) h
  simp only [transverseCoefficient,coeff_diskFrequencyLinear,Finsupp.single_zero,zero_add,
    vPoly,C_mul_X_eq_monomial,coeff_monomial,ite_true] at hc
  simpa only [transverseCoefficient,Finsupp.single_zero,zero_add] using hc

theorem circularFrequencyQuadraticFree_trace_one_exact (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    frequencyLinear 1 (circularFrequencyQuadraticFree x y s k t) =
      s*(-(5*x.eta^4*x.w^2-4*x.w^2-1)/x.w*k+(5*x.eta^4-4)/(2*x.eta^2)*t) := by
  rw [circularFrequencyQuadraticFree_trace_one,circularFrequencyQuadraticCurl_v_trace_one x y s k t hs ha]
  have h2 : (2 : K) ≠ 0 := by norm_num
  field_simp [ha,hw,h2]

theorem circularLinearFrequencyFirstRow_top_exact (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    (circularLinearFrequencyRows x y s k t 0).coeff 2 =
      s^2*(-2*(3*x.eta^4*x.w^2-3*x.w^2-1)/(x.eta*x.w)*k+
        4*(x.eta^4-1)/x.eta^3*t) := by
  rw [circularLinearFrequencyFirstRow_top x y s k t hs ha,
    circularFrequencyQuadraticFree_trace_one_exact x y s k t hs ha hw]
  have h2 : (2 : K) ≠ 0 := by norm_num
  field_simp [ha,hw,h2] <;> ring

end

end GarrenBoozer.Generic
