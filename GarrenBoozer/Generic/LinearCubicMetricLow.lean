import GarrenBoozer.Generic.LinearCubicTangentLow

/-! The metric projection giving the exponent-two normal cubic shape. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 850000 in
theorem circularFrequencyCubicNormal_trace_two_metric
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    let A := s^2*k*a^2/2
    let B := s^2*k*b^2/2
    let Q := -s^2*k
    let M := s*(t-2*a^2*w*k)
    let N := -b^2*M/2
    let R := frequencyLinear 1 (circularFrequencyQuadraticFree x y s k t)
    let z := circularFrequencyCubicTangent x y s k t
    diskFrequencyLinear 2 (circularFrequencyCubicNormal x y s k t) =
      C (-w*a)*vPoly*(C (s*M-2*w*(A+B))*uPoly*vPoly)+
      C (w*b)*uPoly*(C (w*Q+s*R)*uPoly^2+C (s*N-w*Q)*vPoly^2)+
      (C s*diskFrequencyLinear 1 z+C w*frequencyDiskRotation (diskFrequencyLinear 2 z)) := by
  intro a b w A B Q M N R z
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let E := diskFrequencyLinear (K:=K) 2
  let L := diskFrequencyBase (K:=K)
  let θ := AddMonoidAlgebra.map (constantBaseFrequencyAngle s) (M := Fin 2 →₀ ℕ)
  let Z := singleShapeTerm θ 2 z
  let q₂ := circularFrequencyQuadraticCompleted x y s k t
  let qZ := q₂+Z
  let D := qZ.fieldLine 1 κ τ P.pitch
  let X₂ := C A*uPoly^2-C B*vPoly^2
  let Y₂ := C Q*uPoly*vPoly
  let Z₂ := E z
  let Z₁ := diskFrequencyLinear 1 z
  let Q₀ := C (s*M-2*w*(A+B))*uPoly*vPoly
  let Q₁ := C (w*Q+s*R)*uPoly^2+C (s*N-w*Q)*vPoly^2
  let Q₂ := C s*Z₁+C w*frequencyDiskRotation Z₂
  have h2 : (2:K) ≠ 0 := by norm_num
  obtain ⟨hS,hT₀,hT₁,hT₂⟩ := circularFrequencyQuadraticCompleted_trace_two x y s k t hs ha
  have hκ : frequencyLinear 2 κ = 0 := (baseFrequencyInput_degree 1 k 0 (by decide)) 2 (by decide)
  have hτ : frequencyLinear 2 τ = 0 := (baseFrequencyInput_degree 0 t 0 (by decide)) 2 (by decide)
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input _ _ _ _
  have hτ₀ : frequencyBase τ = 0 := frequencyBase_input _ _ _ _
  have hp : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map 2 (circularTargets x y (RingHom.id K)).pitch
  have hp₀ : (L P.pitch).coeff 0 = w := by
    rw [coeff_diskFrequencyBase]
    let c₀ : DiskPolynomial (constantBaseFrequencies K) →+* constantBaseFrequencies K := constantCoeff
    change frequencyBase (c₀ (C (constantBaseFrequencyOfScalar w)+
      C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2))) = _
    have hu : c₀ uPoly = 0 := constantCoeff_X _ 0
    have hv : c₀ vPoly = 0 := constantCoeff_X _ 1
    rw [c₀.map_add,c₀.map_mul,c₀.map_add,map_pow c₀,map_pow c₀,hu,hv,zero_pow (by decide),
      zero_add,mul_zero,add_zero,constantCoeff_C,frequencyBase_ofScalar]
  have hSZ (i : Fin 3) : E (qZ.shape i) = ![X₂,Y₂,Z₂] i := by
    change E (q₂.shape i+Z.shape i) = _
    rw [E.map_add,show E (q₂.shape i) = ![X₂,Y₂,0] i from hS i]
    fin_cases i
    · change X₂+E 0 = X₂
      rw [E.map_zero,add_zero]
    · change Y₂+E 0 = Y₂
      rw [E.map_zero,add_zero]
    · change 0+Z₂ = Z₂
      rw [zero_add]
  have hTZ₀ : E (qZ.toroidal 0) = C (s*M)*uPoly*vPoly := by
    change E (q₂.toroidal 0+0) = _
    rw [add_zero]
    exact hT₀
  have hTZ₁ : E (qZ.toroidal 1) = C (s*N)*vPoly^2+C (s*R)*uPoly^2 := by
    change E (q₂.toroidal 1+0) = _
    rw [add_zero]
    exact hT₁
  have hTZ₂ : E (qZ.toroidal 2) = X₂+C s*Z₁ := by
    change E (q₂.toroidal 2+θ z) = _
    rw [E.map_add,show E (q₂.toroidal 2) = X₂ from hT₂]
    exact congrArg (X₂+·) (diskFrequencyLinear_angle z 2 s)
  obtain ⟨hDU,hDV,hDZ⟩ := diskFrequencyLinear_fieldLine_components 2 qZ κ τ P.pitch hκ hτ hp
  change E (D 0) = _ at hDU
  change E (D 1) = _ at hDV
  change E (D 2) = _ at hDZ
  simp only [hκ₀,hτ₀,map_one,map_zero,one_mul,zero_mul,sub_zero,add_zero] at hDU hDV hDZ
  change E (D 0) = E (qZ.toroidal 0)+E (qZ.shape 2)+L P.pitch*frequencyDiskRotation (E (qZ.shape 0)) at hDU
  change E (D 1) = E (qZ.toroidal 1)+L P.pitch*frequencyDiskRotation (E (qZ.shape 1)) at hDV
  change E (D 2) = E (qZ.toroidal 2)-E (qZ.shape 0)+L P.pitch*frequencyDiskRotation (E (qZ.shape 2)) at hDZ
  rw [hTZ₀,hSZ 2,hSZ 0] at hDU
  rw [hTZ₁,hSZ 1] at hDV
  rw [hTZ₂,hSZ 0,hSZ 2] at hDZ
  change E (D 0) = C (s*M)*uPoly*vPoly+Z₂+L P.pitch*frequencyDiskRotation X₂ at hDU
  change E (D 1) = (C (s*N)*vPoly^2+C (s*R)*uPoly^2)+L P.pitch*frequencyDiskRotation Y₂ at hDV
  have hDEZ : E (D 2) = C s*Z₁+L P.pitch*frequencyDiskRotation Z₂ := by
    change E (D 2) = (X₂+C s*Z₁)-X₂+L P.pitch*frequencyDiskRotation Z₂ at hDZ
    rwa [add_sub_cancel_left] at hDZ
  have hu := isHomogeneous_X (R:=K) (0:Fin 2)
  have hv := isHomogeneous_X (R:=K) (1:Fin 2)
  have hZ₁h : Z₁.IsHomogeneous 3 := diskFrequencyLinear_homogeneous (circularFrequencyCubicTangent_degree x y s k t) 1
  have hZ₂h : Z₂.IsHomogeneous 3 := diskFrequencyLinear_homogeneous (circularFrequencyCubicTangent_degree x y s k t) 2
  have hRotX : frequencyDiskRotation X₂ = C (-2*(A+B))*uPoly*vPoly := by
    simp [frequencyDiskRotation,X₂,uPoly,vPoly,pderiv_X,pow_two,map_sub,map_add,map_mul,map_neg,map_ofNat]
    ring
  have hRotY : frequencyDiskRotation Y₂ = C Q*uPoly^2-C Q*vPoly^2 := by
    simp [frequencyDiskRotation,Y₂,uPoly,vPoly,pderiv_X,pow_two,mul_assoc,mul_comm,mul_left_comm]
  have hRotZh : (frequencyDiskRotation Z₂).IsHomogeneous 3 := by
    have hh := circularFrequencyCubicTangent_trace_two_exact x y s k t hs ha h2
    let z₂ := circularCubicTangentTwoScalars x y s k t
    change Z₂ = C z₂.1*uPoly^2*vPoly+C z₂.2*vPoly^3 at hh
    have he : frequencyDiskRotation Z₂ =
        C z₂.1*uPoly^3+C (3*z₂.2-2*z₂.1)*uPoly*vPoly^2 := by
      rw [hh]
      simp only [frequencyDiskRotation,uPoly,vPoly,pderiv_X,pderiv_mul,pderiv_pow,pderiv_C,map_add,map_sub,map_ofNat,
        map_mul,Pi.single_apply,ite_true,ite_eq_right (show (0:Fin 2) ≠ 1 by decide),ite_eq_right (show (1:Fin 2) ≠ 0 by decide),
        mul_zero,zero_mul,one_mul,mul_one,zero_add,add_zero,Nat.cast_ofNat,Nat.reduceSub]
      ring
    rw [he]
    exact ((hu.pow 3).C_mul _).add ((hu.C_mul _).mul (hv.pow 2))
  rw [hRotX] at hDU
  rw [hRotY] at hDV
  have hRX := (hu.C_mul (-2*(A+B))).mul hv
  have hRY := ((hu.pow 2).C_mul Q).sub ((hv.pow 2).C_mul Q)
  have hTU := (hu.C_mul (s*M)).mul hv
  have hTV := ((hv.pow 2).C_mul (s*N)).add ((hu.pow 2).C_mul (s*R))
  have hEU : VanishesBelow 2 (E (D 0)) := by
    rw [hDU]
    exact ((vanishesBelow_of_homogeneous hTU).add ((vanishesBelow_of_homogeneous hZ₂h).mono (by decide))).add
      ((vanishesBelow_of_homogeneous hRX).mul_left _)
  have hEV : VanishesBelow 2 (E (D 1)) := by
    rw [hDV]
    exact (vanishesBelow_of_homogeneous hTV).add ((vanishesBelow_of_homogeneous hRY).mul_left _)
  have hEZ : VanishesBelow 3 (E (D 2)) := by
    rw [hDEZ]
    exact (vanishesBelow_of_homogeneous (hZ₁h.C_mul s)).add ((vanishesBelow_of_homogeneous hRotZh).mul_left _)
  have hDU₂ : homogeneousComponent 2 (E (D 0)) = Q₀ := by
    rw [hDU,map_add,map_add,homogeneousComponent_eq_self hTU,
      (vanishesBelow_of_homogeneous hZ₂h).homogeneousComponent_eq_zero (by decide),add_zero,
      homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hRX),hp₀,homogeneousComponent_eq_self hRX]
    simp only [Q₀,map_add,map_mul,map_sub,map_neg,map_ofNat]
    ring
  have hDV₂ : homogeneousComponent 2 (E (D 1)) = Q₁ := by
    rw [hDV,map_add,homogeneousComponent_eq_self hTV,
      homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hRY),hp₀,homogeneousComponent_eq_self hRY]
    simp only [Q₁,map_add,map_mul,map_sub]
    ring
  have hDZ₃ : homogeneousComponent 3 (E (D 2)) = Q₂ := by
    rw [hDEZ,map_add,homogeneousComponent_eq_self (hZ₁h.C_mul s),
      homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hRotZh),hp₀,homogeneousComponent_eq_self hRotZh]
  let q₁ := principalEllipse x s k t
  let r₁ := singleShapeTerm θ 2 (circularFrequencyQuadraticTangent x y s k t)
  let r₂ := singleShapeTerm θ 0 (circularFrequencyQuadraticNormal x y s k t)
  let r₃ := singleShapeTerm θ 1 (circularFrequencyQuadraticBinormal x y s k t)
  let r₄ := freeBinormalData 0 (circularFrequencyQuadraticFree x y s k t)
    (constantBaseFrequencyAngle s (circularFrequencyQuadraticFree x y s k t))
  let tail := (((r₁+r₂)+r₃)+r₄)+Z
  have hQ : qZ = q₁+tail := by
    change ((((q₁+r₁)+r₂)+r₃)+r₄)+Z = q₁+tail
    simp only [tail,DiskJetData.add_assoc]
  have ht : tail.VanishesBelow 2 :=
    ((((circularFrequency_single_order s 2 _ (circularFrequencyQuadraticTangent_degree x y s k t)).add
      (circularFrequency_single_order s 0 _ (circularFrequencyQuadraticNormal_degree x y s k t))).add
      (circularFrequency_single_order s 1 _ (circularFrequencyQuadraticBinormal_degree x y s k t))).add
      (freeBinormalData_order 0 _ _)).add ((circularFrequency_singleShape_order s 2 _ (circularFrequencyCubicTangent_degree x y s k t)).mono (by decide))
  have hQZ : qZ.VanishesBelow 1 := by
    rw [hQ]
    exact (leadingPlanarEllipse_order _ _ _ _ _ _).add (ht.mono (by decide))
  have hBaseAxis (i : Fin 3) : (L (D i)).coeff 0 = (![0,0,1] : Fin 3 → K) i := by
    change (diskFrequencyBase (qZ.fieldLine 1 κ τ P.pitch i)).coeff 0 = _
    rw [coeff_diskFrequencyBase,qZ.fieldLine_coeff_axis hQZ 1 κ τ P.pitch]
    fin_cases i
    · exact (frequencyBaseHom (K:=K)).map_zero
    · exact (frequencyBaseHom (K:=K)).map_zero
    · change frequencyBase ((C 1 : DiskPolynomial (constantBaseFrequencies K)).coeff 0) = 1
      rw [coeff_C,ite_eq_left rfl]
      exact (frequencyBaseHom (K:=K)).map_one
  have hBaseOrd (i : Fin 3) (hi : i ≠ 2) : VanishesBelow 1 (L (D i)) := by
    intro d hd
    obtain rfl := (Finsupp.degree_eq_zero_iff d).mp (by omega : d.degree = 0)
    rw [hBaseAxis]
    fin_cases i
    · rfl
    · rfl
    · exact (hi rfl).elim
  have hBaseOne (i : Fin 3) : homogeneousComponent 1 (L (D i)) =
      homogeneousComponent 1 (L (q₁.fieldLine 1 κ τ P.pitch i)) := by
    change homogeneousComponent 1 (L (qZ.fieldLine 1 κ τ P.pitch i)) = _
    rw [hQ,DiskJetData.fieldLine_add,Pi.add_apply,L.map_add,map_add,
      (diskFrequencyBase_order (ht.fieldLineChange 1 κ τ P.pitch i)).homogeneousComponent_eq_zero (by decide),add_zero]
  obtain ⟨hVelU,hVelV⟩ := principalEllipse_base_velocity x y s k t
  have hI : E (homogeneousComponent 3 (D ⬝ᵥ D)) =
      2*(C (-w*a)*vPoly*Q₀+C (w*b)*uPoly*Q₁+Q₂) := by
    have hh := diskFrequencyLinear_metric_three 2 D (hBaseOrd 0 (by decide)) (hBaseOrd 1 (by decide)) hEU hEV hEZ (hBaseAxis 2)
    change E (homogeneousComponent 3 (D ⬝ᵥ D)) =
      2*(homogeneousComponent 1 (L (D 0))*homogeneousComponent 2 (E (D 0))+
        homogeneousComponent 1 (L (D 1))*homogeneousComponent 2 (E (D 1))+homogeneousComponent 3 (E (D 2))) at hh
    rwa [hBaseOne 0,hBaseOne 1,show homogeneousComponent 1 (L (q₁.fieldLine 1 κ τ P.pitch 0)) = C (-w*a)*vPoly from hVelU,
      show homogeneousComponent 1 (L (q₁.fieldLine 1 κ τ P.pitch 1)) = C (w*b)*uPoly from hVelV,hDU₂,hDV₂,hDZ₃] at hh
  have hMetric : E P.metric = 0 := by
    have hb := congrArg CircularTargets.metric (circularTargets_map x y (RingHom.id K) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at hb
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id K)).metric = P.metric at hb
    rw [← hb]
    exact diskScalar_zero_of_map 2 _
  have he : E (homogeneousComponent 3 (qZ.rawMetric 1 κ τ P.pitch P.metric)) =
      2*(C (-w*a)*vPoly*Q₀+C (w*b)*uPoly*Q₁+Q₂) := by
    change E (homogeneousComponent 3 (D ⬝ᵥ D-P.metric)) = _
    rw [map_sub,E.map_sub,show E (homogeneousComponent 3 P.metric) = 0 from by
      rw [show E = diskFrequencyLinear (K:=K) 2 from rfl,diskFrequencyLinear_component,hMetric,map_zero],sub_zero,hI]
  let f := constantBaseFrequencyOfScalar (1/2:K)*κInv
  have hf : frequencyLinear 2 f = 0 := by simp [f,κInv,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar]
  have hf₀ : frequencyBase f = 1/2 := by
    change frequencyBaseHom f = _
    rw [show f = constantBaseFrequencyOfScalar (1/2:K)*κInv from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase (constantBaseFrequencyOfScalar (1/2:K))*frequencyBase κInv = _
    simp [κInv,frequencyBase_input,frequencyBase_ofScalar]
  change E (homogeneousComponent 3 (qZ.rawMetric 1 κ τ P.pitch P.metric)*C f) = _
  rw [show E = diskFrequencyLinear (K:=K) 2 from rfl,diskFrequencyLinear_mul,diskFrequencyLinear_scalar,
    diskFrequencyBase_C,hf,hf₀,map_zero,mul_zero,zero_add,he]
  have hHalf : (2 : DiskPolynomial K)*C (1/2:K) = 1 := by
    rw [mul_comm,← map_ofNat C 2,← map_mul,div_mul_cancel₀ _ h2,map_one]
  rw [mul_comm (2:DiskPolynomial K) _,mul_assoc,hHalf,mul_one]

end

end GarrenBoozer.Generic
