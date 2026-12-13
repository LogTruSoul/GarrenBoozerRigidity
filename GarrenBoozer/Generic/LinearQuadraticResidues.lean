import GarrenBoozer.Generic.LinearTransverseCoefficients

/-! The quadratic shape contributions at the lowest Laurent exponent. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem diskFrequencyLinear_monomial_below (p : DiskPolynomial (constantBaseFrequencies K)) {e : ℤ}
    (he : e < -1) : diskFrequencyLinear e p = 0 := by
  ext d
  rw [coeff_diskFrequencyLinear]
  exact (diskFrequency_trace_below _ he _).trans (by simp)

set_option maxHeartbeats 650000 in
theorem circularFrequencyQuadraticNormal_residue
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    let b := x.eta⁻¹
    let w := x.w
    let σ := -(2*w*(1-x.eta^4)*k+2*x.eta^2*t)/s
    diskFrequencyLinear (-1) (circularFrequencyQuadraticNormal x y s k t) = C (w^2*b^2*σ)*uPoly*vPoly := by
  intro b w σ
  let a := x.eta
  let J := w*b^2*σ/2
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let ζ := baseFrequencyInput 0 σ (-1) (by decide)
  let a₁ := constantBaseFrequencyOfScalar a*κInv
  let c₁ := κ*constantBaseFrequencyOfScalar b
  let b₁ := ζ*c₁
  let D := constantBaseFrequencyAngle s
  let θ := AddMonoidAlgebra.map D (M := Fin 2 →₀ ℕ)
  let q := principalEllipse x s k t
  let z := circularFrequencyQuadraticTangent x y s k t
  let R := singleShapeTerm θ 2 z
  let qZ := q+R
  let U := qZ.fieldLine 1 κ τ P.pitch
  let E := diskFrequencyLinear (K:=K) (-1)
  let L := diskFrequencyBase (K:=K)
  let T := C (-J)*uPoly^2+C J*vPoly^2
  have hT : E z = T := circularFrequencyQuadraticTangent_residue x y s k t
  have hκ : frequencyLinear (-1) κ = 0 := by simp [κ,frequencyLinear_input]
  have hτ : frequencyLinear (-1) τ = 0 := by simp [τ,frequencyLinear_input]
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input _ _ _ _
  have hτ₀ : frequencyBase τ = 0 := frequencyBase_input _ _ _ _
  have hPitch : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map (-1) (circularTargets x y (RingHom.id K)).pitch
  have hPitch₀ : (L P.pitch).coeff 0 = w := by
    rw [coeff_diskFrequencyBase,frequencyPitch_coeff,frequencyBase_ofScalar]
  have hA : frequencyLinear (-1) a₁ = 0 := by simp [a₁,κInv,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar]
  have hC : frequencyLinear (-1) c₁ = 0 := by simp [c₁,κ,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar]
  have hB : frequencyLinear (-1) b₁ = σ*b := by
    have hc₀ : frequencyBase c₁ = b := by
      change frequencyBaseHom c₁ = _
      rw [show c₁ = κ*constantBaseFrequencyOfScalar b from rfl,(frequencyBaseHom (K:=K)).map_mul]
      change frequencyBase κ*frequencyBase (constantBaseFrequencyOfScalar b) = _
      rw [hκ₀,frequencyBase_ofScalar,one_mul]
    change frequencyLinear (-1) (ζ*c₁) = _
    rw [frequencyLinear_mul,show frequencyBase ζ = 0 from frequencyBase_input _ _ _ _,hc₀,
      show frequencyLinear (-1) ζ = σ from by simp [ζ,frequencyLinear_input],zero_mul,zero_add,mul_comm]
  have hShape : E (qZ.shape 0) = 0 ∧ E (qZ.shape 1) = C (σ*b)*uPoly ∧ E (qZ.shape 2) = T := by
    refine ⟨?_,?_,?_⟩
    · rw [show qZ.shape 0 = C a₁*uPoly+0 from rfl]
      change diskFrequencyLinear (-1) (C a₁*uPoly+0) = _
      simp only [add_zero,diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyLinear_X,uPoly,
        hA,map_zero,zero_mul,mul_zero,zero_add]
    · rw [show qZ.shape 1 = C b₁*uPoly+C c₁*vPoly+0 from rfl]
      change diskFrequencyLinear (-1) (C b₁*uPoly+C c₁*vPoly+0) = _
      simp only [add_zero,map_add,diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyLinear_X,diskFrequencyBase_X,
        uPoly,vPoly,hB,hC,map_zero,zero_mul,mul_zero,zero_add,add_zero]
    · rw [show qZ.shape 2 = 0+z from rfl,zero_add,hT]
  have hθ (p : DiskPolynomial (constantBaseFrequencies K)) : E (θ p) = 0 := by
    change diskFrequencyLinear (-1) (θ p) = 0
    rw [diskFrequencyLinear_angle,diskFrequencyLinear_monomial_below _ (by decide),mul_zero]
  have hDA (r : constantBaseFrequencies K) : frequencyLinear (-1) (D r) = 0 := by
    rw [frequencyLinear_angle_trace,diskFrequency_trace_below _ (by decide),mul_zero]
  have hTor : E (qZ.toroidal 0) = 0 ∧ E (qZ.toroidal 1) = 0 ∧ E (qZ.toroidal 2) = 0 := by
    refine ⟨?_,?_,?_⟩
    · rw [show qZ.toroidal 0 = C (D a₁)*uPoly+0 from rfl]
      change diskFrequencyLinear (-1) (C (D a₁)*uPoly+0) = _
      simp only [add_zero,diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyLinear_X,uPoly,
        hDA,map_zero,zero_mul,mul_zero,zero_add]
    · rw [show qZ.toroidal 1 = C (D b₁)*uPoly+C (D c₁)*vPoly+0 from rfl]
      change diskFrequencyLinear (-1) (C (D b₁)*uPoly+C (D c₁)*vPoly+0) = _
      simp only [add_zero,map_add,diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyLinear_X,
        uPoly,vPoly,hDA,map_zero,zero_mul,mul_zero,zero_add]
    · rw [show qZ.toroidal 2 = 0+θ z from rfl,zero_add,hθ]
  obtain ⟨hU,hV,hZ⟩ := diskFrequencyLinear_fieldLine_components (-1) qZ κ τ P.pitch hκ hτ hPitch
  change E (U 0) = _ at hU
  change E (U 1) = _ at hV
  change E (U 2) = _ at hZ
  simp only [hκ₀,hτ₀,map_zero,map_one,zero_mul,one_mul,sub_zero,add_zero] at hU hV hZ
  change E (U 0) = E (qZ.toroidal 0)+E (qZ.shape 2)+L P.pitch*frequencyDiskRotation (E (qZ.shape 0)) at hU
  change E (U 1) = E (qZ.toroidal 1)+L P.pitch*frequencyDiskRotation (E (qZ.shape 1)) at hV
  change E (U 2) = E (qZ.toroidal 2)-E (qZ.shape 0)+L P.pitch*frequencyDiskRotation (E (qZ.shape 2)) at hZ
  simp only [hTor.1,hTor.2.1,hTor.2.2,hShape.1,hShape.2.1,hShape.2.2,zero_add,sub_zero] at hU hV hZ
  have hr₀ : frequencyDiskRotation (0 : DiskPolynomial K) = 0 := by simp [frequencyDiskRotation]
  have hr₁ : frequencyDiskRotation (C (σ*b)*uPoly) = -(C (σ*b)*vPoly) := by
    simp [frequencyDiskRotation,uPoly,vPoly,pderiv_X,mul_comm]
  have hr₂ : frequencyDiskRotation T = C (4*J)*uPoly*vPoly := by
    simp [frequencyDiskRotation,T,uPoly,vPoly,pderiv_X,pow_two,map_neg,map_mul,map_ofNat]
    ring
  rw [hr₀,mul_zero,add_zero] at hU
  rw [hr₁] at hV
  rw [hr₂] at hZ
  have huv := isHomogeneous_X (R:=K) (0:Fin 2)
  have hvv := isHomogeneous_X (R:=K) (1:Fin 2)
  have hUV := (huv.C_mul (4*J)).mul hvv
  have hZord : VanishesBelow 2 (E (U 2)) := by rw [hZ]; exact (vanishesBelow_of_homogeneous hUV).mul_left _
  have hUord : VanishesBelow 1 (E (U 0)) := by
    rw [hU]
    exact (vanishesBelow_of_homogeneous (((huv.pow 2).C_mul (-J)).add ((hvv.pow 2).C_mul J))).mono (by decide)
  have hVord : VanishesBelow 1 (E (U 1)) := by
    rw [hV]
    exact (vanishesBelow_of_homogeneous ((hvv.C_mul (σ*b)).neg)).mul_left _
  have hShapeOrd := circularFrequency_single_order s 2 z (circularFrequencyQuadraticTangent_degree x y s k t)
  have hQOrd : qZ.VanishesBelow 1 := (leadingPlanarEllipse_order _ _ _ _ _ _).add (hShapeOrd.mono (by decide))
  have hAxis (i : Fin 3) : (L (U i)).coeff 0 = (![0,0,1] : Fin 3 → K) i := by
    change (diskFrequencyBase (qZ.fieldLine 1 κ τ P.pitch i)).coeff 0 = _
    rw [coeff_diskFrequencyBase,qZ.fieldLine_coeff_axis hQOrd 1 κ τ P.pitch]
    fin_cases i
    · exact (frequencyBaseHom (K:=K)).map_zero
    · exact (frequencyBaseHom (K:=K)).map_zero
    · change frequencyBase ((C 1 : DiskPolynomial (constantBaseFrequencies K)).coeff 0) = 1
      rw [coeff_C,ite_eq_left rfl]
      exact (frequencyBaseHom (K:=K)).map_one
  have hBaseOrd (i : Fin 3) (hi : i ≠ 2) : VanishesBelow 1 (L (U i)) := by
    intro d hd
    obtain rfl := (Finsupp.degree_eq_zero_iff d).mp (by omega : d.degree = 0)
    rw [hAxis]
    fin_cases i
    · rfl
    · rfl
    · exact (hi rfl).elim
  have hBProj (i : Fin 3) : homogeneousComponent 1 (L (U i)) =
      homogeneousComponent 1 (L (q.fieldLine 1 κ τ P.pitch i)) := by
    change homogeneousComponent 1 (L ((q+R).fieldLine 1 κ τ P.pitch i)) = _
    rw [DiskJetData.fieldLine_add,Pi.add_apply,L.map_add,map_add,
      (diskFrequencyBase_order (hShapeOrd.fieldLineChange 1 κ τ P.pitch i)).homogeneousComponent_eq_zero (by decide),add_zero]
  have hEU : homogeneousComponent 1 (E (U 0)) = 0 := by
    rw [hU]
    exact (vanishesBelow_of_homogeneous (((huv.pow 2).C_mul (-J)).add ((hvv.pow 2).C_mul J))).homogeneousComponent_eq_zero (by decide)
  have hEV : homogeneousComponent 1 (E (U 1)) = C w*(-(C (σ*b)*vPoly)) := by
    rw [hV,homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous ((hvv.C_mul (σ*b)).neg)),hPitch₀,
      homogeneousComponent_eq_self ((hvv.C_mul (σ*b)).neg)]
  have hEZ : homogeneousComponent 2 (E (U 2)) = C w*(C (4*J)*uPoly*vPoly) := by
    rw [hZ,homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hUV),hPitch₀,homogeneousComponent_eq_self hUV]
  have hW := diskFrequencyLinear_metric_two (-1) U (hBaseOrd 0 (by decide)) (hBaseOrd 1 (by decide))
    hUord hVord hZord (hAxis 2)
  have hBV : homogeneousComponent 1 (L (U 1)) = C (w*b)*uPoly := by
    rw [hBProj]
    exact (principalEllipse_base_velocity x y s k t).2
  let f₂ : DiskPolynomial K := C (w^2*b^2*σ)*uPoly*vPoly
  have hProj : E (homogeneousComponent 2 (U ⬝ᵥ U)) = f₂+f₂ := by
    have hh : (C (w*b)*uPoly)*(C w*(-(C (σ*b)*vPoly)))+C w*(C (4*J)*uPoly*vPoly) = f₂ := by
      have h2 : (2:K) ≠ 0 := by norm_num
      have hSimpl : -(w*b)*(w*σ*b)+w*(4*J)=w^2*b^2*σ := by
        dsimp [J]
        field_simp [h2]
        ring
      have H := congrArg (C (σ:=Fin 2)) hSimpl
      simp only [f₂,map_add,map_mul,map_neg,map_pow,map_ofNat] at H ⊢
      linear_combination uPoly*vPoly*H
    change E (homogeneousComponent 2 (U ⬝ᵥ U)) = _ at hW
    rw [hEU,hEV,hBV,hEZ,mul_zero,zero_add,hh] at hW
    exact hW
  have hp : E P.metric = 0 := by
    have hb := congrArg CircularTargets.metric (circularTargets_map x y (RingHom.id K) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at hb
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id K)).metric = P.metric at hb
    rw [← hb]
    exact diskScalar_zero_of_map (-1) _
  have hMetric : E (homogeneousComponent 2 (qZ.rawMetric 1 κ τ P.pitch P.metric)) = f₂+f₂ := by
    change E (homogeneousComponent 2 (U ⬝ᵥ U-P.metric)) = _
    rw [map_sub,E.map_sub,show E (homogeneousComponent 2 P.metric) = 0 from by
      rw [show E = diskFrequencyLinear (K:=K) (-1) from rfl,diskFrequencyLinear_component,hp,map_zero],sub_zero,hProj]
  let f := constantBaseFrequencyOfScalar (1/2:K)*κInv
  have hf : frequencyLinear (-1) f = 0 := by simp [f,κInv,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar]
  have hb : frequencyBase f = 1/2 := by
    change frequencyBaseHom f = _
    rw [show f = constantBaseFrequencyOfScalar (1/2:K)*κInv from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase (constantBaseFrequencyOfScalar (1/2:K))*frequencyBase κInv = _
    simp [κInv,frequencyBase_ofScalar,frequencyBase_input]
  change diskFrequencyLinear (-1) (homogeneousComponent 2 (qZ.rawMetric 1 κ τ P.pitch P.metric)*C f) = f₂
  rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hf,hb,map_zero,mul_zero,zero_add,hMetric]
  have hh : (2:DiskPolynomial K)*C (1/2:K) = 1 := by
    rw [mul_comm,← map_ofNat C 2,← map_mul,div_mul_cancel₀ _ (by norm_num),map_one]
  linear_combination f₂*hh

set_option maxHeartbeats 650000 in
theorem circularFrequencyQuadraticBinormal_residue_uv
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    let b := x.eta⁻¹
    let σ := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s
    transverseCoefficient (diskFrequencyLinear (-1) (circularFrequencyQuadraticBinormal x y s k t)) 1 1 =
      σ*b^2*transverseCoefficient (diskFrequencyBase (circularFrequencyQuadraticNormal x y s k t)) 1 1 := by
  intro b σ
  let a := x.eta
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let ζ := baseFrequencyInput 0 σ (-1) (by decide)
  let a₁ := constantBaseFrequencyOfScalar a*κInv
  let c₁ := κ*constantBaseFrequencyOfScalar b
  let b₁ := ζ*c₁
  let E := diskFrequencyLinear (K:=K) (-1)
  let B := diskFrequencyBase (K:=K)
  let D := constantBaseFrequencyAngle s
  let θ := AddMonoidAlgebra.map D (M := Fin 2 →₀ ℕ)
  let q := principalEllipse x s k t
  let X := circularFrequencyQuadraticNormal x y s k t
  let Z := circularFrequencyQuadraticTangent x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let rx := singleShapeTerm θ 0 X
  let rz := singleShapeTerm θ 2 Z
  let J := homogeneousComponent 1 (((q+rz)+rx).rawJacobian 1 κ τ P.jacobian)
  have hc₁ : frequencyLinear (-1) c₁ = 0 := by simp [c₁,κ,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar]
  have hc₀ : frequencyBase c₁ = b := by
    change frequencyBaseHom c₁ = _
    rw [show c₁ = κ*constantBaseFrequencyOfScalar b from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase κ*frequencyBase (constantBaseFrequencyOfScalar b) = _
    rw [frequencyBase_input,frequencyBase_ofScalar,one_mul]
  have hb₀ : frequencyBase b₁ = 0 := by
    change frequencyBaseHom (ζ*c₁) = _
    rw [(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase ζ*frequencyBase c₁ = _
    rw [frequencyBase_input,zero_mul]
  have hb₁ : frequencyLinear (-1) b₁ = b*σ := by
    change frequencyLinear (-1) (ζ*c₁) = _
    rw [frequencyLinear_mul,show frequencyBase ζ = 0 from frequencyBase_input _ _ _ _,hc₀,
      show frequencyLinear (-1) ζ = σ from by simp [ζ,frequencyLinear_input],zero_mul,zero_add]
  have hκ : frequencyLinear (-1) κ = 0 := by simp [κ,frequencyLinear_input]
  have ha₁ : frequencyLinear (-1) a₁ = 0 := by simp [a₁,κInv,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar]
  have hAtom : frequencyLinear (-1) (a₁*c₁*κ*a₁) = 0 := by
    simp only [frequencyLinear_mul,hκ,hc₁,ha₁,mul_zero,zero_mul,zero_add]
  have hx := circularFrequencyQuadraticNormal_degree x y s k t
  have hXord := circularFrequency_single_order s 0 X hx
  have hZord := circularFrequency_single_order s 2 Z (circularFrequencyQuadraticTangent_degree x y s k t)
  have hOrd : (q+rx).VanishesBelow 1 := (leadingPlanarEllipse_order _ _ _ _ _ _).add (hXord.mono (by decide))
  have hJ : J = C c₁*pderiv 0 X-C b₁*pderiv 1 X-C (a₁*c₁*κ*a₁)*uPoly-
      homogeneousComponent 1 P.jacobian := by
    change homogeneousComponent 1 (((q+rz)+rx).rawJacobian 1 κ τ P.jacobian) = _
    have he : (q+rz)+rx = (q+rx)+rz := by apply congrArg₂ DiskJetData.mk <;> exact add_right_comm _ _ _
    rw [he,rawJacobian_ignore_longitudinal hOrd hZord rfl rfl]
    exact planarQuadratic_rawJacobian_one a₁ b₁ c₁ (D a₁) (D b₁) (D c₁) κ τ θ X P.jacobian hx
  have hRhs : E P.jacobian = 0 := by
    have hb := congrArg CircularTargets.jacobian (circularTargets_map x y (RingHom.id K) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at hb
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id K)).jacobian = P.jacobian at hb
    rw [← hb]
    exact diskScalar_zero_of_map (-1) _
  have hJForm : E J = C b*pderiv 0 (E X)-C (b*σ)*pderiv 1 (B X) := by
    rw [hJ,E.map_sub,E.map_sub,E.map_sub]
    change diskFrequencyLinear (-1) (C c₁*pderiv 0 X)-diskFrequencyLinear (-1) (C b₁*pderiv 1 X)-
      diskFrequencyLinear (-1) (C (a₁*c₁*κ*a₁)*uPoly)-diskFrequencyLinear (-1) (homogeneousComponent 1 P.jacobian) = _
    simp only [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,diskFrequencyLinear_X,
      diskFrequencyLinear_pderiv,diskFrequencyBase_pderiv,diskFrequencyLinear_component,hc₁,hc₀,hb₁,hb₀,hAtom,
      show diskFrequencyLinear (-1) P.jacobian = 0 from hRhs,map_zero,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    rfl
  let f := constantBaseFrequencyOfScalar ∘ (fun j : ℕ => (((j:K)+1)⁻¹))
  let F := -J*C c₁
  have hD : pderiv 1 (E Y) = -C b*(C b*pderiv 0 (E X)-C (b*σ)*pderiv 1 (B X)) := by
    change pderiv 1 (diskFrequencyLinear (-1) (primitiveVWith f F+monomial (Finsupp.single 0 2) 0)) = _
    rw [monomial_zero,add_zero,← diskFrequencyLinear_pderiv,pderiv_primitiveVWith]
    · change diskFrequencyLinear (-1) (-J*C c₁) = _
      rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hc₁,hc₀,map_zero,mul_zero,zero_add,map_neg,
        show diskFrequencyLinear (-1) J = _ from hJForm]
      ring
    · intro d _
      let ι : K →+* constantBaseFrequencies K := constantBaseFrequencyOfScalar
      have hCast : ι ((d 1 : K)+1) = (d 1 : constantBaseFrequencies K)+1 := by rw [ι.map_add,map_natCast,ι.map_one]
      have hNe : ((d 1 : K)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d 1)
      change ((d 1 : constantBaseFrequencies K)+1)*ι (((d 1 : K)+1)⁻¹) = 1
      rw [← hCast,← ι.map_mul,mul_inv_cancel₀ hNe,ι.map_one]
  have hX : transverseCoefficient (E X) 2 0 = 0 := by
    rw [show E X = C (x.w^2*b^2*σ)*uPoly*vPoly from circularFrequencyQuadraticNormal_residue x y s k t]
    rw [mul_comm (C (x.w^2*b^2*σ)*uPoly),transverseCoefficient_v_zero]
  have h := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 1 0) hD
  simp only [neg_mul,transverseCoefficient_neg,transverseCoefficient_scalar,transverseCoefficient_sub,
    transverseCoefficient_pderiv_v,transverseCoefficient_pderiv_u,Nat.cast_one,Nat.cast_zero,zero_add,one_mul] at h
  rw [hX,mul_zero,mul_zero,zero_sub] at h
  change transverseCoefficient (E Y) 1 1 = _
  rw [h]
  ring

end

end GarrenBoozer.Generic
