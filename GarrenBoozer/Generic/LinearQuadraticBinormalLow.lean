import GarrenBoozer.Generic.LinearCurlLeibniz
import GarrenBoozer.Generic.LinearFirstRowLowTrace

/-! The Jacobian solve cancels the zeroth-frequency variation of the
leading ellipse factors once the quadratic offsets are rescaled by
curvature and inverse curvature. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 650000 in
theorem circularFrequencyQuadraticBinormal_inverse_trace_zero
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    diskFrequencyLinear 0 (C κInv*circularFrequencyQuadraticBinormal x y s k t) =
      C (-2*b^2*(-(w^2)*a^2*k+w*t))*uPoly*vPoly := by
  intro κInv a b w
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let ζ := baseFrequencyInput 0 (-(2*w*(1-a^4)*k+2*a^2*t)/s) (-1) (by decide)
  let a₁ := constantBaseFrequencyOfScalar a*κInv
  let c₁ := κ*constantBaseFrequencyOfScalar b
  let b₁ := ζ*c₁
  let D := constantBaseFrequencyAngle s
  let θ := AddMonoidAlgebra.map D (M := Fin 2 →₀ ℕ)
  let q := principalEllipse x s k t
  let X := circularFrequencyQuadraticNormal x y s k t
  let Z := circularFrequencyQuadraticTangent x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let rx := singleShapeTerm θ 0 X
  let rz := singleShapeTerm θ 2 Z
  let E := diskFrequencyLinear (K:=K) 0
  let J := homogeneousComponent 1 (((q+rz)+rx).rawJacobian 1 κ τ P.jacobian)
  let L := frequencyBaseHom (K:=K)
  have hm (u v : constantBaseFrequencies K) : frequencyBase (u*v) = frequencyBase u*frequencyBase v := L.map_mul u v
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input _ _ _ _
  have hκ₁ : frequencyLinear 0 κ = k := by simp [κ,frequencyLinear_input]
  have hInv₀ : frequencyBase κInv = 1 := frequencyBase_input _ _ _ _
  have hInv₁ : frequencyLinear 0 κInv = -k := by simp [κInv,frequencyLinear_input]
  have hζ₀ : frequencyBase ζ = 0 := frequencyBase_input _ _ _ _
  have hζ₁ : frequencyLinear 0 ζ = 0 := by simp [ζ,frequencyLinear_input]
  have hA₀ : frequencyBase a₁ = a := by simp [a₁,hm,hInv₀,frequencyBase_ofScalar]
  have hC₀ : frequencyBase c₁ = b := by simp [c₁,hm,hκ₀,frequencyBase_ofScalar]
  have hB₀ : frequencyBase b₁ = 0 := by simp [b₁,hm,hζ₀]
  have hA₁ : frequencyLinear 0 a₁ = -(a*k) := by
    simp only [a₁,frequencyLinear_mul,frequencyBase_ofScalar,frequencyLinear_ofScalar,hInv₀,hInv₁,mul_zero,add_zero,mul_neg]
  have hC₁ : frequencyLinear 0 c₁ = k*b := by
    simp only [c₁,frequencyLinear_mul,frequencyBase_ofScalar,frequencyLinear_ofScalar,hκ₀,hκ₁,mul_zero,zero_add]
    exact mul_comm b k
  have hB₁ : frequencyLinear 0 b₁ = 0 := by
    simp only [b₁,frequencyLinear_mul,hζ₁,hζ₀,zero_mul,mul_zero,add_zero]
  have hProd : frequencyLinear 0 (a₁*c₁*κ*a₁) = 0 := by
    simp only [frequencyLinear_mul,hm,hA₀,hC₀,hκ₀,hA₁,hC₁,hκ₁,mul_one]
    ring
  have hX := circularFrequencyQuadraticNormal_degree x y s k t
  have hZ := circularFrequencyQuadraticTangent_degree x y s k t
  have hY := circularFrequencyQuadraticBinormal_degree x y s k t
  have hrx := circularFrequency_single_order s 0 X hX
  have hrz := circularFrequency_single_order s 2 Z hZ
  have hq : q.VanishesBelow 1 := leadingPlanarEllipse_order _ _ _ _ _ _
  have hJ : J = C c₁*pderiv 0 X-C b₁*pderiv 1 X-C (a₁*c₁*κ*a₁)*uPoly-
      homogeneousComponent 1 P.jacobian := by
    change homogeneousComponent 1 (((q+rz)+rx).rawJacobian 1 κ τ P.jacobian) = _
    have he : (q+rz)+rx = (q+rx)+rz := by
      apply congrArg₂ DiskJetData.mk <;> exact add_right_comm _ _ _
    rw [he,rawJacobian_ignore_longitudinal (hq.add (hrx.mono (by decide))) hrz rfl rfl]
    exact planarQuadratic_rawJacobian_one a₁ b₁ c₁ (D a₁) (D b₁) (D c₁) κ τ θ X P.jacobian hX
  have hP : E P.jacobian = 0 := by
    have h := congrArg CircularTargets.jacobian (circularTargets_map x y (RingHom.id K) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at h
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id K)).jacobian = P.jacobian at h
    rw [← h]
    exact diskScalar_zero_of_map 0 _
  let Xw := C κ*X
  have hJ₁ : E J = C b*pderiv 0 (E Xw) := by
    have hCX : C c₁*pderiv 0 X = C (constantBaseFrequencyOfScalar b)*pderiv 0 Xw := by
      simp only [c₁,Xw,pderiv_C_mul,map_mul]
      ring
    have hMain : E (C (constantBaseFrequencyOfScalar b)*pderiv 0 Xw) = C b*pderiv 0 (E Xw) := by
      change diskFrequencyLinear 0 (C (constantBaseFrequencyOfScalar b)*pderiv 0 Xw) = _
      simp only [diskFrequencyLinear_mul,diskFrequencyLinear_const,diskFrequencyBase_C,frequencyBase_ofScalar,
        zero_mul,add_zero,diskFrequencyLinear_pderiv,E]
    have hMix : E (C b₁*pderiv 1 X) = 0 := by
      change diskFrequencyLinear 0 (C b₁*pderiv 1 X) = _
      simp only [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,hB₁,diskFrequencyBase_C,hB₀,
        map_zero,zero_mul,mul_zero,add_zero]
    have hLeading : E (C (a₁*c₁*κ*a₁)*uPoly) = 0 := by
      change diskFrequencyLinear 0 (C (a₁*c₁*κ*a₁)*uPoly) = _
      simp only [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,hProd,diskFrequencyLinear_X,
        map_zero,zero_mul,mul_zero,add_zero]
    have hRhs : E (homogeneousComponent 1 P.jacobian) = 0 := by
      rw [show E = diskFrequencyLinear (K:=K) 0 from rfl,diskFrequencyLinear_component,hP,map_zero]
    rw [hJ,hCX,E.map_sub,E.map_sub,E.map_sub,hMain,hMix,hLeading,hRhs,sub_zero,sub_zero,sub_zero]
  let invSucc := constantBaseFrequencyOfScalar ∘ (fun j : ℕ => (((j : K)+1)⁻¹))
  let input := -J*C c₁
  have hDY : pderiv 1 Y = input := by
    change pderiv 1 (primitiveVWith invSucc input+monomial (Finsupp.single 0 2) 0) = _
    rw [monomial_zero,add_zero,pderiv_primitiveVWith]
    intro d _
    let f : K →+* constantBaseFrequencies K := constantBaseFrequencyOfScalar
    have hc : f ((d 1 : K)+1) = (d 1 : constantBaseFrequencies K)+1 := by
      rw [f.map_add,map_natCast,f.map_one]
    have hNe : ((d 1 : K)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d 1)
    change ((d 1 : constantBaseFrequencies K)+1)*f (((d 1 : K)+1)⁻¹) = 1
    rw [← hc,← f.map_mul,mul_inv_cancel₀ hNe,f.map_one]
  have hComp : frequencyLinear 0 (κInv*c₁) = 0 := by
    rw [frequencyLinear_mul,hInv₀,hInv₁,hC₀,hC₁]
    ring
  have hComp₀ : frequencyBase (κInv*c₁) = b := by rw [hm,hInv₀,hC₀,one_mul]
  let Yw := C κInv*Y
  let A := -(w^2)*a^2*k+w*t
  let B := w^2*(2*a^2-b^2)*k-w*t
  let Ytarget : DiskPolynomial K := C (-2*b^2*A)*uPoly*vPoly
  have hDeriv : pderiv 1 (E Yw) = pderiv 1 Ytarget := by
    have hPoly : pderiv 1 Yw = -J*C (κInv*c₁) := by
      rw [show Yw = C κInv*Y from rfl,pderiv_C_mul,hDY]
      simp only [input,map_mul]
      ring
    rw [show E = diskFrequencyLinear (K:=K) 0 by rfl,← diskFrequencyLinear_pderiv,hPoly,
      diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hComp,hComp₀,map_zero,mul_zero,zero_add,
      map_neg (diskFrequencyLinear (K:=K) 0),show diskFrequencyLinear 0 J = _ from hJ₁]
    rw [show diskFrequencyLinear 0 Xw = C A*uPoly^2+C B*vPoly^2 from
      circularFrequencyQuadraticNormal_curvature_trace_zero x y s k t hs ha]
    simp only [Ytarget,pderiv_X,uPoly,vPoly,pderiv_mul,pderiv_pow,pderiv_C,map_add,map_mul,map_neg,map_pow,
      Pi.single_apply,ite_true,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,map_ofNat,Nat.cast_ofNat]
    have hPD : pderiv 1 (2 : DiskPolynomial K) = 0 := by rw [← map_ofNat C 2,pderiv_C]
    rw [hPD]
    ring
  have hYw : (E Yw).IsHomogeneous 2 := diskFrequencyLinear_homogeneous (hY.C_mul κInv) 0
  have hT : Ytarget.IsHomogeneous 2 :=
    ((isHomogeneous_X (R:=K) (0:Fin 2)).C_mul _).mul (isHomogeneous_X (R:=K) 1)
  have hUnit : ∀ j : ℕ, IsUnit ((j : K)+1) := fun j =>
    isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero j)
  have hPureY : Y.coeff (Finsupp.single 0 2) = 0 := by
    change (primitiveVWith invSucc input+monomial (Finsupp.single 0 2) 0).coeff (Finsupp.single 0 2) = _
    rw [monomial_zero,add_zero,primitiveVWith_coeff_pure_u]
  have hPureYw : (E Yw).coeff (Finsupp.single 0 2) = 0 := by
    change (diskFrequencyLinear 0 (C κInv*Y)).coeff (Finsupp.single 0 2) = _
    rw [coeff_diskFrequencyLinear,coeff_C_mul,hPureY,mul_zero]
    exact LinearDegreeLE.zero (-1) 0 (by decide)
  have hPureT : Ytarget.coeff (Finsupp.single 0 2) = 0 := by
    have he : Ytarget = monomial (Finsupp.single 0 1+Finsupp.single 1 1) (-2*b^2*A) := by
      rw [show Ytarget = C (-2*b^2*A)*uPoly*vPoly from rfl,uPoly,vPoly,C_mul_X_eq_monomial,
        MvPolynomial.X,monomial_mul_monomial,mul_one]
    rw [he,coeff_monomial]
    split_ifs with h
    · have hv := congrArg (fun r : Fin 2 →₀ ℕ => r 1) h
      simp [Finsupp.add_apply] at hv
    · rfl
  have hk := homogeneous_kernel_pderivV_of_units hUnit (hYw.sub hT)
    (p := E Yw-Ytarget) (by rw [map_sub,hDeriv,sub_self])
  rw [coeff_sub,hPureYw,hPureT,sub_zero,monomial_zero,sub_eq_zero] at hk
  exact hk

end

end GarrenBoozer.Generic
