import GarrenBoozer.Generic.LinearQuadraticCurlOne

/-! Coefficients of the exponent-one retained quadratic covariants.
Background coefficients stay symbolic and cancel in the cubic mixed curl. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def quadraticDiskForm (u₂ uv v₂ : K) : DiskPolynomial K :=
  C u₂*uPoly^2+C uv*uPoly*vPoly+C v₂*vPoly^2

theorem quadraticDiskForm_reconstruct {p : DiskPolynomial K} (hp : p.IsHomogeneous 2) :
    p = quadraticDiskForm (transverseCoefficient p 2 0) (transverseCoefficient p 1 1)
      (transverseCoefficient p 0 2) := by
  have h := homogeneousDisk_reconstruct hp
  rw [show Finset.range (2+1) = ({0,1,2} : Finset ℕ) by decide,
    Finset.sum_insert (by decide : 0 ∉ ({1,2} : Finset ℕ)),
    Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)),Finset.sum_singleton] at h
  conv_lhs => rw [h]
  simp only [quadraticDiskForm,Nat.sub_zero,Nat.sub_self,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul]
  ring

theorem quadraticDiskForm_transverseCoefficients (u₂ uv v₂ : K) :
    transverseCoefficient (quadraticDiskForm u₂ uv v₂) 2 0 = u₂ ∧
    transverseCoefficient (quadraticDiskForm u₂ uv v₂) 1 1 = uv ∧
    transverseCoefficient (quadraticDiskForm u₂ uv v₂) 0 2 = v₂ := by
  let u := Finsupp.single (0 : Fin 2) 2
  let m := Finsupp.single (0 : Fin 2) 1+Finsupp.single 1 1
  let v := Finsupp.single (1 : Fin 2) 2
  have hum : u ≠ m := by
    intro h
    have hh := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp [u,m] at hh
  have huv : u ≠ v := by
    intro h
    have hh := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp [u,v] at hh
  have hmv : m ≠ v := by
    intro h
    have hh := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    simp [m,v] at hh
  have hForm : quadraticDiskForm u₂ uv v₂ = monomial u u₂+monomial m uv+monomial v v₂ := by
    rw [quadraticDiskForm,uPoly,vPoly,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
      C_mul_X_eq_monomial,MvPolynomial.X,monomial_mul_monomial,mul_one] <;> rfl
  simp only [transverseCoefficient,Finsupp.single_zero,add_zero,zero_add]
  change (quadraticDiskForm u₂ uv v₂).coeff u = u₂ ∧ (quadraticDiskForm u₂ uv v₂).coeff m = uv ∧
    (quadraticDiskForm u₂ uv v₂).coeff v = v₂
  rw [hForm]
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_monomial,ite_true,ite_eq_right hum,
    ite_eq_right hum.symm,ite_eq_right huv,ite_eq_right huv.symm,ite_eq_right hmv,ite_eq_right hmv.symm,zero_add,add_zero]
  trivial

theorem circularFrequencyQuadraticCovariantTraceOne_closed
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    let zU := s*k*a^2/2
    let zV := -(s*k*b^2/2)
    let M := s*(t-2*a^2*w*k)
    let N := -b^2*M/2
    let XwU := -w^2*a^2*k+w*t
    let XwV := w^2*(2*a^2-b^2)*k-w*t
    let YwUV := -2*b^2*XwU
    let BX := diskFrequencyBase (circularFrequencyQuadraticNormal x y s k t)
    let BY := diskFrequencyBase (circularFrequencyQuadraticBinormal x y s k t)
    let xuu := transverseCoefficient BX 2 0
    let xuv := transverseCoefficient BX 1 1
    let xvv := transverseCoefficient BX 0 2
    let yuu := transverseCoefficient BY 2 0
    let yuv := transverseCoefficient BY 1 1
    let yvv := transverseCoefficient BY 0 2
    circularFrequencyQuadraticCovariantTraceOne x y s k t 0 =
      quadraticDiskForm (a*s*(XwU-3*k*xuu)+a*w*M-a*zU) (-2*s*a*k*xuv+2*s*b*k*yuu)
        (a*s*(XwV-k*xvv)+a*zV-2*w*a*M+s*b*k*yuv) ∧
    circularFrequencyQuadraticCovariantTraceOne x y s k t 1 =
      quadraticDiskForm (-s*a*k*xuv+s*b*k*yuu)
        (b*s*(YwUV+2*k*yuv)+4*w*b*N-w*a*M-2*s*a*k*xvv-2*a*zV) (3*s*b*k*yvv) := by
  intro a b w zU zV M N XwU XwV YwUV BX BY xuu xuv xvv yuu yuv yvv
  let X := circularFrequencyQuadraticNormal x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let L := diskFrequencyLinear (K:=K) 0
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  have hBX : BX = quadraticDiskForm xuu xuv xvv := quadraticDiskForm_reconstruct
    ((circularFrequencyQuadraticNormal_degree x y s k t).map (frequencyBaseHom (K:=K)))
  have hBY : BY = quadraticDiskForm yuu yuv yvv := quadraticDiskForm_reconstruct
    ((circularFrequencyQuadraticBinormal_degree x y s k t).map (frequencyBaseHom (K:=K)))
  have hX : L X = quadraticDiskForm XwU 0 XwV-C k*BX := by
    have hh := circularFrequencyQuadraticNormal_curvature_trace_zero x y s k t hs ha
    change diskFrequencyLinear 0 (C κ*X) = C XwU*uPoly^2+C XwV*vPoly^2 at hh
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,
      show frequencyBase κ = 1 from frequencyBase_input _ _ _ _,map_one,one_mul,
      show frequencyLinear 0 κ = k by simp [κ,frequencyLinear_input]] at hh
    change L X+C k*BX = _ at hh
    simp only [quadraticDiskForm,map_zero,zero_mul,add_zero]
    linear_combination hh
  have hY : L Y = quadraticDiskForm 0 YwUV 0+C k*BY := by
    have hh := circularFrequencyQuadraticBinormal_inverse_trace_zero x y s k t hs ha
    change diskFrequencyLinear 0 (C κInv*Y) = C YwUV*uPoly*vPoly at hh
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,
      show frequencyBase κInv = 1 from frequencyBase_input _ _ _ _,map_one,one_mul,
      show frequencyLinear 0 κInv = -k by simp [κInv,frequencyLinear_input],map_neg,neg_mul] at hh
    change L Y + -(C k*BY) = _ at hh
    simp only [quadraticDiskForm,map_zero,zero_mul,add_zero]
    linear_combination hh
  have hPD (i : Fin 2) : pderiv i (2 : DiskPolynomial K) = 0 := by rw [← map_ofNat C 2,pderiv_C]
  have hZ : (C (s*k*b^2/2) : DiskPolynomial K) = -C zV := by simp [zV]
  unfold circularFrequencyQuadraticCovariantTraceOne
  dsimp only
  change _ ∧ _
  constructor
  · change C (-w*a)*vPoly*pderiv 0 (C M*uPoly*vPoly)+C (-s*a*k)*uPoly*pderiv 0 BX+
      C (w*b)*uPoly*pderiv 0 (C N*vPoly^2)+C (s*b*k)*vPoly*pderiv 0 BY-
        C a*uPoly*pderiv 0 (C zU*uPoly^2-C (s*k*b^2/2)*vPoly^2)+
        C a*(C s*L X+(C zU*uPoly^2-C (s*k*b^2/2)*vPoly^2)+C w*(C M*uPoly^2-C M*vPoly^2)) = _
    rw [hX,hBX,hBY,hZ]
    simp only [quadraticDiskForm,uPoly,vPoly,pderiv_X,pderiv_C,pderiv_mul,pderiv_pow,pderiv_C_mul,
      map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,Pi.single_apply,ite_true,
      ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,hPD,sub_zero,zero_sub,C_0]
    ring
  · change C (-w*a)*vPoly*pderiv 1 (C M*uPoly*vPoly)+C (-s*a*k)*uPoly*pderiv 1 BX+
      C (w*b)*uPoly*pderiv 1 (C N*vPoly^2)+C (s*b*k)*vPoly*pderiv 1 BY-
        C a*uPoly*pderiv 1 (C zU*uPoly^2-C (s*k*b^2/2)*vPoly^2)+
        C b*(C s*L Y+C w*(C (2*N)*uPoly*vPoly)) = _
    rw [hY,hBX,hBY,hZ]
    simp only [quadraticDiskForm,uPoly,vPoly,pderiv_X,pderiv_C,pderiv_mul,pderiv_pow,pderiv_C_mul,
      map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,Pi.single_apply,ite_true,
      ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,hPD,sub_zero,zero_sub,C_0]
    ring

end

end GarrenBoozer.Generic
