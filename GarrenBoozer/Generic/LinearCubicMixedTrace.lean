import GarrenBoozer.Generic.LinearCubicCurlLow
import GarrenBoozer.Generic.LinearCubicMixedScalars
import GarrenBoozer.Generic.LinearTransverseCoefficients
import GarrenBoozer.Generic.LinearFirstRowLowEntries
import GarrenBoozer.Generic.LinearMinorLeading

/-! Exact mixed coefficient extraction for the degree-three Laurent trace. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem cubicDiskForm_coefficients (u₃ u₂v uv₂ v₃ : K) :
    transverseCoefficient (cubicDiskForm u₃ u₂v uv₂ v₃) 3 0 = u₃ ∧
    transverseCoefficient (cubicDiskForm u₃ u₂v uv₂ v₃) 2 1 = u₂v ∧
    transverseCoefficient (cubicDiskForm u₃ u₂v uv₂ v₃) 1 2 = uv₂ ∧
    transverseCoefficient (cubicDiskForm u₃ u₂v uv₂ v₃) 0 3 = v₃ := by
  let i₀ := Finsupp.single (0:Fin 2) 3
  let i₁ := Finsupp.single (0:Fin 2) 2+Finsupp.single 1 1
  let i₂ := Finsupp.single (0:Fin 2) 1+Finsupp.single 1 2
  let i₃ := Finsupp.single (1:Fin 2) 3
  have h01 : i₀ ≠ i₁ := by
    intro h; have he := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp [i₀,i₁] at he
  have h02 : i₀ ≠ i₂ := by
    intro h; have he := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp [i₀,i₂] at he
  have h03 : i₀ ≠ i₃ := by
    intro h; have he := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp [i₀,i₃] at he
  have h12 : i₁ ≠ i₂ := by
    intro h; have he := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp [i₁,i₂] at he
  have h13 : i₁ ≠ i₃ := by
    intro h; have he := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp [i₁,i₃] at he
  have h23 : i₂ ≠ i₃ := by
    intro h; have he := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp [i₂,i₃] at he
  have h₀ : C u₃*uPoly^3 = monomial i₀ u₃ := C_mul_X_pow_eq_monomial
  have h₁ : C u₂v*uPoly^2*vPoly = monomial i₁ u₂v := by
    rw [uPoly,vPoly,C_mul_X_pow_eq_monomial,X,monomial_mul_monomial,mul_one]
  have h₂ : C uv₂*uPoly*vPoly^2 = monomial i₂ uv₂ := by
    rw [uPoly,vPoly,C_mul_X_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,mul_one]
  have h₃ : C v₃*vPoly^3 = monomial i₃ v₃ := C_mul_X_pow_eq_monomial
  simp only [transverseCoefficient,Finsupp.single_zero,add_zero,zero_add]
  change (cubicDiskForm u₃ u₂v uv₂ v₃).coeff i₀ = u₃ ∧ (cubicDiskForm u₃ u₂v uv₂ v₃).coeff i₁ = u₂v ∧
    (cubicDiskForm u₃ u₂v uv₂ v₃).coeff i₂ = uv₂ ∧ (cubicDiskForm u₃ u₂v uv₂ v₃).coeff i₃ = v₃
  simp only [cubicDiskForm,h₀,h₁,h₂,h₃,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_monomial,ite_true,
    ite_eq_right h01,ite_eq_right h01.symm,ite_eq_right h02,ite_eq_right h02.symm,ite_eq_right h03,ite_eq_right h03.symm,
    ite_eq_right h12,ite_eq_right h12.symm,ite_eq_right h13,ite_eq_right h13.symm,ite_eq_right h23,ite_eq_right h23.symm,
    zero_add,add_zero]
  trivial

private theorem quadratic_cross_x (A B s xuu xuv xvv : K) :
    let f : DiskPolynomial K := C s*(C A*uPoly^2-C B*vPoly^2)
    let g := quadraticDiskForm xuu xuv xvv
    pderiv 0 f*pderiv 1 g-pderiv 1 f*pderiv 0 g =
      quadraticDiskForm (2*s*A*xuv) (4*s*(A*xvv+B*xuu)) (2*s*B*xuv) := by
  intro f g
  simp only [f,g,quadraticDiskForm,uPoly,vPoly,pderiv_X,pderiv_C,pderiv_mul,pderiv_pow,map_add,map_sub,map_mul,map_ofNat,
    Pi.single_apply,ite_true,ite_eq_right (show (0:Fin 2) ≠ 1 by decide),ite_eq_right (show (1:Fin 2) ≠ 0 by decide),
    zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,Nat.reduceSub,sub_zero,zero_sub]
  ring

private theorem quadratic_cross_y (Q s yuu yuv yvv : K) :
    let f : DiskPolynomial K := C s*(C Q*uPoly*vPoly)
    let g := quadraticDiskForm yuu yuv yvv
    pderiv 0 f*pderiv 1 g-pderiv 1 f*pderiv 0 g =
      quadraticDiskForm (-2*s*Q*yuu) 0 (2*s*Q*yvv) := by
  intro f g
  simp only [f,g,quadraticDiskForm,uPoly,vPoly,pderiv_X,pderiv_C,pderiv_mul,pderiv_pow,map_add,map_sub,map_mul,map_neg,
    map_ofNat,Pi.single_apply,ite_true,ite_eq_right (show (0:Fin 2) ≠ 1 by decide),ite_eq_right (show (1:Fin 2) ≠ 0 by decide),
    zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,Nat.reduceSub,sub_zero,zero_sub,C_0]
  ring

private theorem planar_Jacobian_quadratic_form (A B Q xuu xuv xvv yuu yuv yvv : K) :
    let X₂ := quadraticDiskForm A 0 (-B)
    let Y₂ := quadraticDiskForm 0 Q 0
    let BX := quadraticDiskForm xuu xuv xvv
    let BY := quadraticDiskForm yuu yuv yvv
    pderiv 0 BX*pderiv 1 Y₂+pderiv 0 X₂*pderiv 1 BY-
      (pderiv 0 BY*pderiv 1 X₂+pderiv 0 Y₂*pderiv 1 BX) =
        quadraticDiskForm (2*A*yuv+2*Q*xuu) (4*A*yvv+4*B*yuu) (2*B*yuv-2*Q*xvv) := by
  intro X₂ Y₂ BX BY
  simp only [X₂,Y₂,BX,BY,quadraticDiskForm,map_add,map_mul,map_neg,map_sub,map_ofNat,C_0,pderiv_mul,pderiv_pow,pderiv_C,
    pderiv_X,uPoly,vPoly,Pi.single_apply,ite_true,ite_eq_right (show (0:Fin 2) ≠ 1 by decide),
    ite_eq_right (show (1:Fin 2) ≠ 0 by decide),zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,Nat.reduceSub]
  ring

private theorem planar_Jacobian_u₂ (A B Q xuu xuv xvv yuu yuv yvv : K) :
    let X₂ := quadraticDiskForm A 0 (-B)
    let Y₂ := quadraticDiskForm 0 Q 0
    let BX := quadraticDiskForm xuu xuv xvv
    let BY := quadraticDiskForm yuu yuv yvv
    transverseCoefficient (pderiv 0 BX*pderiv 1 Y₂+pderiv 0 X₂*pderiv 1 BY-
      (pderiv 0 BY*pderiv 1 X₂+pderiv 0 Y₂*pderiv 1 BX)) 2 0 = 2*A*yuv+2*Q*xuu := by
  have h := planar_Jacobian_quadratic_form A B Q xuu xuv xvv yuu yuv yvv
  dsimp only at h ⊢
  rw [h,(quadraticDiskForm_transverseCoefficients _ _ _).1]

theorem circularFrequencyCubicCurl_mixed_trace_shape
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    let A := s^2*k*a^2/2
    let B := s^2*k*b^2/2
    let z := circularFrequencyCubicTangent x y s k t
    let X := circularFrequencyCubicNormal x y s k t
    let Y := circularFrequencyCubicBinormal x y s k t
    let Z₃ := transverseCoefficient (diskFrequencyLinear 3 z) 1 2
    let X₂₁ := transverseCoefficient (diskFrequencyLinear 3 X) 2 1
    let X₀₃ := transverseCoefficient (diskFrequencyLinear 3 X) 0 3
    let Y₁₂ := transverseCoefficient (diskFrequencyLinear 3 Y) 1 2
    let X₁₂ := transverseCoefficient (diskFrequencyLinear 2 X) 1 2
    let Y₂₁ := transverseCoefficient (diskFrequencyLinear 2 Y) 2 1
    let BX := diskFrequencyBase (circularFrequencyQuadraticNormal x y s k t)
    let xuu := transverseCoefficient BX 2 0
    let xvv := transverseCoefficient BX 0 2
    frequencyLinear 3 (transverseCoefficient (circularFrequencyCubicCurl x y s k t) 1 1) =
      6*w*a*X₂₁+6*w*b*Y₁₂-6*w*a*X₀₃-4*a*Z₃+2*s*(b*Y₂₁-a*X₁₂+2*(A*xvv+B*xuu)) := by
  intro a b w A B z X Y Z₃ X₂₁ X₀₃ Y₁₂ X₁₂ Y₂₁ BX xuu xvv
  let q := circularFrequencyQuadraticCompleted x y s k t
  let BY := homogeneousComponent 2 (diskFrequencyBase (q.shape 1))
  let xuv := transverseCoefficient BX 1 1
  let yuu := transverseCoefficient BY 2 0
  let yuv := transverseCoefficient BY 1 1
  let yvv := transverseCoefficient BY 0 2
  let U₂ := C s*(C A*uPoly^2-C B*vPoly^2)
  let V₂ := C s*(C (-s^2*k)*uPoly*vPoly)
  have hBX : BX = quadraticDiskForm xuu xuv xvv := quadraticDiskForm_reconstruct
    ((circularFrequencyQuadraticNormal_degree x y s k t).map (frequencyBaseHom (K:=K)))
  have hBY : BY = quadraticDiskForm yuu yuv yvv := quadraticDiskForm_reconstruct (homogeneousComponent_isHomogeneous _ _)
  have hCrossX : pderiv 0 U₂*pderiv 1 BX-pderiv 1 U₂*pderiv 0 BX =
      quadraticDiskForm (2*s*A*xuv) (4*s*(A*xvv+B*xuu)) (2*s*B*xuv) := by
    rw [hBX]
    exact quadratic_cross_x A B s xuu xuv xvv
  have hCrossY : pderiv 0 V₂*pderiv 1 BY-pderiv 1 V₂*pderiv 0 BY =
      quadraticDiskForm (-2*s*(-s^2*k)*yuu) 0 (2*s*(-s^2*k)*yvv) := by
    rw [hBY]
    exact quadratic_cross_y (-s^2*k) s yuu yuv yvv
  have hr := circularFrequencyCubicCurl_trace_three_of_shape x y s k t hs ha
  change diskFrequencyLinear 3 (circularFrequencyCubicCurl x y s k t) =
    C (w*a)*pderiv 0 (diskFrequencyLinear 3 X)+C (w*b)*pderiv 1 (diskFrequencyLinear 3 Y)-
    C a*pderiv 1 (diskFrequencyLinear 3 z)-
    C a*pderiv 1 (C s*diskFrequencyLinear 2 X+diskFrequencyLinear 3 z+C w*frequencyDiskRotation (diskFrequencyLinear 3 X))+
    C b*pderiv 0 (C s*diskFrequencyLinear 2 Y+C w*frequencyDiskRotation (diskFrequencyLinear 3 Y))+
    (pderiv 0 U₂*pderiv 1 (homogeneousComponent 2 (diskFrequencyBase (q.shape 0)))-
      pderiv 1 U₂*pderiv 0 (homogeneousComponent 2 (diskFrequencyBase (q.shape 0))))+
    (pderiv 0 V₂*pderiv 1 BY-pderiv 1 V₂*pderiv 0 BY) at hr
  rw [show homogeneousComponent 2 (diskFrequencyBase (q.shape 0)) = BX from
      (circularFrequencyQuadraticCompleted_base_shape_two x y s k t).1,hCrossX,hCrossY] at hr
  have he := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 1 1) hr
  simp only [transverseCoefficient_add,transverseCoefficient_sub,transverseCoefficient_scalar,
    transverseCoefficient_pderiv_u,transverseCoefficient_pderiv_v,transverseCoefficient_rotation_12,
    transverseCoefficient_rotation_21,(quadraticDiskForm_transverseCoefficients _ _ _).2.1] at he
  norm_num at he
  rw [transverseCoefficient_rotation_12,transverseCoefficient_rotation_21] at he
  have hY₀ : transverseCoefficient (diskFrequencyLinear 3 Y) 3 0 = 0 := by
    have hh := circularFrequencyCubicBinormal_trace_three_exact x y s k t hs ha (by norm_num) (by norm_num)
    have hy : diskFrequencyLinear 3 Y =
        cubicDiskForm 0 0 (-(x.eta⁻¹)^2*(circularCubicNormalThreeScalars x y s k t).1) 0 := by
      simpa only [cubicDiskForm,map_zero,zero_mul,zero_add,add_zero] using hh
    rw [hy,(cubicDiskForm_coefficients _ _ _ _).1]
  rw [hY₀] at he
  have hL : transverseCoefficient (diskFrequencyLinear 3 (circularFrequencyCubicCurl x y s k t)) 1 1 =
      frequencyLinear 3 (transverseCoefficient (circularFrequencyCubicCurl x y s k t) 1 1) := by
    rw [transverseCoefficient,transverseCoefficient,coeff_diskFrequencyLinear]
  rw [← hL,he]
  dsimp only [Z₃,X₂₁,X₀₃,Y₁₂,X₁₂,Y₂₁]
  ring

set_option maxHeartbeats 800000 in
theorem circularFrequencyCubicCurl_mixed_trace_three_exact
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    frequencyLinear 3 (transverseCoefficient (circularFrequencyCubicCurl x y s k t) 1 1) =
      s^3*(2*(54*x.eta^8*x.w^2-42*x.eta^4*x.w^2-11*x.eta^4-3*x.w^2+3)/(3*x.eta^4)*k-
        x.w*(47*x.eta^8-56*x.eta^4+12)/(3*x.eta^6)*t) := by
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let zU := s*k*a^2/2
  let zV := -(s*k*b^2/2)
  let A := s^2*k*a^2/2
  let B := s^2*k*b^2/2
  let Q := -s^2*k
  let M := s*(t-2*a^2*w*k)
  let N := -b^2*M/2
  let h := frequencyLinear 1 (circularFrequencyQuadraticFree x y s k t)
  let XwU := -w^2*a^2*k+w*t
  let XwV := w^2*(2*a^2-b^2)*k-w*t
  let YwUV := -2*b^2*XwU
  let z := circularFrequencyCubicTangent x y s k t
  let X := circularFrequencyCubicNormal x y s k t
  let Y := circularFrequencyCubicBinormal x y s k t
  let X₂ := C A*uPoly^2-C B*vPoly^2
  let Y₂ := C Q*uPoly*vPoly
  let q := circularFrequencyQuadraticCompleted x y s k t
  let BX := diskFrequencyBase (circularFrequencyQuadraticNormal x y s k t)
  let BY := homogeneousComponent 2 (diskFrequencyBase (q.shape 1))
  let xuu := transverseCoefficient BX 2 0
  let xuv := transverseCoefficient BX 1 1
  let xvv := transverseCoefficient BX 0 2
  let yuu := transverseCoefficient BY 2 0
  let yuv := transverseCoefficient BY 1 1
  let yvv := transverseCoefficient BY 0 2
  let Au := a*s*(XwU-3*k*xuu)+a*w*M-a*zU+2*w*b*h
  let Av := a*s*(XwV-k*xvv)+a*zV-2*w*a*M+s*b*k*yuv
  let Cu := b*s*(YwUV+2*k*yuv)+4*w*b*N-2*w*b*h-w*a*M-2*s*a*k*xvv-2*a*zV
  let Z30 := -Au/3
  let Z12 := -(Av+Cu)/3
  let Z21 := -(a*s*M-4*w*a*A-2*w*a*B+3*w*b*Q+b*s*h)/3
  let Z03 := -(b*s*N-w*b*Q+2*w*a*B)/3
  let X30 := w*b*(w*Q+s*h)+s*Z30+w*Z21
  let X12 := -w*a*(s*M-2*w*(A+B))+w*b*(s*N-w*Q)+s*Z12+w*(3*Z03-2*Z21)
  let Y21 := -b*(3*b*X30+2*A*yuv+2*Q*xuu)
  have h2 : (2:K) ≠ 0 := by norm_num
  have h3 : (3:K) ≠ 0 := by norm_num
  have h6 : (6:K) ≠ 0 := by norm_num
  obtain ⟨hBX,hBY⟩ := circularFrequencyQuadraticCompleted_base_shape_two x y s k t
  have hBYuv : yuv = transverseCoefficient (diskFrequencyBase (circularFrequencyQuadraticBinormal x y s k t)) 1 1 := by
    change transverseCoefficient (homogeneousComponent 2 (diskFrequencyBase (q.shape 1))) 1 1 = _
    rw [hBY,transverseCoefficient_add]
    have hz := (quadraticDiskForm_transverseCoefficients (frequencyBase (circularFrequencyQuadraticFree x y s k t)) 0 0).2.1
    simp only [quadraticDiskForm,map_zero,zero_mul,add_zero] at hz
    rw [hz,add_zero]
  have hZ₁₃₀ : transverseCoefficient (diskFrequencyLinear 1 z) 3 0 = Z30 := by
    have hh := circularFrequencyCubicTangent_trace_one_closed x y s k t hs ha
    dsimp only at hh
    rw [hh,(cubicDiskForm_coefficients _ _ _ _).1] <;> rfl
  have hZ₁₁₂ : transverseCoefficient (diskFrequencyLinear 1 z) 1 2 = Z12 := by
    have hh := circularFrequencyCubicTangent_trace_one_closed x y s k t hs ha
    dsimp only at hh
    rw [hh,(cubicDiskForm_coefficients _ _ _ _).2.2.1]
    change _ = Z12
    rw [show Z12 = -(Av+Cu)/3 from rfl]
    simp only [Av,Cu,hBYuv]
    ring
  have hZsc : circularCubicTangentTwoScalars x y s k t = (Z21,Z03) := by
    apply Prod.ext
    · simp only [circularCubicTangentTwoScalars,Z21,A,B,Q,M,N,a,b,w,h]
      ring
    · simp only [circularCubicTangentTwoScalars,Z03,A,B,Q,M,N,a,b,w,h]
      ring
  have hZ₂ : diskFrequencyLinear 2 z = cubicDiskForm 0 Z21 0 Z03 := by
    have hh := circularFrequencyCubicTangent_trace_two_exact x y s k t hs ha h2
    dsimp only at hh
    rw [hZsc] at hh
    simpa only [cubicDiskForm,map_zero,zero_mul,zero_add,add_zero] using hh
  have hXsc : circularCubicNormalThreeScalars x y s k t = (s*Z21,s*Z03) := by
    apply Prod.ext
    · simp only [circularCubicNormalThreeScalars,hZsc,a,b,w]
      field_simp [h2,h6]
      ring
    · simp only [circularCubicNormalThreeScalars,hZsc,a,b,w]
      field_simp [ha,h2] <;> ring
  have hX₃ : diskFrequencyLinear 3 X = cubicDiskForm 0 (s*Z21) 0 (s*Z03) := by
    have hh := circularFrequencyCubicNormal_trace_three_exact x y s k t hs ha h2 h3
    dsimp only at hh
    rw [hXsc] at hh
    simpa only [cubicDiskForm,map_zero,zero_mul,zero_add,add_zero] using hh
  have hY₃ : diskFrequencyLinear 3 Y = cubicDiskForm 0 0 (-b^2*(s*Z21)) 0 := by
    have hh := circularFrequencyCubicBinormal_trace_three_exact x y s k t hs ha h2 h3
    rw [hXsc] at hh
    simpa only [cubicDiskForm,b,map_zero,zero_mul,zero_add,add_zero] using hh
  have hZ₃ : diskFrequencyLinear 3 z = cubicDiskForm (-s^3*k*a^3/6) 0 (s^3*k*b/2) 0 := by
    simpa only [z,a,b,cubicDiskForm,map_zero,zero_mul,zero_add,add_zero,ite_true] using
      circularFrequencyCubicTangent_trace x y s k t 3 (by decide) hs ha h2 h3
  have hMetric : diskFrequencyLinear 2 X =
      cubicDiskForm (w*b*(w*Q+s*h)) 0 (-w*a*(s*M-2*w*(A+B))+w*b*(s*N-w*Q)) 0+
        (C s*diskFrequencyLinear 1 z+C w*frequencyDiskRotation (diskFrequencyLinear 2 z)) := by
    rw [circularFrequencyCubicNormal_trace_two_metric x y s k t hs ha]
    change C (-w*a)*vPoly*(C (s*M-2*w*(A+B))*uPoly*vPoly)+
      C (w*b)*uPoly*(C (w*Q+s*h)*uPoly^2+C (s*N-w*Q)*vPoly^2)+
      (C s*diskFrequencyLinear 1 z+C w*frequencyDiskRotation (diskFrequencyLinear 2 z)) = _
    simp only [cubicDiskForm,map_add,map_sub,map_mul,map_neg,map_ofNat,map_zero,zero_mul,zero_add,add_zero]
    ring
  have hX30 : transverseCoefficient (diskFrequencyLinear 2 X) 3 0 = X30 := by
    rw [hMetric,transverseCoefficient_add,transverseCoefficient_add,transverseCoefficient_scalar,
      transverseCoefficient_scalar,transverseCoefficient_rotation_30,hZ₁₃₀,hZ₂,(cubicDiskForm_coefficients _ _ _ _).1,
      (cubicDiskForm_coefficients _ _ _ _).2.1]
    dsimp only [X30]
    ring
  have hX12 : transverseCoefficient (diskFrequencyLinear 2 X) 1 2 = X12 := by
    rw [hMetric,transverseCoefficient_add,transverseCoefficient_add,transverseCoefficient_scalar,
      transverseCoefficient_scalar,transverseCoefficient_rotation_12,hZ₁₁₂,hZ₂,(cubicDiskForm_coefficients _ _ _ _).2.2.1,
      (cubicDiskForm_coefficients _ _ _ _).2.2.2,(cubicDiskForm_coefficients _ _ _ _).2.1]
    dsimp only [X12]
    ring
  have hY21 : transverseCoefficient (diskFrequencyLinear 2 Y) 2 1 = Y21 := by
    have hBXh : BX.IsHomogeneous 2 := (circularFrequencyQuadraticNormal_degree x y s k t).map (frequencyBaseHom (K:=K))
    have hBYh : BY.IsHomogeneous 2 := homogeneousComponent_isHomogeneous _ _
    have hCross : transverseCoefficient (pderiv 0 BX*pderiv 1 Y₂+pderiv 0 X₂*pderiv 1 BY-
        (pderiv 0 BY*pderiv 1 X₂+pderiv 0 Y₂*pderiv 1 BX)) 2 0 = 2*A*yuv+2*Q*xuu := by
      rw [quadraticDiskForm_reconstruct hBXh,quadraticDiskForm_reconstruct hBYh]
      have hh := planar_Jacobian_u₂ A B Q xuu xuv xvv yuu yuv yvv
      simpa only [quadraticDiskForm,X₂,Y₂,map_neg,map_zero,zero_mul,add_zero,zero_add,sub_eq_add_neg,neg_mul] using hh
    have hJ := circularFrequencyCubicBinormal_trace_two_jacobian x y s k t hs ha
    change pderiv 1 (diskFrequencyLinear 2 Y) = -C b*(C b*pderiv 0 (diskFrequencyLinear 2 X)+
        pderiv 0 (homogeneousComponent 2 (diskFrequencyBase (q.shape 0)))*pderiv 1 Y₂+
        pderiv 0 X₂*pderiv 1 BY-(pderiv 0 BY*pderiv 1 X₂+
          pderiv 0 Y₂*pderiv 1 (homogeneousComponent 2 (diskFrequencyBase (q.shape 0))))) at hJ
    rw [hBX,add_assoc,add_sub_assoc] at hJ
    have hv : transverseCoefficient (pderiv 1 (diskFrequencyLinear 2 Y)) 2 0 =
        transverseCoefficient (diskFrequencyLinear 2 Y) 2 1 := by
      rw [transverseCoefficient_pderiv_v]
      norm_num
    rw [← hv,hJ,neg_mul,transverseCoefficient_neg,transverseCoefficient_scalar,transverseCoefficient_add,
      transverseCoefficient_scalar,transverseCoefficient_pderiv_u,hCross]
    norm_num
    rw [hX30]
    dsimp only [Y21]
    ring
  rw [circularFrequencyCubicCurl_mixed_trace_shape x y s k t hs ha,hZ₃,hX₃,hY₃,hX12,hY21,
    (cubicDiskForm_coefficients _ _ _ _).2.2.1,(cubicDiskForm_coefficients _ _ _ _).2.1,
    (cubicDiskForm_coefficients _ _ _ _).2.2.2,(cubicDiskForm_coefficients _ _ _ _).2.2.1]
  dsimp only [X12,Y21,X30,Z30,Z12,Z21,Z03,Au,Av,Cu,h]
  rw [circularFrequencyQuadraticFree_trace_one_exact x y s k t hs ha hw]
  have hc := cubicMixedTrace_scalarCombination a w s k t xuu xvv yuv ha hw
  dsimp only at hc
  convert hc using 1 <;> dsimp only [a,b,w,A,B,Q,M,N,zU,zV,XwU,XwV,YwUV] <;> ring

theorem circularLinearFrequencyDifferentialRow_top_exact
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    (circularLinearFrequencyRows x y s k t 1).coeff 4 =
      s^4*((42*x.eta^8*x.w^2-39*x.eta^4*x.w^2-10*x.eta^4-3*x.w^2+3)/(3*x.eta^4*x.w)*k-
        2*(x.eta^4-1)*(10*x.eta^4-3)/(3*x.eta^6)*t) :=
  circularLinearFrequencyDifferentialRow_top_of_cubic_mixed_trace x y s k t hs ha hw
    (circularFrequencyCubicCurl_mixed_trace_three_exact x y s k t hs ha hw)

theorem circularSignedLinearMinor_differential_top_exact (x : CircularParameters K) (y : CircularCompletion K)
    (s : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    (circularSignedLinearMinor x y s 1).coeff 6 = s^6*(16*x.w*(x.eta^4-1)^2*(1+x.eta^4)/x.eta^7) := by
  let K₁ := circularLinearFrequencyRows x y s 1 0
  let S₁ := circularLinearFrequencyRows x y s 0 1
  have hK₀ : LaurentRange (-1) 2 (K₁ 0) := circularLinearFrequencyRows_range x y s 1 0 hs ha 0
  have hS₀ : LaurentRange (-1) 2 (S₁ 0) := circularLinearFrequencyRows_range x y s 0 1 hs ha 0
  have hK₁ : LaurentRange (-1) 4 (K₁ 1) := circularLinearFrequencyRows_range x y s 1 0 hs ha 1
  have hS₁ : LaurentRange (-1) 4 (S₁ 1) := circularLinearFrequencyRows_range x y s 0 1 hs ha 1
  change (S₁ 0*K₁ 1-K₁ 0*S₁ 1).coeff (2+4) = _
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hS₀.top_mul hK₁,hK₀.top_mul hS₁]
  change (circularLinearFrequencyRows x y s 0 1 0).coeff 2*(circularLinearFrequencyRows x y s 1 0 1).coeff 4-
    (circularLinearFrequencyRows x y s 1 0 0).coeff 2*(circularLinearFrequencyRows x y s 0 1 1).coeff 4 = _
  rw [circularLinearFrequencyFirstRow_top_exact x y s 0 1 hs ha hw,
    circularLinearFrequencyFirstRow_top_exact x y s 1 0 hs ha hw,
    circularLinearFrequencyDifferentialRow_top_exact x y s 0 1 hs ha hw,
    circularLinearFrequencyDifferentialRow_top_exact x y s 1 0 hs ha hw]
  have h3 : (3 : K) ≠ 0 := by norm_num
  field_simp [ha,hw,h3]
  ring

set_option maxHeartbeats 750000 in
theorem circularFrequencyCubicCurl_v₂_trace_three (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    frequencyLinear 3 (transverseCoefficient (circularFrequencyCubicCurl x y s k t) 0 2) =
      (s^3*(x.eta⁻¹)^4/3)*circularQuadraticFreeWeightedTraceZero x y s k t := by
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let A := s^2*k*a^2/2
  let B := s^2*k*b^2/2
  let Q := -s^2*k
  let M := s*(t-2*a^2*w*k)
  let N := -b^2*M/2
  let z := circularFrequencyCubicTangent x y s k t
  let X := circularFrequencyCubicNormal x y s k t
  let Y := circularFrequencyCubicBinormal x y s k t
  let q := circularFrequencyQuadraticCompleted x y s k t
  let h := circularFrequencyQuadraticFree x y s k t
  let H₀ := frequencyBase h
  let H₁ := frequencyLinear 1 h
  let H := frequencyLinear 0 h
  let BX := diskFrequencyBase (circularFrequencyQuadraticNormal x y s k t)
  let BY := homogeneousComponent 2 (diskFrequencyBase (q.shape 1))
  let xuu := transverseCoefficient BX 2 0
  let xuv := transverseCoefficient BX 1 1
  let xvv := transverseCoefficient BX 0 2
  let yuv := transverseCoefficient BY 1 1
  let yvv := transverseCoefficient BY 0 2
  let U₂ := C s*(C A*uPoly^2-C B*vPoly^2)
  let V₂ := C s*(C Q*uPoly*vPoly)
  let X₂ := C A*uPoly^2-C B*vPoly^2
  let Y₂ := C Q*uPoly*vPoly
  have h2 : (2:K) ≠ 0 := by norm_num
  have h3 : (3:K) ≠ 0 := by norm_num
  have haB : a*b = 1 := mul_inv_cancel₀ ha
  obtain ⟨hBX,hBY⟩ := circularFrequencyQuadraticCompleted_base_shape_two x y s k t
  have hYpart : transverseCoefficient (diskFrequencyBase (circularFrequencyQuadraticBinormal x y s k t)) 2 0 = 0 := by
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let θ := AddMonoidAlgebra.map (constantBaseFrequencyAngle s) (M := Fin 2 →₀ ℕ)
    let qp := (principalEllipse x s k t+singleShapeTerm θ 2 (circularFrequencyQuadraticTangent x y s k t))+
      singleShapeTerm θ 0 (circularFrequencyQuadraticNormal x y s k t)
    let c := κ*constantBaseFrequencyOfScalar b
    let F := -homogeneousComponent 1 (qp.rawJacobian 1 κ τ P.jacobian)*C c
    let f := constantBaseFrequencyOfScalar ∘ (fun j : ℕ => (((j:K)+1)⁻¹))
    simp only [transverseCoefficient,Finsupp.single_zero,add_zero,coeff_diskFrequencyBase]
    change frequencyBase ((primitiveVWith f F+monomial (Finsupp.single 0 2) 0).coeff (Finsupp.single 0 2)) = 0
    rw [monomial_zero,add_zero,primitiveVWith_coeff_pure_u]
    exact (frequencyBaseHom (K:=K)).map_zero
  have hBYuu : transverseCoefficient BY 2 0 = H₀ := by
    change transverseCoefficient (homogeneousComponent 2 (diskFrequencyBase (q.shape 1))) 2 0 = _
    rw [hBY,transverseCoefficient_add,hYpart,zero_add]
    have hh := (quadraticDiskForm_transverseCoefficients H₀ 0 0).1
    simpa only [quadraticDiskForm,map_zero,zero_mul,add_zero] using hh
  have hBYvv : yvv = transverseCoefficient (diskFrequencyBase (circularFrequencyQuadraticBinormal x y s k t)) 0 2 := by
    change transverseCoefficient (homogeneousComponent 2 (diskFrequencyBase (q.shape 1))) 0 2 = _
    rw [hBY,transverseCoefficient_add]
    have hh := (quadraticDiskForm_transverseCoefficients H₀ 0 0).2.2
    simp only [quadraticDiskForm,map_zero,zero_mul,add_zero] at hh
    rw [hh,add_zero]
  have hQuadX : BX = quadraticDiskForm xuu xuv xvv := quadraticDiskForm_reconstruct
    ((circularFrequencyQuadraticNormal_degree x y s k t).map (frequencyBaseHom (K:=K)))
  have hQuadY : BY = quadraticDiskForm H₀ yuv yvv := by
    have hh := quadraticDiskForm_reconstruct (p:=BY) (homogeneousComponent_isHomogeneous _ _)
    rwa [hBYuu] at hh
  have hz03 : transverseCoefficient (diskFrequencyLinear 1 z) 0 3 = -s*b*k*yvv := by
    have hh := circularFrequencyCubicTangent_trace_one_closed x y s k t hs ha
    dsimp only at hh
    rw [hh,(cubicDiskForm_coefficients _ _ _ _).2.2.2,hBYvv]
  have hz21 : transverseCoefficient (diskFrequencyLinear 1 z) 2 1 =
      s*a*k*xuv-(2*s*b*k*H₀+b*s*H)/3 := by
    have hh := circularFrequencyCubicTangent_trace_one_closed x y s k t hs ha
    dsimp only at hh
    rw [hh,(cubicDiskForm_coefficients _ _ _ _).2.1,hYpart]
    simp only [a,b,xuv,BX,H₀,H,h,mul_zero,zero_add,add_zero]
    ring
  have hZ₂ : diskFrequencyLinear 2 z =
      cubicDiskForm 0 (circularCubicTangentTwoScalars x y s k t).1 0 (circularCubicTangentTwoScalars x y s k t).2 := by
    simpa only [cubicDiskForm,map_zero,zero_mul,zero_add,add_zero,z] using
      circularFrequencyCubicTangent_trace_two_exact x y s k t hs ha h2
  have hZ₃ : diskFrequencyLinear 3 z = cubicDiskForm (-s^3*k*a^3/6) 0 (s^3*k*b/2) 0 := by
    simpa only [z,a,b,cubicDiskForm,map_zero,zero_mul,zero_add,add_zero,ite_true] using
      circularFrequencyCubicTangent_trace x y s k t 3 (by decide) hs ha h2 h3
  have hX₃ : diskFrequencyLinear 3 X =
      cubicDiskForm 0 (circularCubicNormalThreeScalars x y s k t).1 0 (circularCubicNormalThreeScalars x y s k t).2 := by
    simpa only [cubicDiskForm,map_zero,zero_mul,zero_add,add_zero,X] using
      circularFrequencyCubicNormal_trace_three_exact x y s k t hs ha h2 h3
  have hY₃ : diskFrequencyLinear 3 Y =
      cubicDiskForm 0 0 (-(x.eta⁻¹)^2*(circularCubicNormalThreeScalars x y s k t).1) 0 := by
    simpa only [cubicDiskForm,map_zero,zero_mul,zero_add,add_zero,Y] using
      circularFrequencyCubicBinormal_trace_three_exact x y s k t hs ha h2 h3
  have hMetric : diskFrequencyLinear 2 X =
      cubicDiskForm (w*b*(w*Q+s*H₁)) 0 (-w*a*(s*M-2*w*(A+B))+w*b*(s*N-w*Q)) 0+
        (C s*diskFrequencyLinear 1 z+C w*frequencyDiskRotation (diskFrequencyLinear 2 z)) := by
    rw [circularFrequencyCubicNormal_trace_two_metric x y s k t hs ha]
    change C (-w*a)*vPoly*(C (s*M-2*w*(A+B))*uPoly*vPoly)+
      C (w*b)*uPoly*(C (w*Q+s*H₁)*uPoly^2+C (s*N-w*Q)*vPoly^2)+
      (C s*diskFrequencyLinear 1 z+C w*frequencyDiskRotation (diskFrequencyLinear 2 z)) = _
    simp only [cubicDiskForm,map_add,map_sub,map_mul,map_neg,map_ofNat,map_zero,zero_mul,zero_add,add_zero]
    ring
  have hX03 : transverseCoefficient (diskFrequencyLinear 2 X) 0 3 = -s^2*b*k*yvv := by
    rw [hMetric,transverseCoefficient_add,transverseCoefficient_add,transverseCoefficient_scalar,transverseCoefficient_scalar,
      transverseCoefficient_rotation_03,hz03,hZ₂,(cubicDiskForm_coefficients _ _ _ _).2.2.2,
      (cubicDiskForm_coefficients _ _ _ _).2.2.1]
    ring
  let X21 := s^2*a*k*xuv-s*(2*s*b*k*H₀+b*s*H)/3
  have hX21 : transverseCoefficient (diskFrequencyLinear 2 X) 2 1 = X21 := by
    rw [hMetric,transverseCoefficient_add,transverseCoefficient_add,transverseCoefficient_scalar,transverseCoefficient_scalar,
      transverseCoefficient_rotation_21,hz21,hZ₂,(cubicDiskForm_coefficients _ _ _ _).2.1,
      (cubicDiskForm_coefficients _ _ _ _).2.2.1,(cubicDiskForm_coefficients _ _ _ _).1]
    dsimp only [X21]
    ring
  have hJcross : transverseCoefficient (pderiv 0 BX*pderiv 1 Y₂+pderiv 0 X₂*pderiv 1 BY-
      (pderiv 0 BY*pderiv 1 X₂+pderiv 0 Y₂*pderiv 1 BX)) 1 1 = 4*A*yvv+4*B*H₀ := by
    have hh := planar_Jacobian_quadratic_form A B Q xuu xuv xvv H₀ yuv yvv
    have he := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 1 1) hh
    rw [(quadraticDiskForm_transverseCoefficients _ _ _).2.1] at he
    rw [hQuadX,hQuadY]
    simpa only [X₂,Y₂,quadraticDiskForm,map_neg,map_zero,zero_mul,add_zero,zero_add,sub_eq_add_neg,neg_mul] using he
  have hY12 : transverseCoefficient (diskFrequencyLinear 2 Y) 1 2 =
      -b*(b*X21+2*A*yvv+2*B*H₀) := by
    have hJ := circularFrequencyCubicBinormal_trace_two_jacobian x y s k t hs ha
    change pderiv 1 (diskFrequencyLinear 2 Y) = -C b*(C b*pderiv 0 (diskFrequencyLinear 2 X)+
      pderiv 0 (homogeneousComponent 2 (diskFrequencyBase (q.shape 0)))*pderiv 1 Y₂+
      pderiv 0 X₂*pderiv 1 BY-(pderiv 0 BY*pderiv 1 X₂+pderiv 0 Y₂*pderiv 1 (homogeneousComponent 2 (diskFrequencyBase (q.shape 0))))) at hJ
    rw [hBX,add_assoc,add_sub_assoc] at hJ
    have he := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 1 1) hJ
    simp only [neg_mul,transverseCoefficient_neg,transverseCoefficient_scalar,transverseCoefficient_pderiv_u,
      transverseCoefficient_pderiv_v,hJcross,transverseCoefficient_add] at he
    norm_num at he
    rw [hX21,hJcross] at he
    apply (mul_left_cancel₀ h2)
    linear_combination he
  have hCrossU : pderiv 0 U₂*pderiv 1 BX-pderiv 1 U₂*pderiv 0 BX =
      quadraticDiskForm (2*s*A*xuv) (4*s*(A*xvv+B*xuu)) (2*s*B*xuv) := by
    rw [hQuadX]
    exact quadratic_cross_x A B s xuu xuv xvv
  have hCrossV : pderiv 0 V₂*pderiv 1 BY-pderiv 1 V₂*pderiv 0 BY =
      quadraticDiskForm (-2*s*Q*H₀) 0 (2*s*Q*yvv) := by
    rw [hQuadY]
    exact quadratic_cross_y Q s H₀ yuv yvv
  have hr := circularFrequencyCubicCurl_trace_three_of_shape x y s k t hs ha
  change diskFrequencyLinear 3 (circularFrequencyCubicCurl x y s k t) =
    C (w*a)*pderiv 0 (diskFrequencyLinear 3 X)+C (w*b)*pderiv 1 (diskFrequencyLinear 3 Y)-
    C a*pderiv 1 (diskFrequencyLinear 3 z)-
    C a*pderiv 1 (C s*diskFrequencyLinear 2 X+diskFrequencyLinear 3 z+C w*frequencyDiskRotation (diskFrequencyLinear 3 X))+
    C b*pderiv 0 (C s*diskFrequencyLinear 2 Y+C w*frequencyDiskRotation (diskFrequencyLinear 3 Y))+
    (pderiv 0 U₂*pderiv 1 (homogeneousComponent 2 (diskFrequencyBase (q.shape 0)))-
      pderiv 1 U₂*pderiv 0 (homogeneousComponent 2 (diskFrequencyBase (q.shape 0))))+
    (pderiv 0 V₂*pderiv 1 BY-pderiv 1 V₂*pderiv 0 BY) at hr
  rw [hBX,hCrossU,hCrossV] at hr
  have he := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 0 2) hr
  simp only [transverseCoefficient_add,transverseCoefficient_sub,transverseCoefficient_scalar,
    transverseCoefficient_pderiv_u,transverseCoefficient_pderiv_v,transverseCoefficient_rotation_03,
    transverseCoefficient_rotation_12,(quadraticDiskForm_transverseCoefficients _ _ _).2.2] at he
  norm_num at he
  rw [transverseCoefficient_rotation_03,transverseCoefficient_rotation_12,hX₃,hY₃,hZ₃,hY12,hX03] at he
  simp only [(cubicDiskForm_coefficients _ _ _ _).2.2.1,
    (cubicDiskForm_coefficients _ _ _ _).2.2.2,(cubicDiskForm_coefficients _ _ _ _).2.1] at he
  rw [show frequencyLinear 3 (transverseCoefficient (circularFrequencyCubicCurl x y s k t) 0 2) =
    transverseCoefficient (diskFrequencyLinear 3 (circularFrequencyCubicCurl x y s k t)) 0 2 from by
      rw [transverseCoefficient,transverseCoefficient,coeff_diskFrequencyLinear],he]
  dsimp only [circularQuadraticFreeWeightedTraceZero,X21,A,B,Q,H,H₀,a,b]
  field_simp [ha,h3]
  ring

theorem circularSignedLinearMinor_algebraic_next_top_factor (x : CircularParameters K) (y : CircularCompletion K)
    (s : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    (circularSignedLinearMinor x y s 2).coeff 5 =
      4*s^5*x.w*(x.eta⁻¹)^5*(x.eta^4-1)*circularQuadraticFreeWeightedTraceZero x y s 0 1 := by
  let K₁ := circularLinearFrequencyRows x y s 1 0
  let S₁ := circularLinearFrequencyRows x y s 0 1
  have hK₀ : LaurentRange (-1) 2 (K₁ 0) := circularLinearFrequencyRows_range x y s 1 0 hs ha 0
  have hS₀ : LaurentRange (-1) 2 (S₁ 0) := circularLinearFrequencyRows_range x y s 0 1 hs ha 0
  have hK₂ : LaurentRange (-1) 4 (K₁ 2) := circularLinearFrequencyRows_range x y s 1 0 hs ha 2
  have hS₂ : LaurentRange (-1) 4 (S₁ 2) := circularLinearFrequencyRows_range x y s 0 1 hs ha 2
  have hTop (k t : K) : (circularLinearFrequencyRows x y s k t 2).coeff 3 =
      (s^3*(x.eta⁻¹)^4/3)*circularQuadraticFreeWeightedTraceZero x y s k t := by
    rw [← circularConstantBaseLinearRows_coe,(circularFrequencyCubicRows_eq x y s k t).2]
    exact circularFrequencyCubicCurl_v₂_trace_three x y s k t hs ha
  change (S₁ 0*K₁ 2-K₁ 0*S₁ 2).coeff (2+4-1) = _
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hS₀.nextTop_mul hK₂,hK₀.nextTop_mul hS₂]
  change (circularLinearFrequencyRows x y s 0 1 0).coeff 2*(circularLinearFrequencyRows x y s 1 0 2).coeff 3+
    (circularLinearFrequencyRows x y s 0 1 0).coeff 1*(circularLinearFrequencyRows x y s 1 0 2).coeff 4-
    ((circularLinearFrequencyRows x y s 1 0 0).coeff 2*(circularLinearFrequencyRows x y s 0 1 2).coeff 3+
      (circularLinearFrequencyRows x y s 1 0 0).coeff 1*(circularLinearFrequencyRows x y s 0 1 2).coeff 4) = _
  rw [hTop 0 1,hTop 1 0,circularLinearFrequencyFirstRow_top_exact x y s 0 1 hs ha hw,
    circularLinearFrequencyFirstRow_top_exact x y s 1 0 hs ha hw,
    circularLinearFrequencyFirstRow_next_top x y s 0 1 hs ha,
    circularLinearFrequencyFirstRow_next_top x y s 1 0 hs ha,
    circularLinearFrequencyAlgebraicRow_top_exact x y s 0 1 hs ha hw,
    circularLinearFrequencyAlgebraicRow_top_exact x y s 1 0 hs ha hw]
  have h3 : (3 : K) ≠ 0 := by norm_num
  field_simp [ha,hw,h3]
  ring

end

end GarrenBoozer.Generic
