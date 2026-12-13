import GarrenBoozer.Generic.LinearQuadraticCompletedTrace

/-! The retained longitudinal cubic at exponent one. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

theorem circularFrequencyCubicTangent_trace_one_radial
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let q := circularFrequencyQuadraticCompleted x y s k t
    let A := diskFrequencyLinear 1 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0))
    let B := diskFrequencyLinear 1 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1))
    diskFrequencyLinear 1 (circularFrequencyCubicTangent x y s k t) = -(uPoly*A+vPoly*B)*C (1/3:K) := by
  intro P κ τ q A B
  let Au := homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)
  let Bv := homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)
  have h : circularFrequencyCubicTangent x y s k t =
      -(uPoly*Au+vPoly*Bv)*C (constantBaseFrequencyOfScalar (1/3:K)) := rfl
  rw [h,diskFrequencyLinear_negative_radial_contraction 1 Au Bv A B (1/3:K) rfl rfl]

def cubicDiskForm (u₃ u₂v uv₂ v₃ : K) : DiskPolynomial K :=
  C u₃*uPoly^3+C u₂v*uPoly^2*vPoly+C uv₂*uPoly*vPoly^2+C v₃*vPoly^3

theorem circularFrequencyCubicTangent_trace_one_closed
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
    let h := circularFrequencyQuadraticFree x y s k t
    let h₁ := frequencyLinear 1 h
    let Au := a*s*(XwU-3*k*xuu)+a*w*M-a*zU+2*w*b*h₁
    let Av := a*s*(XwV-k*xvv)+a*zV-2*w*a*M+s*b*k*yuv
    let Cu := b*s*(YwUV+2*k*yuv)+4*w*b*N-w*a*M-2*s*a*k*xvv-2*a*zV-2*w*b*h₁
    let Auv := -2*s*a*k*xuv+2*s*b*k*yuu+2*s*b*k*frequencyBase h
    let Cuu := -s*a*k*xuv+s*b*k*yuu+b*s*frequencyLinear 0 h
    diskFrequencyLinear 1 (circularFrequencyCubicTangent x y s k t) =
      cubicDiskForm (-Au/3) (-(Auv+Cuu)/3) (-(Av+Cu)/3) (-s*b*k*yvv) := by
  intro a b w zU zV M N XwU XwV YwUV BX BY xuu xuv xvv yuu yuv yvv h h₁ Au Av Cu Auv Cuu
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let q := circularFrequencyQuadraticCompleted x y s k t
  obtain ⟨hA,hC⟩ := circularFrequencyQuadraticCompleted_covariant_trace_one_shift x y s k t hs ha
  obtain ⟨h0,h1⟩ := circularFrequencyQuadraticCovariantTraceOne_closed x y s k t hs ha
  have hA' : diskFrequencyLinear 1 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)) =
      quadraticDiskForm Au Auv Av := by
    rw [hA,h0]
    simp only [Au,Auv,Av,XwU,XwV,M,zU,zV,a,b,w,xuu,xuv,xvv,yuu,yuv,h,h₁,BX,BY,quadraticDiskForm,
      div_eq_mul_inv,map_add,map_sub,map_mul,map_pow,map_ofNat,map_neg]
    ring
  have hC' : diskFrequencyLinear 1 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)) =
      quadraticDiskForm Cuu Cu (3*s*b*k*yvv) := by
    rw [hC,h1]
    simp only [Cuu,Cu,YwUV,XwU,M,N,zV,a,b,w,xuv,xvv,yuu,yuv,yvv,h,h₁,BX,BY,quadraticDiskForm,
      div_eq_mul_inv,map_add,map_sub,map_mul,map_pow,map_ofNat,map_neg]
    ring
  rw [circularFrequencyCubicTangent_trace_one_radial x y s k t]
  change -(uPoly*(diskFrequencyLinear 1 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)))+
      vPoly*(diskFrequencyLinear 1 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1))))*C (1/3:K) = _
  rw [hA',hC']
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hInv : (3 : DiskPolynomial K)*C (3:K)⁻¹ = 1 := by
    rw [← map_ofNat C 3,← map_mul,mul_inv_cancel₀ h3,map_one]
  simp only [cubicDiskForm,quadraticDiskForm,div_eq_mul_inv,one_mul,map_add,map_mul,map_ofNat,map_neg]
  linear_combination -C s*C b*C k*C yvv*vPoly^3*hInv

end

end GarrenBoozer.Generic
