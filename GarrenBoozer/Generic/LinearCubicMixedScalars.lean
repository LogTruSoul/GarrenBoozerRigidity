import GarrenBoozer.Generic.LinearCubicTopEntries

/-! The scalar cancellation used in the cubic mixed curl. The three
background coefficients cancel after the metric and Jacobian projections
have been combined. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

theorem cubicMixedTrace_scalarCombination (a w s k t xuu xvv yuv : K)
    (ha : a ≠ 0) (hw : w ≠ 0) :
    let b := a⁻¹
    let zU := s*k*a^2/2
    let zV := -(s*k*b^2/2)
    let A := s*zU
    let B := -s*zV
    let Q := -s^2*k
    let M := s*(t-2*a^2*w*k)
    let N := -b^2*M/2
    let h := s*(-(5*a^4*w^2-4*w^2-1)/w*k+(5*a^4-4)/(2*a^2)*t)
    let XwU := -w^2*a^2*k+w*t
    let XwV := w^2*(2*a^2-b^2)*k-w*t
    let YwUV := -2*b^2*XwU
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
    let X21 := s*Z21
    let X03 := s*Z03
    let Y12 := -b^2*X21
    6*w*a*X21+6*w*b*Y12-6*w*a*X03-4*a*(s^3*k*b/2)+
      2*s*(b*Y21-a*X12+2*(A*xvv+B*xuu)) =
      s^3*(2*(54*a^8*w^2-42*a^4*w^2-11*a^4-3*w^2+3)/(3*a^4)*k-
        w*(47*a^8-56*a^4+12)/(3*a^6)*t) := by
  dsimp
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  field_simp [ha,hw,h2,h3]
  ring

theorem circularLinearFrequencyDifferentialRow_top_of_cubic_mixed_trace
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0)
    (hMix : frequencyLinear 3 (transverseCoefficient (circularFrequencyCubicCurl x y s k t) 1 1) =
      s^3*(2*(54*x.eta^8*x.w^2-42*x.eta^4*x.w^2-11*x.eta^4-3*x.w^2+3)/(3*x.eta^4)*k-
        x.w*(47*x.eta^8-56*x.eta^4+12)/(3*x.eta^6)*t)) :
    (circularLinearFrequencyRows x y s k t 1).coeff 4 =
      s^4*((42*x.eta^8*x.w^2-39*x.eta^4*x.w^2-10*x.eta^4-3*x.w^2+3)/(3*x.eta^4*x.w)*k-
        2*(x.eta^4-1)*(10*x.eta^4-3)/(3*x.eta^6)*t) := by
  rw [circularLinearFrequencyDifferentialRow_top x y s k t hs ha hw,hMix]
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  have h6 : (6 : K) ≠ 0 := by norm_num
  field_simp [ha,hw,h2,h3,h6]
  ring

end

end GarrenBoozer.Generic
