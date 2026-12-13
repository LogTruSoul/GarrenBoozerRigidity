import GarrenBoozer.Generic.ChartSevenCubicQuadraticCurlU73

/-! The first quadratic response in the characteristic 73 cubic factor quotient. -/

namespace GarrenBoozer.Generic
namespace ChartSevenCubic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private theorem rows_zero_of_particular {K U : Type*} [Field K] [CommRing U] (X : CircularParameters K)
    (Y : CircularCompletion K) (ι : K →+* U) (angle : U → U) (curv tors curvInv tilt : U)
    (P : Targets U) (a b c : U) (q₁ q₂ : Shape U)
    (hP : P = targets X Y ι) (ha : a = ι X.eta*curvInv) (hc : c = curv*ι X.eta⁻¹)
    (hb : b = tilt*c) (h₁ : q₁ = leading a b c (angle a) (angle b) (angle c))
    (h₂ : q₂ = particularStep 1 ι q₁ angle curv tors curvInv c P)
    (F : Coefficients U) (h β : U)
    (hF : F = cache 1 (q₂.curlRow 2 1 curv tors P.pitch P.covU P.covV))
    (hh : h = F.coeff 0 1*(a*ι ((2*X.w)⁻¹))) (hβ : β = 2*b*ι X.w-angle c) :
    rows X Y ι angle curv tors curvInv tilt 0 = F.coeff 1 0+2*(c*angle h+β*h) := by
  subst β h F q₂ q₁ b c a P
  rfl

private theorem rows_cubic_zero73 :
    rows x y E D κ τ ν σ 0 = F₂.coeff 1 0+2*(c*D h₂+b₀*h₂) :=
  rows_zero_of_particular x y E D κ τ ν σ P a b c q₁ q₂ rfl rfl rfl rfl rfl q₂_eq.symm
    F₂ h₂ b₀ rfl rfl rfl

set_option maxRecDepth 8192 in
/-- The exact first quadratic response row in the cubic factor quotient. -/
theorem chartSeven_cubicQuadraticFirst73 : circularQuadraticCoefficientRows x y S d k t 0 = ⟨![67,11,23]⟩ := by
  have hEval : (F₂.coeff 1 0+2*(c*D h₂+b₀*h₂)).quadratic = ⟨![67,11,23]⟩ := by
    rw [h₂_checked, F₂10_checked]
    ext i
    fin_cases i <;> decide +kernel
  exact (chartSeven_cubicQuadraticRows73_input 0).trans ((congrArg AmplitudeTwo.quadratic rows_cubic_zero73).trans hEval)

end ChartSevenCubic73

export ChartSevenCubic73 (chartSeven_cubicQuadraticFirst73)

end GarrenBoozer.Generic
