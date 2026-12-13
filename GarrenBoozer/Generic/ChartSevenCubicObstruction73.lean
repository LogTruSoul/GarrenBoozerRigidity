import GarrenBoozer.Generic.ChartSevenCubicFactorCurlOrderThree73
import GarrenBoozer.Generic.ChartSevenCubicQuadraticFirstRow73
import GarrenBoozer.Generic.ChartSevenObstructionFactorInterface73

/-! The actual canonical obstruction in the characteristic 73 cubic factor quotient. -/

namespace GarrenBoozer.Generic
namespace ChartSevenCubic73

open DiskCoefficientEvaluation FrequencyQuotientCoordinates NearAxis Matrix

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private noncomputable def h₃ : A := F₃.coeff 1 1*(a*E ((6*x.w)⁻¹))

set_option maxRecDepth 8192 in
private theorem h₃_checked : h₃ = ⟨⟨![28,0,0]⟩, ⟨![7,61,1]⟩, ⟨![47,30,63]⟩⟩ := by
  rw [h₃, F₃11_checked]
  ext i <;> fin_cases i <;> decide +kernel

private theorem rows_later_of_particular {K U : Type*} [Field K] [CommRing U] (X : CircularParameters K)
    (Y : CircularCompletion K) (ι : K →+* U) (angle : U → U) (curv tors curvInv tilt : U)
    (P : Targets U) (a b c : U) (q₁ q₂ q₂Plus q₃ : Shape U)
    (hP : P = targets X Y ι) (ha : a = ι X.eta*curvInv) (hc : c = curv*ι X.eta⁻¹)
    (hb : b = tilt*c) (h₁ : q₁ = leading a b c (angle a) (angle b) (angle c))
    (hq₂ : q₂ = particularStep 1 ι q₁ angle curv tors curvInv c P)
    (F₂ : Coefficients U) (h₂ : U)
    (hF₂ : F₂ = cache 1 (q₂.curlRow 2 1 curv tors P.pitch P.covU P.covV))
    (hh₂ : h₂ = F₂.coeff 0 1*(a*ι ((2*X.w)⁻¹)))
    (h₂Plus : q₂Plus = q₂+freeBinormal 0 h₂ (angle h₂))
    (hq₃ : q₃ = particularStep 2 ι q₂Plus angle curv tors curvInv c P)
    (F₃ : Coefficients U) (h₃ β : U)
    (hF₃ : F₃ = cache 2 (q₃.curlRow 3 1 curv tors P.pitch P.covU P.covV))
    (hh₃ : h₃ = F₃.coeff 1 1*(a*ι ((6*X.w)⁻¹))) (hβ : β = 2*b*ι X.w-angle c) :
    rows X Y ι angle curv tors curvInv tilt 1 = F₃.coeff 2 0+3*(c*angle h₃+β*h₃) ∧
      rows X Y ι angle curv tors curvInv tilt 2 = F₃.coeff 0 2 := by
  constructor <;> unfold rows <;>
    simp only [← hP, ← ha, ← hc, ← hb, ← h₁, ← hq₂, ← hF₂, ← hh₂,
      ← h₂Plus, ← hq₃, ← hF₃, ← hh₃, ← hβ] <;> rfl

private theorem rows_cubic_later73 :
    rows x y E D κ τ ν σ 1 = F₃.coeff 2 0+3*(c*D h₃+b₀*h₃) ∧
      rows x y E D κ τ ν σ 2 = F₃.coeff 0 2 :=
  rows_later_of_particular x y E D κ τ ν σ P a b c q₁ q₂ q₂Plus q₃ rfl rfl rfl rfl rfl q₂_eq.symm
    F₂ h₂ rfl rfl q₂Plus_eq.symm q₃_eq.symm F₃ h₃ b₀ rfl rfl rfl

set_option maxRecDepth 8192 in
theorem chartSeven_cubicQuadraticSecond73 : circularQuadraticCoefficientRows x y S d k t 1 = ⟨![71, 52, 49]⟩ := by
  have hEval : (F₃.coeff 2 0+3*(c*D h₃+b₀*h₃)).quadratic = ⟨![71, 52, 49]⟩ := by
    rw [h₃_checked, F₃20_checked]
    ext i
    fin_cases i <;> decide +kernel
  exact (chartSeven_cubicQuadraticRows73_input 1).trans
    ((congrArg AmplitudeTwo.quadratic rows_cubic_later73.1).trans hEval)

theorem chartSeven_cubicQuadraticThird73 : circularQuadraticCoefficientRows x y S d k t 2 = ⟨![12, 20, 4]⟩ := by
  have hEval : (F₃.coeff 0 2).quadratic = ⟨![12, 20, 4]⟩ := by rw [F₃02_checked]
  exact (chartSeven_cubicQuadraticRows73_input 2).trans
    ((congrArg AmplitudeTwo.quadratic rows_cubic_later73.2).trans hEval)

set_option maxRecDepth 8192 in
/-- The actual canonical obstruction has these three coordinates modulo the cubic factor. -/
theorem chartSeven_obstruction73_cubic_coordinates :
    coordinateLaurentEvaluation chartSevenCubicTail73 chartSevenCubicTail73_regular
      (circularCanonicalObstructionRaw x y) = ⟨![31, 52, 56]⟩ := by
  rw [chartSeven_obstruction73_cubic_formula]
  have h (j : Fin 3) : circularQuadraticCoefficientRows x y S d k t j =
      ⟨![![67, 11, 23], ![71, 52, 49], ![12, 20, 4]] j⟩ := by
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · exact chartSeven_cubicQuadraticFirst73
    · exact chartSeven_cubicQuadraticSecond73
    · exact chartSeven_cubicQuadraticThird73
  change Pressure.detThree (fun j => ![⟨![![45,42,53],![16,3,48],![64,68,41]] j⟩,
    ⟨![![55,35,61],![22,26,49],![69,50,50]] j⟩, circularQuadraticCoefficientRows x y S d k t j]) = _
  simp only [h]
  ext i
  fin_cases i <;> decide +kernel

end ChartSevenCubic73

export ChartSevenCubic73 (chartSeven_obstruction73_cubic_coordinates)

end GarrenBoozer.Generic
