import GarrenBoozer.Pressure.RawStrengthResponse
import GarrenBoozer.NearAxis.AmplitudeTruncation
import GarrenBoozer.NearAxis.QuadraticAmplitudePolynomial

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

local notation "A" => AmplitudeTwo K

private def onlyQuadratic (x : K) : A := ⟨0,0,x⟩

/-- Eliminate the free binormal coefficient when the radial curl
has an additional pure doubled-amplitude cubic-strength response.
The three values of the response determine the two retained curl rows. -/
theorem cubicStrength_compensatedCurl
    (d k k₂ σ b₂ : K) (h fU fV fUV : A) (z : Fin 4 → K)
    (hConst : fUV.constant-fU.constant-fV.constant = 0)
    (hRows :
      let cv : A := ⟨1,k,k₂⟩
      let b : A := ⟨0,σ,b₂⟩
      let w : A := AmplitudeTwo.scalar (1/3 : K)
      let U := 3*(cv*AmplitudeTwo.angle d h+(2*b*w-AmplitudeTwo.angle d cv)*h)
      let F := strengthResponseCurl (2*d) z
      fU + U + onlyQuadratic (eval ![1,0] F) = 0 ∧
      fV + onlyQuadratic (eval ![0,1] F) = 0 ∧
      fUV + (U-6*cv*w*h) + onlyQuadratic (eval ![1,1] F) = 0) :
    let fMix := fUV-fU-fV
    fU.quadratic+3*d*fMix.quadratic+(σ-3*d*k)*fMix.linear+
        stagedCubicStrengthResponse (2*d) z 1 = 0 ∧
      fV.quadratic+stagedCubicStrengthResponse (2*d) z 2 = 0 := by
  intro fMix
  let F := strengthResponseCurl (2*d) z
  let gU := eval ![1,0] F
  let gV := eval ![0,1] F
  let gUV := eval ![1,1] F
  let cv : A := ⟨1,k,k₂⟩
  let b : A := ⟨0,σ,b₂⟩
  let w := AmplitudeTwo.scalar (1/3 : K)
  let U := 3*(cv*AmplitudeTwo.angle d h+(2*b*w-AmplitudeTwo.angle d cv)*h)
  have hU : fU+U+onlyQuadratic gU = 0 := hRows.1
  have hV : fV+onlyQuadratic gV = 0 := hRows.2.1
  have hUV : fUV+(U-6*cv*w*h)+onlyQuadratic gUV = 0 := hRows.2.2
  have hMix : fMix+onlyQuadratic gUV-onlyQuadratic gU-onlyQuadratic gV = 6*cv*w*h := by
    dsimp only [fMix]
    linear_combination hUV-hU-hV
  have he₀ := congrArg AmplitudeTwo.constant hMix
  have he₁ := congrArg AmplitudeTwo.linear hMix
  have he₂ := congrArg AmplitudeTwo.quadratic hMix
  have heU := congrArg AmplitudeTwo.quadratic hU
  have heV := congrArg AmplitudeTwo.quadratic hV
  have hConst' : fMix.constant = 0 := by
    simpa only [fMix,AmplitudeTwo.constant_sub] using hConst
  have hTwo : (2 : A) = AmplitudeTwo.scalar 2 := (map_ofNat AmplitudeTwo.scalar 2).symm
  have hThree : (3 : A) = AmplitudeTwo.scalar 3 := (map_ofNat AmplitudeTwo.scalar 3).symm
  have hSix : (6 : A) = AmplitudeTwo.scalar 6 := (map_ofNat AmplitudeTwo.scalar 6).symm
  have h₀ : h.constant = 0 := by
    simpa [onlyQuadratic,hConst',cv,w,hSix] using he₀
  norm_num [b,cv,w,U,onlyQuadratic,AmplitudeTwo.angle,h₀,hTwo,hThree,hSix] at he₁ he₂ heU heV
  have hC₂ : (2 : A).constant = (2 : K) := congrArg AmplitudeTwo.constant hTwo
  have hC₃ : (3 : A).constant = (3 : K) := congrArg AmplitudeTwo.constant hThree
  have hL₃ : (3 : A).linear = 0 := congrArg AmplitudeTwo.linear hThree
  have hC₆ : (6 : A).constant = (6 : K) := congrArg AmplitudeTwo.constant hSix
  have hL₆ : (6 : A).linear = 0 := congrArg AmplitudeTwo.linear hSix
  simp only [hC₂,hC₃,hL₃,hC₆,hL₆] at he₁ he₂ heU
  have hm := stagedCubicStrengthResponse_of_rawCovariants (2*d) z
  change ![0,gU+3*(2*d)*((gUV-gU-gV)/2),gV] = _ at hm
  have hm₁ := congrFun hm 1
  have hm₂ := congrFun hm 2
  change gU+3*(2*d)*((gUV-gU-gV)/2) = _ at hm₁
  change gV = _ at hm₂
  constructor
  · rw [← hm₁]
    linear_combination heU+3*d*he₂+(σ-3*d*k)*he₁
  · rw [← hm₂]
    exact heV

theorem cubicStrength_compensatedCurl_of_polynomial
    (d k k₂ σ b₂ : K) (h : A) (p : DiskPolynomial A) (z : Fin 4 → K)
    (hConst : (eval ![1,1] p).constant-(eval ![1,0] p).constant-(eval ![0,1] p).constant = 0)
    (hSum :
      let cv : A := ⟨1,k,k₂⟩
      let b : A := ⟨0,σ,b₂⟩
      let w := AmplitudeTwo.scalar (1/3 : K)
      let U := 3*(cv*AmplitudeTwo.angle d h+(2*b*w-AmplitudeTwo.angle d cv)*h)
      p+(C U*uPoly^2-C (6*cv*w*h)*uPoly*vPoly)+
        AmplitudeTwo.insertQuadraticDisk (strengthResponseCurl (2*d) z) = 0) :
    let fU := eval ![1,0] p
    let fV := eval ![0,1] p
    let fUV := eval ![1,1] p
    fU.quadratic+3*d*(fUV.quadratic-fU.quadratic-fV.quadratic)+
        (σ-3*d*k)*(fUV.linear-fU.linear-fV.linear)+stagedCubicStrengthResponse (2*d) z 1 = 0 ∧
      fV.quadratic+stagedCubicStrengthResponse (2*d) z 2 = 0 := by
  let fU := eval ![1,0] p
  let fV := eval ![0,1] p
  let fUV := eval ![1,1] p
  have hrays (v : Fin 2 → K) := congrArg (eval (AmplitudeTwo.scalar ∘ v)) hSum
  simp only [map_add,map_sub,map_mul,map_pow,eval_C,AmplitudeTwo.eval_insertQuadraticDisk,
    map_zero] at hrays
  have hU := hrays ![1,0]
  have hV := hrays ![0,1]
  have hUV := hrays ![1,1]
  have hVec (a b : K) : AmplitudeTwo.scalar ∘ (![a,b] : Fin 2 → K) =
      ![AmplitudeTwo.scalar a,AmplitudeTwo.scalar b] := by
    funext i
    fin_cases i <;> rfl
  simp only [uPoly,vPoly,eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,
    hVec,map_zero,map_one,one_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_one,
    add_zero,sub_zero] at hU hV hUV
  have he := cubicStrength_compensatedCurl d k k₂ σ b₂ h fU fV fUV z hConst ⟨hU,hV,hUV⟩
  simpa only [AmplitudeTwo.quadratic_sub,AmplitudeTwo.linear_sub] using he

/-- Solve the free binormal term in the doubled coefficient of the
covariant curl. The first-order free term is fixed by the mixed ray. -/
theorem cubicStrength_curlQuadratic_suffices
    (d k k₂ σ b₂ : K) (fU fV fUV : A) (z : Fin 4 → K)
    (hEd : fU.quadratic+3*d*(fUV.quadratic-fU.quadratic-fV.quadratic)+
      (σ-3*d*k)*(fUV.linear-fU.linear-fV.linear)+stagedCubicStrengthResponse (2*d) z 1 = 0)
    (hEa : fV.quadratic+stagedCubicStrengthResponse (2*d) z 2 = 0) :
    ∃ h : A, h.constant = 0 ∧ h.linear = (fUV.linear-fU.linear-fV.linear)/2 ∧
      let cv : A := ⟨1,k,k₂⟩
      let b : A := ⟨0,σ,b₂⟩
      let w : A := AmplitudeTwo.scalar (1/3 : K)
      let U := 3*(cv*AmplitudeTwo.angle d h+(2*b*w-AmplitudeTwo.angle d cv)*h)
      let F := strengthResponseCurl (2*d) z
      (fU + U + onlyQuadratic (eval ![1,0] F)).quadratic = 0 ∧
      (fV + onlyQuadratic (eval ![0,1] F)).quadratic = 0 ∧
      (fUV + (U-6*cv*w*h) + onlyQuadratic (eval ![1,1] F)).quadratic = 0 := by
  let F := strengthResponseCurl (2*d) z
  let gU := eval ![1,0] F
  let gV := eval ![0,1] F
  let gUV := eval ![1,1] F
  let l := fUV.linear-fU.linear-fV.linear
  let r := fUV.quadratic-fU.quadratic-fV.quadratic+gUV-gU-gV
  let h : A := ⟨0,l/2,(r-k*l)/2⟩
  let cv : A := ⟨1,k,k₂⟩
  let b : A := ⟨0,σ,b₂⟩
  let w := AmplitudeTwo.scalar (1/3 : K)
  let U := 3*(cv*AmplitudeTwo.angle d h+(2*b*w-AmplitudeTwo.angle d cv)*h)
  have hC₂ : (2 : A).constant = (2 : K) :=
    congrArg AmplitudeTwo.constant (map_ofNat AmplitudeTwo.scalar 2).symm
  have hC₃ : (3 : A).constant = (3 : K) :=
    congrArg AmplitudeTwo.constant (map_ofNat AmplitudeTwo.scalar 3).symm
  have hL₃ : (3 : A).linear = 0 :=
    congrArg AmplitudeTwo.linear (map_ofNat AmplitudeTwo.scalar 3).symm
  have hC₆ : (6 : A).constant = (6 : K) :=
    congrArg AmplitudeTwo.constant (map_ofNat AmplitudeTwo.scalar 6).symm
  have hL₆ : (6 : A).linear = 0 :=
    congrArg AmplitudeTwo.linear (map_ofNat AmplitudeTwo.scalar 6).symm
  have hU : U.quadratic = 3*d*r+(σ-3*d*k)*l := by
    simp [U,cv,b,w,h,AmplitudeTwo.angle,hC₂,hC₃,hL₃]
    ring
  have hMix : (6*cv*w*h).quadratic = r := by
    simp [cv,w,h,hC₆,hL₆]
    ring
  have hResp := stagedCubicStrengthResponse_of_rawCovariants (2*d) z
  change ![0,gU+3*(2*d)*((gUV-gU-gV)/2),gV] = _ at hResp
  have h₁ : gU+3*(2*d)*((gUV-gU-gV)/2) = stagedCubicStrengthResponse (2*d) z 1 := congrFun hResp 1
  have h₂ : gV = stagedCubicStrengthResponse (2*d) z 2 := congrFun hResp 2
  rw [← h₁] at hEd
  rw [← h₂] at hEa
  have hFirst : fU.quadratic+U.quadratic+gU = 0 := by
    rw [hU]
    dsimp only [r,l]
    linear_combination hEd
  refine ⟨h,rfl,rfl,hFirst,hEa,?_⟩
  change (fUV+(U-6*cv*w*h)+onlyQuadratic gUV).quadratic = 0
  simp only [AmplitudeTwo.quadratic_add,AmplitudeTwo.quadratic_sub,onlyQuadratic]
  rw [hMix]
  dsimp only [r]
  linear_combination hFirst+hEa

end

end GarrenBoozer.Pressure
