import GarrenBoozer.Pressure.DerivedSecondAmplitude
import GarrenBoozer.Generic.CircularEvaluator
import GarrenBoozer.NearAxis.PressureStrengthJet

namespace GarrenBoozer.Pressure

open NearAxis Generic MvPolynomial

noncomputable section

def outwardPressureParameters (c t : ℝ) : CircularParameters ℝ :=
  ⟨-1/7,1/3,1,c,t,0,0,0,0,0⟩

def outwardPressureCompletion (c t : ℝ) : CircularCompletion ℝ :=
  ⟨661/252,(7056*c^2+61992*c-1764*t+54373)/5292,-(5292*c^2+8127*c+5513)/2646⟩

private theorem jetEq_of_vanishing_sub {R : Type*} [CommRing R] {n : ℕ} {p q : DiskPolynomial R}
    (h : VanishesBelow (n+1) (p-q)) : JetEq n p q := by
  intro j hj
  have he := h j (by omega)
  rwa [coeff_sub,sub_eq_zero] at he

/-- The fixed outward-pressure modal polynomials agree with the
normalized targets of the common circular evaluator at exactly the
orders used by the compatibility equations. -/
theorem outwardPressureTargets_match_modal (c t : ℝ) :
    let x := outwardPressureParameters c t
    let y := outwardPressureCompletion c t
    let f := AmplitudeTwo.scalar.comp Complex.ofRealHom
    let P := circularTargets x y f
    P.pitch = circularPressureModalPitch c ∧
      JetEq 2 P.jacobian (circularPressureModalJacobian c) ∧
      JetEq 3 P.metric (circularPressureModalMetric c t) ∧
      JetEq 3 P.covariantU (circularPressureModalCovariantU c) ∧
      JetEq 3 P.covariantV (circularPressureModalCovariantV c) := by
  intro x y f P
  let U : DiskPolynomial (AmplitudeTwo ℂ) := uPoly
  let V : DiskPolynomial (AmplitudeTwo ℂ) := vPoly
  let Q := C (f (661/252+c))*U^2+C (f (661/252-c))*V^2
  let H := C (f y.cubicU)*U^3+C (f t)*U*V^2
  let M := C (f (1/7))*U^2+C (f (1/7))*V^2
  let S₂ := 3*U^2-2*Q
  let S₃ := -4*U^3+6*U*Q-2*H
  let S := 1-2*U+S₂+S₃
  let T := (1+M)*S
  let i : DiskPolynomial (AmplitudeTwo ℂ) := C (f (1/3))
  let scalar := (C : AmplitudeTwo ℂ →+* DiskPolynomial (AmplitudeTwo ℂ)).comp AmplitudeTwo.scalar
  let β := C (f (12/7))*V+C (f (3*(4*c-3)/7))*U*V
  let rhsU := β*U-i*V
  let rhsV := β*V+i*U
  have hw : x.w = 1/3 := by norm_num [x,outwardPressureParameters,CircularParameters.w]
  have hβ : MvPolynomial.map f (pressureBetaParticular x.eta x.cosineTwo x.sineTwo
      x.pressureTwo x.w 0 0) = β := by
    rw [hw]
    simp only [x,outwardPressureParameters,pressureBetaParticular,β,map_add,map_mul,map_C,
      uPoly,vPoly,U,V,map_X]
    norm_num
    ring
  have hPj : P.jacobian = T := by
    dsimp only [P,circularTargets,x,y,outwardPressureParameters,outwardPressureCompletion,T,S,M,S₂,S₃,Q,H,U,V]
    simp [map_add,add_mul,pow_two,neg_div]
    ring
  have hPs : P.metric = (1+M)*T := by
    dsimp only [P,circularTargets,x,y,outwardPressureParameters,outwardPressureCompletion,T,S,M,S₂,S₃,Q,H,U,V]
    simp [map_add,add_mul,pow_two,neg_div]
    ring
  have hpU : P.covariantU = T*rhsU := by
    change P.jacobian * (MvPolynomial.map f
      (pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0) * U -
        (C (f x.currentTwo) + C (f x.currentFour) * (U^2+V^2))*V) = _
    rw [hβ, hPj]
    simp [x,outwardPressureParameters,rhsU,i]
  have hpV : P.covariantV = T*rhsV := by
    change P.jacobian * (MvPolynomial.map f
      (pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0) * V +
        (C (f x.currentTwo) + C (f x.currentFour) * (U^2+V^2))*U) = _
    rw [hβ, hPj]
    simp [x,outwardPressureParameters,rhsV,i]
  have hthree : scalar 3 = 3 := map_ofNat scalar 3
  have htwo : scalar 2 = 2 := map_ofNat scalar 2
  have hfour : scalar 4 = 4 := map_ofNat scalar 4
  have hsix : scalar 6 = 6 := map_ofNat scalar 6
  have hQscalar : Q = scalar (661/252+(c : ℂ))*U^2+
      scalar (661/252-(c : ℂ))*V^2 := by
    simp [Q, f, scalar]
  have hMscalar : M = scalar (1/7)*U^2+scalar (1/7)*V^2 := by
    simp [M, f, scalar]
  have hHscalar : H = scalar ((7056*(c : ℂ)^2+61992*(c : ℂ)-1764*(t : ℂ)+54373)/5292)*U^3+
      scalar t*U*V^2 := by
    simp [H, f, scalar, y, outwardPressureCompletion]
  have hJmodel : circularPressureModalJacobian c = 1-2*U+S₂+M := by
    change 1-2*U+scalar (-265/126-2*(c : ℂ))*U^2+
      scalar (-643/126+2*(c : ℂ))*V^2 = _
    have hu : (-265/126-2*(c : ℂ)) = 3-2*(661/252+c)+1/7 := by ring
    have hv : (-643/126+2*(c : ℂ)) = -2*(661/252-c)+1/7 := by ring
    rw [hu, hv]
    simp only [S₂, hMscalar, hQscalar, map_add, map_sub, map_mul, map_neg, htwo, hthree]
    ring
  have hSmodel : circularPressureModalMetric c t = 1-2*U+S₂+2*M+S₃-4*M*U := by
    change 1-2*U+scalar (-247/126-2*(c : ℂ))*U^2+
      scalar (-625/126+2*(c : ℂ))*V^2+
      scalar (67/6+6*(c : ℂ)-2*((7056*(c : ℂ)^2+61992*(c : ℂ)-1764*(t : ℂ)+54373)/5292))*U^3+
      scalar (91/6-6*(c : ℂ)-2*(t : ℂ))*U*V^2 = _
    have hu : (-247/126-2*(c : ℂ)) = 3-2*(661/252+c)+2*(1/7) := by ring
    have hv : (-625/126+2*(c : ℂ)) = -2*(661/252-c)+2*(1/7) := by ring
    have huu : (67/6+6*(c : ℂ)) = -4+6*(661/252+c)-4*(1/7) := by ring
    have huv : (91/6-6*(c : ℂ)) = 6*(661/252-c)-4*(1/7) := by ring
    rw [hu, hv, huu, huv]
    simp only [S₂,S₃,hMscalar,hQscalar,hHscalar,map_add,map_sub,map_mul,map_neg,
      htwo,hthree,hfour,hsix]
    ring
  have hU : U.IsHomogeneous 1 := isHomogeneous_X _ _
  have hV : V.IsHomogeneous 1 := isHomogeneous_X _ _
  have hU2 : (U^2).IsHomogeneous 2 := by simpa only [pow_two] using hU.mul hU
  have hV2 : (V^2).IsHomogeneous 2 := by simpa only [pow_two] using hV.mul hV
  have hU3 : (U^3).IsHomogeneous 3 := by simpa only [pow_succ] using hU2.mul hU
  have hQ : VanishesBelow 2 Q := vanishesBelow_of_homogeneous ((hU2.C_mul _).add (hV2.C_mul _))
  have hM : VanishesBelow 2 M := vanishesBelow_of_homogeneous ((hU2.C_mul _).add (hV2.C_mul _))
  have hH : VanishesBelow 3 H := vanishesBelow_of_homogeneous
    ((hU3.C_mul _).add ((hU.C_mul _).mul hV2))
  have h₁ := vanishesBelow_of_homogeneous hU
  have h₂ : VanishesBelow 2 S₂ := by
    dsimp only [S₂]
    rw [pow_two]
    exact ((h₁.mul h₁).mul_left _).sub (hQ.mul_left _)
  have h₃ : VanishesBelow 3 S₃ := by
    have he : S₃ = (-4)*(U*U*U)+6*(U*Q)-2*H := by dsimp only [S₃]; ring
    rw [he]
    exact ((((h₁.mul h₁).mul h₁).mul_left _).add ((h₁.mul hQ).mul_left _)).sub (hH.mul_left _)
  have hJac : JetEq 2 T (circularPressureModalJacobian c) := by
    rw [hJmodel]
    apply jetEq_of_vanishing_sub
    have he : T-(1-2*U+S₂+M) = S₃+M*(-2*U+S₂+S₃) := by dsimp only [T,S]; ring
    rw [he]
    have hNeg : VanishesBelow 1 (-2*U) := h₁.mul_left (-2)
    have h₂₁ : VanishesBelow 1 S₂ := h₂.mono (by decide)
    have h₃₁ : VanishesBelow 1 S₃ := h₃.mono (by decide)
    have hr : VanishesBelow 1 (-2*U+S₂+S₃) := (hNeg.add h₂₁).add h₃₁
    exact h₃.add (hM.mul hr)
  have hMet : JetEq 3 ((1+M)*T) (circularPressureModalMetric c t) := by
    rw [hSmodel]
    apply jetEq_of_vanishing_sub
    have he : (1+M)*T-(1-2*U+S₂+2*M+S₃-4*M*U) = 2*(M*(S₂+S₃))+(M*M)*S := by
      dsimp only [T,S]
      ring
    rw [he]
    have h₃₂ : VanishesBelow 2 S₃ := h₃.mono (by decide)
    have hLeft : VanishesBelow 4 (2*(M*(S₂+S₃))) :=
      (hM.mul (h₂.add h₃₂)).mul_left _
    have hRight : VanishesBelow 4 ((M*M)*S) := by
      rw [mul_comm (M*M) S]
      exact (hM.mul hM).mul_left S
    exact hLeft.add hRight
  have hRhsU : VanishesBelow 1 rhsU := by
    exact (h₁.mul_left β).sub ((vanishesBelow_of_homogeneous hV).mul_left i)
  have hRhsV : VanishesBelow 1 rhsV := by
    exact ((vanishesBelow_of_homogeneous hV).mul_left β).add (h₁.mul_left i)
  have hUmodel : circularPressureModalCovariantU c = circularPressureModalJacobian c*rhsU := by
    change circularPressureModalJacobian c*
        ((C (AmplitudeTwo.scalar (12/7))*V+C (AmplitudeTwo.scalar (3*(4*(c : ℂ)-3)/7))*U*V)*U-
          C (AmplitudeTwo.scalar (1/3))*V) = _
    simp [rhsU,β,i,f]
  have hVmodel : circularPressureModalCovariantV c = circularPressureModalJacobian c*rhsV := by
    change circularPressureModalJacobian c*
        ((C (AmplitudeTwo.scalar (12/7))*V+C (AmplitudeTwo.scalar (3*(4*(c : ℂ)-3)/7))*U*V)*V+
          C (AmplitudeTwo.scalar (1/3))*U) = _
    simp [rhsV,β,i,f]
  refine ⟨?_,hPj.symm ▸ hJac,hPs.symm ▸ hMet,?_,?_⟩
  · change C (f x.w)+C (f y.shear)*(U^2+V^2) =
      C (AmplitudeTwo.scalar (1/3)) +
        C (AmplitudeTwo.scalar (-(5292*(c : ℂ)^2+8127*(c : ℂ)+5513)/2646))*(U^2+V^2)
    rw [hw]
    simp [f,y,outwardPressureCompletion]
  · rw [hpU,hUmodel]
    exact hJac.mul_right_of_order hRhsU
  · rw [hpV,hVmodel]
    exact hJac.mul_right_of_order hRhsV

end

end GarrenBoozer.Pressure
