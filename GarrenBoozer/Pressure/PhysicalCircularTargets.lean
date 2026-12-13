import GarrenBoozer.Pressure.NormalizedCircularTargets
import GarrenBoozer.Generic.CircularPhysicalTargets
import GarrenBoozer.Generic.CircularEvaluatorNaturality

namespace GarrenBoozer.Pressure

open NearAxis Generic MvPolynomial

noncomputable section

/-- Scalar reference representatives for the retained circular pressure
problem. The amplitude lift agrees with the original modal polynomials
including their coefficients above the orders used in the equations. -/
theorem circularPressureModalTargets_scalar (c t : ℂ) :
    ∃ J S A V : DiskPolynomial ℂ,
      MvPolynomial.map AmplitudeTwo.scalar J = circularPressureModalJacobian c ∧
      MvPolynomial.map AmplitudeTwo.scalar S = circularPressureModalMetric c t ∧
      MvPolynomial.map AmplitudeTwo.scalar A = circularPressureModalCovariantU c ∧
      MvPolynomial.map AmplitudeTwo.scalar V = circularPressureModalCovariantV c := by
  let U : DiskPolynomial ℂ := uPoly
  let V : DiskPolynomial ℂ := vPoly
  let J := 1-2*U+C (-265/126-2*c)*U^2+C (-643/126+2*c)*V^2
  let b₃ := (7056*c^2+61992*c-1764*t+54373)/5292
  let S := 1-2*U+C (-247/126-2*c)*U^2+C (-625/126+2*c)*V^2+
    C (67/6+6*c-2*b₃)*U^3+C (91/6-6*c-2*t)*U*V^2
  let β := C (12/7)*V+C (3*(4*c-3)/7)*U*V
  let i : DiskPolynomial ℂ := C (1/3)
  have hJ : MvPolynomial.map AmplitudeTwo.scalar J = circularPressureModalJacobian c := by
    change _ = 1-2*uPoly+C (AmplitudeTwo.scalar (-265/126-2*c))*uPoly^2+
      C (AmplitudeTwo.scalar (-643/126+2*c))*vPoly^2
    simp only [J,U,V,uPoly,vPoly,map_add,map_sub,map_one,map_ofNat,map_mul,map_C,map_X,map_pow]
  refine ⟨J,S,J*(β*U-i*V),J*(β*V+i*U),hJ,?_,?_,?_⟩
  · change _ = 1-2*uPoly+C (AmplitudeTwo.scalar (-247/126-2*c))*uPoly^2+
      C (AmplitudeTwo.scalar (-625/126+2*c))*vPoly^2+
      C (AmplitudeTwo.scalar (67/6+6*c-2*b₃))*uPoly^3+
      C (AmplitudeTwo.scalar (91/6-6*c-2*t))*uPoly*vPoly^2
    simp only [S,b₃,U,V,uPoly,vPoly,map_add,map_sub,map_one,map_ofNat,map_mul,map_C,map_X,map_pow]
  · change _ = circularPressureModalJacobian c *
      ((C (AmplitudeTwo.scalar (12/7))*vPoly+C (AmplitudeTwo.scalar (3*(4*c-3)/7))*uPoly*vPoly)*
        uPoly-C (AmplitudeTwo.scalar (1/3))*vPoly)
    simp only [β,i,U,V,uPoly,vPoly,map_sub,map_add,map_mul,map_C,map_X,hJ]
  · change _ = circularPressureModalJacobian c *
      ((C (AmplitudeTwo.scalar (12/7))*vPoly+C (AmplitudeTwo.scalar (3*(4*c-3)/7))*uPoly*vPoly)*
        vPoly+C (AmplitudeTwo.scalar (1/3))*uPoly)
    simp only [β,i,U,V,uPoly,vPoly,map_add,map_mul,map_C,map_X,hJ]

/-- After identifying the normalized circular strength and radial
covector, the actual target jets admit precisely the scalar reference
representatives needed by the pressure Fourier reduction. -/
theorem outwardPressureReferenceTargets_of_radialCoefficients (c t G₂ G₄ : ℝ)
    (hG : G₂+(1/3 : ℝ)*(1/3) = 1/7) :
    let x := outwardPressureParameters c t
    let y := outwardPressureCompletion c t
    let L := C x.eta*uPoly
    let Q := C (y.mean+x.cosineTwo)*uPoly^2+C (2*x.sineTwo)*uPoly*vPoly+
      C (y.mean-x.cosineTwo)*vPoly^2
    let H := C y.cubicU*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+
      C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3
    let b := 1+(L+Q+H)
    let β := pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0
    let R := boozerTargetsFromRadialCoefficients 1 x.w y.shear x.currentTwo x.currentFour 1 G₂ G₄ 1 β b
    ∃ J S A V : DiskPolynomial ℂ,
      JetEq 2 (MvPolynomial.map Complex.ofRealHom (R 0)) J ∧
      JetEq 3 (MvPolynomial.map Complex.ofRealHom (R 1)) S ∧
      JetEq 3 (MvPolynomial.map Complex.ofRealHom (R 2)) A ∧
      JetEq 3 (MvPolynomial.map Complex.ofRealHom (R 3)) V ∧
      MvPolynomial.map AmplitudeTwo.scalar J = circularPressureModalJacobian c ∧
      MvPolynomial.map AmplitudeTwo.scalar S = circularPressureModalMetric c t ∧
      MvPolynomial.map AmplitudeTwo.scalar A = circularPressureModalCovariantU c ∧
      MvPolynomial.map AmplitudeTwo.scalar V = circularPressureModalCovariantV c := by
  intro x y L Q H b β R
  let f := AmplitudeTwo.scalar.comp Complex.ofRealHom
  let Pr := circularTargets x y (RingHom.id ℝ)
  let Pc := circularTargets x y f
  have hG' : G₂+x.w*x.currentTwo = -x.pressureTwo := by
    norm_num [x,outwardPressureParameters,CircularParameters.w] at hG ⊢
    exact hG
  obtain ⟨hJ,hS,hA,hV⟩ := circularTargets_match_normalized_physical x y G₂ G₄ hG'
  obtain ⟨_,hmJ,hmS,hmA,hmV⟩ := outwardPressureTargets_match_modal c t
  obtain ⟨J,S,A,V,hJ₀,hS₀,hA₀,hV₀⟩ := circularPressureModalTargets_scalar (c : ℂ) (t : ℂ)
  have hMap : Pr.map f = Pc := by
    simp only [Pr,Pc,circularTargets_map,RingHom.comp_id]
  have hScalar : Function.Injective (AmplitudeTwo.scalar : ℂ →+* AmplitudeTwo ℂ) :=
    fun _ _ h => congrArg AmplitudeTwo.constant h
  have transMap {n : ℕ} {p q : DiskPolynomial ℝ}
      {r : DiskPolynomial (AmplitudeTwo ℂ)} {s : DiskPolynomial ℂ}
      (hp : JetEq n p q) (hq : MvPolynomial.map f q = r)
      (hr : JetEq n r (MvPolynomial.map AmplitudeTwo.scalar s)) :
      JetEq n (MvPolynomial.map Complex.ofRealHom p) s := by
    intro j hj
    apply hScalar
    have h : (MvPolynomial.map f p).coeff j = (MvPolynomial.map f q).coeff j := by
      simp only [coeff_map, hp j hj]
    rw [hq] at h
    have h' := h.trans (hr j hj)
    simpa only [coeff_map, RingHom.comp_apply, f] using h'
  refine ⟨J,S,A,V,?_,?_,?_,?_,hJ₀,hS₀,hA₀,hV₀⟩
  · exact transMap (fun i hi => hJ i (by omega))
      (congrArg CircularTargets.jacobian hMap) (hJ₀.symm ▸ hmJ)
  · exact transMap hS (congrArg CircularTargets.metric hMap) (hS₀.symm ▸ hmS)
  · exact transMap hA (congrArg CircularTargets.covariantU hMap) (hA₀.symm ▸ hmA)
  · exact transMap hV (congrArg CircularTargets.covariantV hMap) (hV₀.symm ▸ hmV)

end

end GarrenBoozer.Pressure
