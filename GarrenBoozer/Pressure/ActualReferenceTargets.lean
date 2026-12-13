import GarrenBoozer.Pressure.PhysicalCircularTargets
import GarrenBoozer.NearAxis.BoozerTargetNaturality
import GarrenBoozer.NearAxis.UniformAmplitude

namespace GarrenBoozer.Pressure

open NearAxis Geometry Generic MvPolynomial Set

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

local notation "Angle" => AddCircle (2*Real.pi)
local notation "U" => uniformTraceFunctions (X := Angle)

/-- The reference evaluation of the actual normalized scalar traces
has the retained representatives used by the pressure Fourier proof. -/
theorem outwardPressureAuxiliaryTargets_of_actual_reference (c t r B₂₀ b₃₀ : ℝ)
    {δ₀ : ℝ} (W : DiskPolynomial (U δ₀)) (R : Fin 4 → DiskPolynomial (U δ₀))
    (ι I G : ℝ → ℝ) (β b : Vec3 ℝ → ℝ)
    (hW : let E := parameterTraceEvaluation δ₀ δ₀ (0 : Angle)
      MvPolynomial.map E W = MvPolynomial.map Complex.ofRealHom (boozerPitchTaylor ι 1 0 r))
    (hR : let E := parameterTraceEvaluation δ₀ δ₀ (0 : Angle)
      ∀ j, MvPolynomial.map E (R j) = MvPolynomial.map Complex.ofRealHom
        (boozerGeometricTargetsTaylor ι I G β b 1 0 r j))
    (hPitch : ι 0 = 1/3)
    (hCurrent : iteratedDerivWithin 1 (fun q : ℝ => I (q/2)) (Icc 0 r) 0 = 1/3)
    (hCurrent₄ : iteratedDerivWithin 2 (fun q : ℝ => I (q/2)) (Icc 0 r) 0/2 = 0)
    (hG₀ : G 0 = 1) (hb₀ : b (transverseSlice 0 0) = 1)
    (hFlux : iteratedDerivWithin 1 (fun q : ℝ => G (q/2)) (Icc 0 r) 0+(1/3)*(1/3) = 1/7)
    (hCompletion : (⟨B₂₀,b₃₀,iteratedDerivWithin 1 (fun q : ℝ => ι (q/2)) (Icc 0 r) 0⟩ :
        CircularCompletion ℝ) = outwardPressureCompletion c t)
    (hStrength : diskTaylor (b ∘ transverseSlice 0) 3 =
      1+C 1*uPoly+(C (B₂₀+c)*uPoly^2+C (B₂₀-c)*vPoly^2)+
        (C b₃₀*uPoly^3+C t*uPoly*vPoly^2))
    (hBeta : diskTaylor (β ∘ transverseSlice 0) 2 = pressureBetaParticular 1 c 0 (-1/7) (1/3) 0 0) :
    let E := parameterTraceEvaluation δ₀ δ₀ (0 : Angle)
    MvPolynomial.map (AmplitudeTwo.scalar.comp E) W = circularPressureModalPitch c ∧
    ∃ J₀ S₀ U₀ V₀ : DiskPolynomial ℂ,
      JetEq 2 (MvPolynomial.map E (R 0)) J₀ ∧ JetEq 3 (MvPolynomial.map E (R 1)) S₀ ∧
      JetEq 3 (MvPolynomial.map E (R 2)) U₀ ∧ JetEq 3 (MvPolynomial.map E (R 3)) V₀ ∧
      MvPolynomial.map AmplitudeTwo.scalar J₀ = circularPressureModalJacobian c ∧
      MvPolynomial.map AmplitudeTwo.scalar S₀ = circularPressureModalMetric c t ∧
      MvPolynomial.map AmplitudeTwo.scalar U₀ = circularPressureModalCovariantU c ∧
      MvPolynomial.map AmplitudeTwo.scalar V₀ = circularPressureModalCovariantV c := by
  intro E
  let x := outwardPressureParameters c t
  let y := outwardPressureCompletion c t
  let P := circularTargets x y (RingHom.id ℝ)
  let f₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (fun q : ℝ => f (q/2)) (Icc 0 r) 0
  let f₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (fun q : ℝ => f (q/2)) (Icc 0 r) 0/2
  let L := C x.eta*uPoly
  let Q := C (y.mean+x.cosineTwo)*uPoly^2+C (2*x.sineTwo)*uPoly*vPoly+C (y.mean-x.cosineTwo)*vPoly^2
  let H := C y.cubicU*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3
  let S := 1+(L+Q+H)
  let D := pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0
  let R₀ := boozerTargetsFromRadialCoefficients 1 x.w y.shear x.currentTwo x.currentFour 1 (f₂ G) (f₄ G) 1 D S
  have hw : x.w = 1/3 := by norm_num [x,outwardPressureParameters,CircularParameters.w]
  have hMean : B₂₀ = y.mean := congrArg CircularCompletion.mean hCompletion
  have hCubic : b₃₀ = y.cubicU := congrArg CircularCompletion.cubicU hCompletion
  have hShear : f₂ ι = y.shear := congrArg CircularCompletion.shear hCompletion
  have hW₀ : boozerPitchTaylor ι 1 0 r = P.pitch := by
    have he : boozerPitchTaylor ι 1 0 r = C (ι 0)+C (f₂ ι)*(uPoly^2+vPoly^2) := by
      simp only [boozerPitchTaylor,f₂,radiusSquaredPolynomial,one_mul,mul_zero,zero_div,sub_zero]
    rw [he,hPitch,hShear]
    simp [P,circularTargets,hw]
  have hStrength' : diskTaylor (b ∘ transverseSlice 0) 3 = S := by
    rw [hStrength,hMean,hCubic]
    simp [S,L,Q,H,x,outwardPressureParameters,add_assoc]
  have hBeta' : diskTaylor (β ∘ transverseSlice 0) 2 = D := by
    rw [hBeta]
    dsimp only [D]
    rw [hw]
    rfl
  have hI₂ : f₂ I = x.currentTwo := hCurrent
  have hI₄ : f₄ I = x.currentFour := hCurrent₄
  have hRaw : boozerGeometricTargetsTaylor ι I G β b 1 0 r = R₀ := by
    have he : boozerGeometricTargetsTaylor ι I G β b 1 0 r =
        boozerTargetsFromRadialCoefficients 1 (ι 0) (f₂ ι) (f₂ I) (f₄ I) 1 (f₂ G) (f₄ G) 1
          (diskTaylor (β ∘ transverseSlice 0) 2) (diskTaylor (b ∘ transverseSlice 0) 3) := by
      simpa only [one_mul,Function.comp_def,f₂,f₄,hG₀,hb₀,inv_one] using
        (boozerTargetsFromRadialCoefficients_actual ι I G β b 1 0 r).symm
    rw [he,hShear,hI₂,hI₄,hStrength',hBeta',hPitch,← hw]
  have hE (j : Fin 4) : MvPolynomial.map E (R j) = MvPolynomial.map Complex.ofRealHom (R₀ j) := by
    rw [← hRaw]
    exact hR j
  obtain ⟨J₀,S₀,U₀,V₀,hJ,hS,hU,hV,hJ₀,hS₀,hU₀,hV₀⟩ :=
    outwardPressureReferenceTargets_of_radialCoefficients c t (f₂ G) (f₄ G) hFlux
  refine ⟨?_,J₀,S₀,U₀,V₀,?_,?_,?_,?_,hJ₀,hS₀,hU₀,hV₀⟩
  · rw [← MvPolynomial.map_map,hW,hW₀,MvPolynomial.map_map,circularTargets_map_pitch,RingHom.comp_id]
    exact (outwardPressureTargets_match_modal c t).1
  · exact (hE 0).symm ▸ hJ
  · exact (hE 1).symm ▸ hS
  · exact (hE 2).symm ▸ hU
  · exact (hE 3).symm ▸ hV

end

end GarrenBoozer.Pressure
