import GarrenBoozer.Pressure.CircularAngularAssembly
import GarrenBoozer.Pressure.PhysicalAngularProfiles
import GarrenBoozer.Pressure.PhysicalAngularGeometry

namespace GarrenBoozer.Pressure

open Geometry NearAxis MvPolynomial Filter Matrix
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

local notation "Angle" => AddCircle (2*Real.pi)
local notation "U" => uniformTraceFunctions (X := Angle)
local notation "A" => AngularAmplitude (2*Real.pi)

private theorem angularProfile_variations {δ₀ : ℝ}
    (P : DiskPolynomial (U δ₀))
    (h : ∀ᶠ δ in 𝓝 δ₀, ∀ θ : Angle,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) P =
        MvPolynomial.map (parameterTraceEvaluation δ₀ δ 0) P) :
    let p := MvPolynomial.map (uniformParameterAmplitudeHom δ₀) P
    ∀ j, (∀ θ, (p.coeff j).linear θ = (p.coeff j).linear 0) ∧
      (∀ θ, (p.coeff j).quadratic θ = (p.coeff j).quadratic 0) := by
  have hr : CircularReferenceProfile (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) P)
      (MvPolynomial.map (AmplitudeTwo.scalar.comp (parameterTraceEvaluation δ₀ δ₀ (0 : Angle))) P) :=
    circularReferenceProfile_of_uniform_trace P _ h rfl
  intro p j
  exact hr.axisymmetric j

/-- Uniform traces of a true Frenet shape, their actual toroidal
derivatives and the normalized scalar target traces give one retained
angular pressure jet. No support condition is imposed on the shape. -/
theorem circularPressureAngularJet_of_physicalTraces (c t : ℝ)
    {X : ℝ → Vec3 ℝ → Vec3 ℝ} {s : Set ℝ} {δ₀ : ℝ} (hs : IsOpen s) (hδ₀ : δ₀ ∈ s)
    (Q : DiskJetData (U δ₀)) (L κ τ : U δ₀) (W : DiskPolynomial (U δ₀))
    (R : Fin 4 → DiskPolynomial (U δ₀))
    (hAxis : diskAxisCurve (X δ₀) = circleRadial)
    (hEquiv : ∀ᶠ w : Transverse in 𝓝 0, ∀ φ : ℝ,
      X δ₀ (transverseSlice φ w) = toroidalRotation φ (X δ₀ (transverseSlice 0 w)))
    (hDiff : ∀ᶠ w : Transverse in 𝓝 0, ∀ φ : ℝ,
      DifferentiableAt ℝ (X δ₀) (transverseSlice φ w))
    (hChart : ∀ δ ∈ s, ∀ φ, ContDiffAt ℝ 4 (X δ) (transverseSlice φ 0))
    (hFrame : ∀ δ ∈ s, ∀ φ, ∀ i : Fin 3,
      DifferentiableAt ℝ
        (fun t => (![curveAxisNormal (diskAxisCurve (X δ)) t,curveAxisBinormal (diskAxisCurve (X δ)) t,
          curveAxisTangent (diskAxisCurve (X δ)) t] : Fin 3 → Vec3 ℝ) i) φ)
    (hEval : ∀ δ ∈ s, ∀ φ : ℝ,
      let axis := diskAxisCurve (X δ)
      let frame θ := ![curveAxisNormal axis θ,curveAxisBinormal axis θ,curveAxisTangent axis θ]
      let q := actualDiskJetData (physicalFrameOffsets (X δ) axis frame) φ
      let E := parameterTraceEvaluation δ₀ δ (φ : Angle)
      Q.map E = q.map Complex.ofRealHom ∧ E L = (curveAxisSpeed axis φ : ℂ) ∧
      E κ = (curveAxisCurvature axis φ : ℂ) ∧ E τ = (curveAxisTorsion axis φ : ℂ))
    (hSpeed : ∀ᶠ δ in 𝓝 δ₀, ∀ θ : Angle, L.val δ θ = L.val δ 0)
    (hPitchConst : ∀ᶠ δ in 𝓝 δ₀, ∀ θ : Angle,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) W =
        MvPolynomial.map (parameterTraceEvaluation δ₀ δ 0) W)
    (hRConst : ∀ j, ∀ᶠ δ in 𝓝 δ₀, ∀ θ : Angle,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) (R j) =
        MvPolynomial.map (parameterTraceEvaluation δ₀ δ 0) (R j))
    (hPitchRef : MvPolynomial.map (AmplitudeTwo.scalar.comp (parameterTraceEvaluation δ₀ δ₀ (0 : Angle))) W =
      circularPressureModalPitch c)
    (J₀ S₀ U₀ V₀ : DiskPolynomial ℂ)
    (hRef : let f := parameterTraceEvaluation δ₀ δ₀ (0 : Angle)
      JetEq 2 (MvPolynomial.map f (R 0)) J₀ ∧ JetEq 3 (MvPolynomial.map f (R 1)) S₀ ∧
        JetEq 3 (MvPolynomial.map f (R 2)) U₀ ∧ JetEq 3 (MvPolynomial.map f (R 3)) V₀)
    (hJ₀ : MvPolynomial.map AmplitudeTwo.scalar J₀ = circularPressureModalJacobian c)
    (hS₀ : MvPolynomial.map AmplitudeTwo.scalar S₀ = circularPressureModalMetric c t)
    (hU₀ : MvPolynomial.map AmplitudeTwo.scalar U₀ = circularPressureModalCovariantU c)
    (hV₀ : MvPolynomial.map AmplitudeTwo.scalar V₀ = circularPressureModalCovariantV c)
    (hTilt : let axis := diskAxisCurve (X δ₀)
      let frame θ := ![curveAxisNormal axis θ,curveAxisBinormal axis θ,curveAxisTangent axis θ]
      let q := (actualDiskJetData (physicalFrameOffsets (X δ₀) axis frame) 0).truncateShapeCubic
      (q.partial 0 1).coeff 0 = 0)
    (hRows : let f := uniformParameterAmplitudeHom (X := Angle) δ₀
      let v := Q.map f
      JetEq 2 (v.rawJacobian (f L) (f κ) (f τ) (MvPolynomial.map f (R 0))) 0 ∧
      JetEq 3 (v.rawMetric (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 1))) 0 ∧
      JetEq 3 (v.rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 2)) 0) 0 ∧
      JetEq 3 (v.rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f W) (MvPolynomial.map f (R 3)) 1) 0) :
    let f := uniformParameterAmplitudeHom (X := Angle) δ₀
    ∃ a : CircularPressureAngularJet c t,
      a.jet.data = Q.truncateShapeCubic.map f ∧ a.jet.curvature = f κ ∧ a.jet.torsion = f τ := by
  intro f
  let shape := Q.truncateShapeCubic.map f
  let q : RetainedGeometricJet A := ⟨shape,f L,f κ,f τ,MvPolynomial.map f W,
    MvPolynomial.map f (R 2),MvPolynomial.map f (R 3),MvPolynomial.map f (R 1),
    MvPolynomial.map f (R 0)⟩
  obtain ⟨hOrder,hGeo⟩ := circularPhysicalShape_of_traces hs hδ₀ Q L κ τ hAxis hEquiv
    hDiff hChart hFrame hEval hTilt
  have hTrunc : (Q.map f).truncateShapeCubic = shape := by
    simp only [shape,DiskJetData.truncateShapeCubic,DiskJetData.map,diskPolynomial_map_truncate]
  obtain ⟨hj,hm,ha,hv⟩ := hRows
  have hComp : q.Compatible := by
    change (⟨shape,f L,f κ,f τ,MvPolynomial.map f W,MvPolynomial.map f (R 2),MvPolynomial.map f (R 3),
      MvPolynomial.map f (R 1),MvPolynomial.map f (R 0)⟩ : RetainedGeometricJet A).Compatible
    rw [← hTrunc]
    exact retainedGeometricJet_of_raw_rows hOrder (f L) (f κ) (f τ)
      (MvPolynomial.map f W) (MvPolynomial.map f (R 0)) (MvPolynomial.map f (R 1))
      (MvPolynomial.map f (R 2)) (MvPolynomial.map f (R 3)) hj hm ha hv
  have hBack : q.CoefficientsIn (constantBackgroundAmplitudes (2*Real.pi)) :=
    ⟨hGeo.shapeBackground,hGeo.derivativeBackground,
      fun θ => (hGeo.speedBackground θ).trans (hGeo.speedBackground 0).symm,
      fun θ => (hGeo.curvatureBackground θ).trans (hGeo.curvatureBackground 0).symm,
      fun θ => (hGeo.torsionBackground θ).trans (hGeo.torsionBackground 0).symm,
      circularProfile_background_of_uniform_evaluations W hPitchConst,
      circularProfile_background_of_uniform_evaluations (R 2) (hRConst 2),
      circularProfile_background_of_uniform_evaluations (R 3) (hRConst 3),
      circularProfile_background_of_uniform_evaluations (R 1) (hRConst 1),
      circularProfile_background_of_uniform_evaluations (R 0) (hRConst 0)⟩
  have hSpeedVar : (∀ θ : Angle, (f L).linear θ = (f L).linear 0) ∧
      (∀ θ : Angle, (f L).quadratic θ = (f L).quadratic 0) :=
    ⟨fun θ => congrArg AmplitudeTwo.linear (uniformParameterAmplitudeHom_angleIndependent L 0 hSpeed θ),
      fun θ => congrArg AmplitudeTwo.quadratic (uniformParameterAmplitudeHom_angleIndependent L 0 hSpeed θ)⟩
  obtain ⟨hJ,hS,hU,hV⟩ := hRef
  have hPitch := circularReferenceProfile_of_uniform_trace W _ hPitchConst hPitchRef
  obtain ⟨a,hd,hk,ht⟩ := circularPressureAngularJet_of_reference_jets c t q hComp hBack
    hGeo.shapeOrder hGeo.shapeDegree (hGeo.speedBackground 0) hSpeedVar
    (hGeo.curvatureBackground 0) (hGeo.torsionBackground 0) hGeo.tiltReference
    hGeo.curvatureReal hGeo.torsionReal
    hPitch J₀ S₀ U₀ V₀
    (by simpa only [q,f,angularReferenceValue_of_uniformPolynomial] using hJ)
    (by simpa only [q,f,angularReferenceValue_of_uniformPolynomial] using hS)
    (by simpa only [q,f,angularReferenceValue_of_uniformPolynomial] using hU)
    (by simpa only [q,f,angularReferenceValue_of_uniformPolynomial] using hV)
    (angularProfile_variations (R 0) (hRConst 0)) (angularProfile_variations (R 1) (hRConst 1))
    (angularProfile_variations (R 2) (hRConst 2)) (angularProfile_variations (R 3) (hRConst 3))
    hJ₀ hS₀ hU₀ hV₀ hGeo.angularCoefficients
  exact ⟨a,hd,hk,ht⟩

end

end GarrenBoozer.Pressure
