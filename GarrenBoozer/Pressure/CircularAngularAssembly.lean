import GarrenBoozer.Pressure.AngularReference
import GarrenBoozer.NearAxis.RetainedOfRawGeometry

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

local notation "W" => AngularAmplitude (2*Real.pi)
local notation "Refs" => constantBackgroundAmplitudes (2*Real.pi)
local notation "Angle" => AddCircle (2*Real.pi)

private def profilesConstantInVariations (p : DiskPolynomial W) : Prop :=
    ∀ j, (∀ θ : Angle, (p.coeff j).linear θ = (p.coeff j).linear 0) ∧
      (∀ θ : Angle, (p.coeff j).quadratic θ = (p.coeff j).quadratic 0)

/-- A retained physical model gives the pressure Fourier equations
using any scalar reference representatives that agree at the orders
the geometry actually uses. Shape and curvature data are preserved. -/
theorem circularPressureAngularJet_of_reference_jets (c t : ℝ)
    (q : RetainedGeometricJet W) (hComp : q.Compatible) (hBack : q.CoefficientsIn Refs)
    (hShape : q.data.VanishesBelow 1) (hDegree : ∀ i, (q.data.shape i).totalDegree ≤ 3)
    (hL : q.speed.constant 0 = 1)
    (hLVar : (∀ θ : Angle, q.speed.linear θ = q.speed.linear 0) ∧
      (∀ θ : Angle, q.speed.quadratic θ = q.speed.quadratic 0))
    (hκ : q.curvature.constant 0 = 1) (hτ : q.torsion.constant 0 = 0)
    (hTilt : ((q.data.partial 0 1).coeff 0).constant 0 = 0)
    (hRealκ : ∀ θ : Angle, Complex.conjLIE (q.curvature.linear θ) = q.curvature.linear θ)
    (hRealτ : ∀ θ : Angle, Complex.conjLIE (q.torsion.linear θ) = q.torsion.linear θ)
    (hPitch : CircularReferenceProfile q.pitch (circularPressureModalPitch c))
    (J₀ S₀ U₀ V₀ : DiskPolynomial ℂ)
    (hJ : JetEq 2 (MvPolynomial.map angularReferenceValue q.jacobian) J₀)
    (hS : JetEq 3 (MvPolynomial.map angularReferenceValue q.metric) S₀)
    (hU : JetEq 3 (MvPolynomial.map angularReferenceValue q.covariantU) U₀)
    (hV : JetEq 3 (MvPolynomial.map angularReferenceValue q.covariantV) V₀)
    (hJV : profilesConstantInVariations q.jacobian)
    (hSV : profilesConstantInVariations q.metric)
    (hUV : profilesConstantInVariations q.covariantU)
    (hVV : profilesConstantInVariations q.covariantV)
    (hJ₀ : MvPolynomial.map AmplitudeTwo.scalar J₀ = circularPressureModalJacobian c)
    (hS₀ : MvPolynomial.map AmplitudeTwo.scalar S₀ = circularPressureModalMetric c t)
    (hU₀ : MvPolynomial.map AmplitudeTwo.scalar U₀ = circularPressureModalCovariantU c)
    (hV₀ : MvPolynomial.map AmplitudeTwo.scalar V₀ = circularPressureModalCovariantV c)
    (hAngular : ∀ (i : Fin 3) (j : Fin 2 →₀ ℕ),
      let p := (q.data.shape i).coeff j
      let pφ := (q.data.toroidal i).coeff j
      pφ.constant 0 = 0 ∧ ∀ m : ℤ,
      fourierCoefficientCLM m pφ.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear ∧
      fourierCoefficientCLM m pφ.quadratic = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.quadratic) :
    ∃ a : CircularPressureAngularJet c t,
      a.jet.data = q.data ∧ a.jet.curvature = q.curvature ∧ a.jet.torsion = q.torsion := by
  let J := replaceAngularReference q.jacobian J₀
  let S := replaceAngularReference q.metric S₀
  let U := replaceAngularReference q.covariantU U₀
  let V := replaceAngularReference q.covariantV V₀
  let r := {q with jacobian := J, metric := S, covariantU := U, covariantV := V}
  have hr : r.Compatible := RetainedGeometricJet.Compatible.replaceTargets hComp J S U V
    (replaceAngularReference_jetEq hJ) (replaceAngularReference_jetEq hS)
    (replaceAngularReference_jetEq hU) (replaceAngularReference_jetEq hV)
  have hRefs : r.CoefficientsIn Refs :=
    ⟨hBack.shape,hBack.angularShape,hBack.speed,hBack.curvature,hBack.torsion,hBack.pitch,
      replaceAngularReference_background U₀ hBack.covariantU,
      replaceAngularReference_background V₀ hBack.covariantV,
      replaceAngularReference_background S₀ hBack.metric,
      replaceAngularReference_background J₀ hBack.jacobian⟩
  have hJRef := circularReferenceProfile_replaceAngularReference (P₀ := J₀) hJV
  have hSRef := circularReferenceProfile_replaceAngularReference (P₀ := S₀) hSV
  have hURef := circularReferenceProfile_replaceAngularReference (P₀ := U₀) hUV
  have hVRef := circularReferenceProfile_replaceAngularReference (P₀ := V₀) hVV
  rw [hJ₀] at hJRef
  rw [hS₀] at hSRef
  rw [hU₀] at hURef
  rw [hV₀] at hVRef
  let a : CircularPressureAngularJet c t :=
    { jet := r
      compatible := hr
      constantBackground := hRefs
      shapeOrder := hShape
      shapeDegree := hDegree
      speedReference := hL
      speedVariation := hLVar
      curvatureReference := hκ
      torsionReference := hτ
      tiltReference := hTilt
      curvatureReal := hRealκ
      torsionReal := hRealτ
      pitchReference := hPitch
      covariantUReference := hURef
      covariantVReference := hVRef
      metricReference := hSRef
      jacobianReference := hJRef
      angularCoefficients := hAngular }
  exact ⟨a,rfl,rfl,rfl⟩

end

end GarrenBoozer.Pressure
