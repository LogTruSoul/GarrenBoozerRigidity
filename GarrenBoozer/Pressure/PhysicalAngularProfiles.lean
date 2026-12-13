import GarrenBoozer.Pressure.AngularReference
import GarrenBoozer.NearAxis.BoozerProfileAxis

namespace GarrenBoozer.Pressure

open Geometry NearAxis MvPolynomial Filter
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

local notation "Angle" => AddCircle (2*Real.pi)
local notation "U" => uniformTraceFunctions (X := Angle)

/-- Transfer an actual angularly constant polynomial profile and its
reference value into the angular parameter jet. -/
theorem circularReferenceProfile_of_real_evaluations {δ₀ : ℝ}
    (F : DiskPolynomial (U δ₀)) (p : ℝ → DiskPolynomial ℝ)
    (h : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : Angle)) F =
        MvPolynomial.map Complex.ofRealHom (p δ)) :
    CircularReferenceProfile (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) F)
      (MvPolynomial.map (AmplitudeTwo.scalar.comp Complex.ofRealHom) (p δ₀)) := by
  apply circularReferenceProfile_of_uniform_trace
  · filter_upwards [h] with δ hδ θ
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact (hδ φ).trans (hδ 0).symm
  · rw [← MvPolynomial.map_map, ← MvPolynomial.map_map]
    exact congrArg (MvPolynomial.map AmplitudeTwo.scalar) (h.self_of_nhds 0)

/-- The reference value of a uniform Taylor trace is simply its
evaluation at the reference parameter and reference angle. -/
theorem angularReferenceValue_of_uniformPolynomial {δ₀ : ℝ} (F : DiskPolynomial (U δ₀)) :
    MvPolynomial.map angularReferenceValue (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) F) =
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ₀ (0 : Angle)) F := by
  rw [MvPolynomial.map_map]
  rfl

/-- Constancy of the actual angular profile implies constancy of all
three parameter coefficients, including the background coefficient. -/
theorem circularProfile_background_of_uniform_evaluations {δ₀ : ℝ}
    (F : DiskPolynomial (U δ₀))
    (h : ∀ᶠ δ in 𝓝 δ₀, ∀ θ : Angle,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) F =
        MvPolynomial.map (parameterTraceEvaluation δ₀ δ (0 : Angle)) F) :
    ∀ j, (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) F).coeff j ∈
      constantBackgroundAmplitudes (2*Real.pi) := by
  intro j θ
  have he := congrArg (fun P : DiskPolynomial ℂ => P.coeff j) (h.self_of_nhds θ)
  change ((MvPolynomial.map (uniformParameterAmplitudeHom δ₀) F).coeff j).constant θ =
    ((MvPolynomial.map (uniformParameterAmplitudeHom δ₀) F).coeff j).constant 0
  rw [coeff_map]
  change parameterTraceEvaluation δ₀ δ₀ θ (F.coeff j) =
    parameterTraceEvaluation δ₀ δ₀ (0 : Angle) (F.coeff j)
  simpa only [coeff_map] using he

/-- Actual strength and radial covector Taylor profiles which are
angularly constant produce four angularly constant geometric targets
in the uniform trace ring. -/
theorem physicalAngularTargets_of_constant_jets {δ₀ : ℝ}
    {ι I G : ℝ → ℝ → ℝ} {β b : ℝ → Vec3 ℝ → ℝ} {B₀ : ℝ → ℝ} (a : ℝ)
    (R : Fin 4 → DiskPolynomial (U δ₀))
    (hEval : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ, ∀ j,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : Angle)) (R j) =
        MvPolynomial.map Complex.ofRealHom
          (boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) φ a j))
    (hβ : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      diskTaylor (β δ ∘ transverseSlice φ) 2 = diskTaylor (β δ ∘ transverseSlice 0) 2)
    (hb : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      diskTaylor (b δ ∘ transverseSlice φ) 3 = diskTaylor (b δ ∘ transverseSlice 0) 3) :
    ∀ j, CircularReferenceProfile (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) (R j))
      (MvPolynomial.map (AmplitudeTwo.scalar.comp Complex.ofRealHom)
        (boozerGeometricTargetsTaylor (ι δ₀) (I δ₀) (G δ₀) (β δ₀) (b δ₀) (B₀ δ₀) 0 a j)) := by
  intro j
  apply circularReferenceProfile_of_real_evaluations
  filter_upwards [hEval,hβ,hb] with δ hδ hβδ hbδ φ
  rw [hδ φ j]
  simp only [boozerGeometricTargetsTaylor,hβδ φ,hbδ φ]

end

end GarrenBoozer.Pressure
