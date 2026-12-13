import GarrenBoozer.Generic.PhysicalAngularRigidity
import GarrenBoozer.Geometry.CircularAxisFourier

namespace GarrenBoozer.Generic

open NearAxis Geometry Set Filter Matrix Pressure
open scoped Topology

noncomputable section

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
local notation "Angle" => AddCircle (2*Real.pi)
local notation "A" => AngularAmplitude (2*Real.pi)
local notation "B" => constantBackgroundAmplitudes (2*Real.pi)

/-- On a regular frequency chart, the normalized retained angular
equations leave the displacement of the actual circular axis rigid up
to a radius variation and a periodic reparametrization. The curvature
and torsion entering the modal equations are evaluated on that axis. -/
theorem CircularFrequencyChart.physicalAxisDisplacement_of_compactFamily
    (chart : CircularFrequencyChart) (x : CircularParameters ℝ) (y : CircularCompletion ℝ)
    (hx : x.Regular) (n : ℕ) (hDegree : (chart.modulus x y 1).natDegree = n+1)
    (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0) (hNorm : chart.canonicalCoordinateDet x y hx n h₀ ≠ 0)
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} (hs : IsOpen s) (hRef : (0 : ℝ) ∈ s)
    {X : ℝ → Vec3 ℝ → Vec3 ℝ} (hX : CompactSpatialDerivativeTraces K s 3 X)
    (hK : ∀ φ ∈ Icc (0 : ℝ) (2*Real.pi), transverseSlice φ 0 ∈ K)
    (hChart : ∀ δ ∈ s, ∀ φ, ContDiffAt ℝ 3 (X δ) (transverseSlice φ 0))
    (hPer : ∀ δ ∈ s, ∀ φ : ℝ,
      (fun z => X δ ((2*Real.pi) • basisPhi+z)) =ᶠ[𝓝 (transverseSlice φ 0)] X δ)
    (hInv : ∀ δ ∈ s, ∀ φ, (fderiv ℝ (X δ) (transverseSlice φ 0)).IsInvertible)
    (hCurv : ∀ δ ∈ s, ∀ φ, let v := deriv (curveAxisTangent (diskAxisCurve (X δ))) φ; 0 < v ⬝ᵥ v)
    (hAxis : diskAxisCurve (X 0) = circleRadial)
    (κ τ : uniformTraceFunctions (X := Angle) 0)
    (hEval : ∀ δ ∈ s, ∀ φ : ℝ,
      let E := parameterTraceEvaluation 0 δ (φ : Angle)
      E κ = (curveAxisCurvature (diskAxisCurve (X δ)) φ : ℂ) ∧
      E τ = (curveAxisTorsion (diskAxisCurve (X δ)) φ : ℂ))
    (g : RetainedGeometricJet A) (hRows : g.Compatible) (hBack : g.CoefficientsIn B)
    (hShape : CircularPhysicalShape g.data g.speed g.curvature g.torsion)
    (hκ : g.curvature = uniformParameterAmplitudeHom 0 κ)
    (hτ : g.torsion = uniformParameterAmplitudeHom 0 τ)
    (hSpeed₁ : ∀ θ : Angle, g.speed.linear θ = g.speed.linear 0)
    (hSpeed₂ : ∀ θ : Angle, g.speed.quadratic θ = g.speed.quadratic 0)
    (hP : CircularAngularReferenceProfiles x y g) :
    ∃ (translation angularVelocity : Vec3 ℝ) (radiusVariation : ℝ) (reparameterization : ℝ → ℝ),
      ContDiff ℝ 3 reparameterization ∧ Function.Periodic reparameterization (2*Real.pi) ∧
      ∀ φ, deriv (fun δ => diskAxisCurve (X δ) φ) 0 =
        translation+angularVelocity ⨯₃ circleRadial φ+
          radiusVariation • circleRadial φ+reparameterization φ • circleTangent φ := by
  have hNear : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ s := hs.mem_nhds hRef
  have hTrace (φ : ℝ) : CompactSpatialDerivativeTracesAt 3 (fun δ => diskAxisCurve (X δ)) 0 φ :=
    compactDiskAxisTraces_of_periodicFamily hX hs hRef φ hK hChart hPer
  have hRegular (φ : ℝ) : ∀ᶠ δ in 𝓝 (0 : ℝ),
      0 < deriv (diskAxisCurve (X δ)) φ ⬝ᵥ deriv (diskAxisCurve (X δ)) φ ∧
      0 < deriv (curveAxisTangent (diskAxisCurve (X δ))) φ ⬝ᵥ deriv (curveAxisTangent (diskAxisCurve (X δ))) φ :=
    hNear.mono (fun δ hd =>
      ⟨diskAxisCurve_positiveSpeed ((hChart δ hd φ).differentiableAt (by norm_num)) (hInv δ hd φ),
        hCurv δ hd φ⟩)
  have hPeriod : ∀ᶠ δ in 𝓝 (0 : ℝ), Function.Periodic (diskAxisCurve (X δ)) (2*Real.pi) := by
    refine hNear.mono (fun δ hd φ => ?_)
    have he := (hPer δ hd φ).eq_of_nhds
    change X δ ((2*Real.pi) • basisPhi+transverseSlice φ 0) = X δ (transverseSlice φ 0) at he
    simpa only [diskAxisCurve,transverseSlice,map_zero,zero_add,add_smul,add_comm (φ • basisPhi)] using he
  apply curveAxis_displacement_rigid_decomposition_of_modes hAxis hTrace hRegular hPeriod κ.property τ.property
    (hNear.mono (fun δ hd φ => (hEval δ hd φ).1)) (hNear.mono (fun δ hd φ => (hEval δ hd φ).2))
  intro m hm
  have h := chart.physicalAngular_mixedRigidity x y hx n hDegree h₀ hNorm
    g hRows hBack hShape hSpeed₁ hSpeed₂ hP m hm
  rw [hκ,hτ] at h
  exact h

end
end GarrenBoozer.Generic
