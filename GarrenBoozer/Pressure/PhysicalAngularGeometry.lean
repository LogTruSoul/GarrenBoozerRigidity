import GarrenBoozer.Geometry.StaticCircularPhysicalJet
import GarrenBoozer.NearAxis.FrenetFourierCoefficients
import GarrenBoozer.NearAxis.RetainedAmplitudeGeometry

namespace GarrenBoozer.Pressure

open Geometry NearAxis MvPolynomial Filter Matrix
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

local notation "Angle" => AddCircle (2*Real.pi)
local notation "U" => uniformTraceFunctions (X := Angle)
local notation "A" => AngularAmplitude (2*Real.pi)
local notation "Refs" => constantBackgroundAmplitudes (2*Real.pi)

/-- The geometric facts shared by the exact-QA and prescribed-strength
pressure families. The trace records the actual third-order Frenet data. -/
structure CircularPhysicalShape (q : DiskJetData A) (L κ τ : A) : Prop where
  shapeOrder : q.VanishesBelow 1
  shapeDegree : ∀ i, (q.shape i).totalDegree ≤ 3
  shapeBackground : ∀ i e, (q.shape i).coeff e ∈ Refs
  derivativeBackground : ∀ i e, (q.toroidal i).coeff e ∈ Refs
  speedBackground : ∀ θ : Angle, L.constant θ = 1
  curvatureBackground : ∀ θ : Angle, κ.constant θ = 1
  torsionBackground : ∀ θ : Angle, τ.constant θ = 0
  tiltReference : ((q.partial 0 1).coeff 0).constant 0 = 0
  curvatureReal : ∀ θ : Angle, Complex.conjLIE (κ.linear θ) = κ.linear θ
  torsionReal : ∀ θ : Angle, Complex.conjLIE (τ.linear θ) = τ.linear θ
  angularCoefficients : ∀ (i : Fin 3) (e : Fin 2 →₀ ℕ),
    let p := (q.shape i).coeff e
    let pφ := (q.toroidal i).coeff e
    pφ.constant 0 = 0 ∧ ∀ m : ℤ,
      fourierCoefficientCLM m pφ.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear ∧
      fourierCoefficientCLM m pφ.quadratic = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.quadratic

/-- Extract the physical circular geometry independently of whether
the higher variations of field strength preserve QA. -/
theorem circularPhysicalShape_of_traces
    {X : ℝ → Vec3 ℝ → Vec3 ℝ} {s : Set ℝ} {δ₀ : ℝ} (hs : IsOpen s) (hδ₀ : δ₀ ∈ s)
    (Q : DiskJetData (U δ₀)) (L κ τ : U δ₀)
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
    (hTilt : let axis := diskAxisCurve (X δ₀)
      let frame θ := ![curveAxisNormal axis θ,curveAxisBinormal axis θ,curveAxisTangent axis θ]
      let q := (actualDiskJetData (physicalFrameOffsets (X δ₀) axis frame) 0).truncateShapeCubic
      (q.partial 0 1).coeff 0 = 0) :
    let f := uniformParameterAmplitudeHom (X := Angle) δ₀
    (Q.map f).VanishesBelow 1 ∧
      CircularPhysicalShape (Q.truncateShapeCubic.map f) (f L) (f κ) (f τ) := by
  intro f
  let frame δ θ := ![curveAxisNormal (diskAxisCurve (X δ)) θ,
    curveAxisBinormal (diskAxisCurve (X δ)) θ,curveAxisTangent (diskAxisCurve (X δ)) θ]
  let shape := Q.truncateShapeCubic.map f
  have hOrder : (Q.map f).VanishesBelow 1 := by
    apply uniformAmplitude_diskJet_vanishesBelow_one hs hδ₀
    intro δ hδ φ
    rw [(hEval δ hδ φ).1]
    have ho := diskAxisJetData_vanishesBelow (frame δ) φ
      ((hChart δ hδ φ).differentiableAt (by norm_num)) (hFrame δ hδ φ)
    let qδ := actualDiskJetData (physicalFrameOffsets (X δ) (diskAxisCurve (X δ)) (frame δ)) φ
    change (qδ.map Complex.ofRealHom).VanishesBelow 1
    change qδ.VanishesBelow 1 at ho
    intro i
    constructor <;> intro j hj
    · simp only [DiskJetData.map,coeff_map,(ho i).1 j hj,map_zero]
    · simp only [DiskJetData.map,coeff_map,(ho i).2 j hj,map_zero]
  have hTrunc : (Q.map f).truncateShapeCubic = shape := by
    simp only [shape,DiskJetData.truncateShapeCubic,DiskJetData.map,diskPolynomial_map_truncate]
  obtain ⟨hReference,hShape,hToroidal,hInvariants⟩ :=
    uniformStaticCircularPhysicalJet_of_equivariance hAxis hEquiv hDiff Q L κ τ
      (fun φ => hEval δ₀ hδ₀ φ)
  refine ⟨hOrder,⟨?_,?_,hShape,hToroidal,fun θ => (hInvariants θ).1,
    fun θ => (hInvariants θ).2.1,fun θ => (hInvariants θ).2.2,?_,?_,?_,?_⟩⟩
  · change shape.VanishesBelow 1
    rw [← hTrunc]
    exact DiskJetData.truncateShapeCubic_vanishesBelow hOrder
  · intro i
    change (MvPolynomial.map f (truncate 3 (Q.shape i))).totalDegree ≤ 3
    rw [diskPolynomial_map_truncate]
    exact truncate_totalDegree_le _ _
  · change angularReferenceValue ((shape.partial 0 1).coeff 0) = 0
    rw [← DiskJetData.coeff_map_partial,hReference,DiskJetData.coeff_map_partial,hTilt,map_zero]
  · intro θ
    apply uniformParameterAmplitudeHom_linear_conj
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    filter_upwards [hs.mem_nhds hδ₀] with δ hδ
    change Complex.conjLIE (parameterTraceEvaluation δ₀ δ (φ : Angle) κ) =
      parameterTraceEvaluation δ₀ δ (φ : Angle) κ
    rw [(hEval δ hδ φ).2.2.1]
    simp
  · intro θ
    apply uniformParameterAmplitudeHom_linear_conj
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    filter_upwards [hs.mem_nhds hδ₀] with δ hδ
    change Complex.conjLIE (parameterTraceEvaluation δ₀ δ (φ : Angle) τ) =
      parameterTraceEvaluation δ₀ δ (φ : Angle) τ
    rw [(hEval δ hδ φ).2.2.2]
    simp
  · intro i j
    refine ⟨?_,?_⟩
    · change angularReferenceValue ((shape.toroidal i).coeff j) = 0
      obtain ⟨_,_,_,_,_,_,_,_,hStatic,_,_,_⟩ :=
        staticCircularPhysicalJet_of_equivariance hAxis hEquiv hDiff 0
      have hh := congrArg (fun r : DiskJetData ℂ => (r.toroidal i).coeff j) hReference
      simpa [shape,DiskJetData.map,coeff_map,hStatic] using hh
    · intro m
      exact uniformFrenetOffsets_fourierCoefficients hs hδ₀ hChart hFrame Q
        (fun δ hδ φ => (hEval δ hδ φ).1) i j m

/-- Restrict the actual shape coefficients without changing their
retained order or their reference tilt. -/
theorem CircularPhysicalShape.restrict_data (g : RetainedGeometricJet A)
    (h : CircularPhysicalShape g.data g.speed g.curvature g.torsion)
    (subring : Subring A) (hg : g.CoefficientsIn subring) :
    let r := g.restrict subring hg
    r.data.VanishesBelow 1 ∧
      (subring.subtype ((r.data.partial 0 1).coeff 0)).constant 0 = 0 := by
  intro r
  have he : r.data.map subring.subtype = g.data :=
    congrArg RetainedGeometricJet.data (g.map_restrict subring hg)
  have hOrder := h.shapeOrder
  rw [← he] at hOrder
  refine ⟨?_,?_⟩
  · intro i
    constructor <;> intro e he' <;> apply Subtype.ext
    · change subring.subtype ((r.data.shape i).coeff e) = 0
      simpa only [DiskJetData.map,coeff_map] using (hOrder i).1 e he'
    · change subring.subtype ((r.data.toroidal i).coeff e) = 0
      simpa only [DiskJetData.map,coeff_map] using (hOrder i).2 e he'
  · rw [← DiskJetData.coeff_map_partial,he]
    exact h.tiltReference

end

end GarrenBoozer.Pressure
