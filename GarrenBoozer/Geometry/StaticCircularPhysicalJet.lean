import GarrenBoozer.Geometry.RawAxisymmetricBoozerReference
import GarrenBoozer.NearAxis.AxisChartJets
import GarrenBoozer.NearAxis.BoozerTargetNaturality
import GarrenBoozer.NearAxis.FrenetOffsetDerivatives
import GarrenBoozer.NearAxis.RetainedOfRawGeometry
import GarrenBoozer.NearAxis.UniformAmplitude

namespace GarrenBoozer.Geometry

open Filter Topology Matrix MvPolynomial NearAxis Set

private theorem unitCircle_tangent_dot_self (t : ℝ) :
    circleTangent t ⬝ᵥ circleTangent t = 1 := by
  simp [circleTangent,dotProduct,Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem unitCircle_radial_dot_self (t : ℝ) :
    circleRadial t ⬝ᵥ circleRadial t = 1 := by
  simp [circleRadial,dotProduct,Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem unitCircle_frenetTangent : curveAxisTangent circleRadial = circleTangent := by
  funext t
  simp [curveAxisTangent,unitCurveVector,curveVectorLength,(hasDerivAt_circleRadial t).deriv,
    unitCircle_tangent_dot_self]

/-- The actual unit circle has unit speed, unit curvature and zero torsion
in the positively oriented angular parameter used by the reference chart. -/
theorem unitCircle_frenet_normalizations (t : ℝ) :
    curveAxisSpeed circleRadial t = 1 ∧
      curveAxisCurvature circleRadial t = 1 ∧ curveAxisTorsion circleRadial t = 0 := by
  have hSpeed (θ : ℝ) : curveAxisSpeed circleRadial θ = 1 := by
    simp [curveAxisSpeed,curveVectorLength,(hasDerivAt_circleRadial θ).deriv,
      unitCircle_tangent_dot_self]
  have hT := unitCircle_frenetTangent
  have hN : curveAxisNormal circleRadial = fun θ => -circleRadial θ := by
    funext θ
    simp [curveAxisNormal,unitCurveVector,curveVectorLength,hT,(hasDerivAt_circleTangent θ).deriv,
      unitCircle_radial_dot_self]
  have hB : curveAxisBinormal circleRadial t = basisPhi := by
    rw [curveAxisBinormal,hT,hN]
    ext i
    fin_cases i <;> simp [circleTangent,circleRadial,cross_apply,basisPhi]
    nlinarith [Real.sin_sq_add_cos_sq t]
  refine ⟨hSpeed t,?_,?_⟩
  · simp [curveAxisCurvature,hT,curveVectorLength,(hasDerivAt_circleTangent t).deriv,
      unitCircle_radial_dot_self,hSpeed]
  · simp [curveAxisTorsion,hB,hN,(hasDerivAt_circleRadial t).deriv,hSpeed,
      circleTangent,dotProduct,Fin.sum_univ_three,basisPhi]

private theorem diskTaylor_eq_zero_of_eventually_zero {f : Transverse → ℝ}
    (h : ∀ᶠ w : Transverse in 𝓝 0, f w = 0) (n : ℕ) : diskTaylor f n = 0 := by
  have h₀ : f =ᶠ[𝓝 0] fun _ => 0 := h
  have hDeriv (k : ℕ) : iteratedFDeriv ℝ k f 0 = 0 := by
    rw [(h₀.iteratedFDeriv ℝ k).eq_of_nhds]
    cases k <;> simp
  simp [diskTaylor,hDeriv,multilinearDiagonalPolynomial]

/-- The reference chart's actual offset Taylor data are independent of
the toroidal angle. The raw transverse order is four and its toroidal
polynomials vanish. -/
theorem staticCircularPhysicalJet_of_equivariance {chart : Vec3 ℝ → Vec3 ℝ}
    (hAxis : diskAxisCurve chart = circleRadial)
    (hChart : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      chart (transverseSlice t w) = toroidalRotation t (chart (transverseSlice 0 w)))
    (hDiff : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      DifferentiableAt ℝ chart (transverseSlice t w)) (t : ℝ) :
    let axis := diskAxisCurve chart
    let frame θ := ![curveAxisNormal axis θ,curveAxisBinormal axis θ,curveAxisTangent axis θ]
    let offsets := physicalFrameOffsets chart axis frame
    let q := actualDiskJetData offsets t
    let q₀ := actualDiskJetData offsets 0
    curveAxisSpeed axis t = 1 ∧ curveAxisCurvature axis t = 1 ∧ curveAxisTorsion axis t = 0 ∧
      q = q₀ ∧ q.toroidal = 0 ∧ q.VanishesBelow 1 ∧
      (∀ i, (q.shape i).totalDegree ≤ 4) ∧
      (∀ i, q.truncateShapeCubic.shape i = diskTaylor (meridionalOffsets offsets 0 i) 3) ∧
      q.truncateShapeCubic.toroidal = 0 ∧ q.truncateShapeCubic.VanishesBelow 1 ∧
      (∀ i, (q.truncateShapeCubic.shape i).totalDegree ≤ 3) ∧
      (∀ i, VanishesBelow 4 (q.shape i - q.truncateShapeCubic.shape i)) := by
  intro axis frame offsets q q₀
  have hAxis' : axis = circleRadial := hAxis
  have hFrame (θ : ℝ) (i : Fin 3) : frame θ i = toroidalRotation θ (frame 0 i) := by
    simp only [frame,hAxis']
    exact unitCircleFrenet_rotates θ i
  have hS (n : ℕ) (θ : ℝ) (i : Fin 3) :
      diskTaylor (meridionalOffsets offsets θ i) n =
        diskTaylor (meridionalOffsets offsets 0 i) n :=
    referenceFrenetOffsetTaylor_constant hChart hFrame n θ i
  have hT (θ : ℝ) : (actualDiskJetData offsets θ).toroidal = 0 := by
    funext i
    change diskTaylor (meridionalOffsetsToroidal offsets θ i) 3 = 0
    apply diskTaylor_eq_zero_of_eventually_zero
    exact (referenceFrenetOffsets_toroidal_zero hChart hFrame hDiff).mono
      (fun _ h => h θ i)
  have hQ : q = q₀ := by
    have hShape : q.shape = q₀.shape := funext (hS 4 t)
    have hToroidal : q.toroidal = q₀.toroidal := (hT t).trans (hT 0).symm
    exact congrArg₂ DiskJetData.mk hShape hToroidal
  have hDiffFrame (i : Fin 3) : DifferentiableAt ℝ (fun θ => frame θ i) t := by
    rw [funext (fun θ => hFrame θ i)]
    exact (hasDerivAt_toroidalRotation t (frame 0 i)).differentiableAt
  have hLow : q.VanishesBelow 1 :=
    diskAxisJetData_vanishesBelow frame t (hDiff.self_of_nhds t) hDiffFrame
  have hCubic (i : Fin 3) : q.truncateShapeCubic.shape i =
      diskTaylor (meridionalOffsets offsets 0 i) 3 := by
    change truncate 3 (diskTaylor (meridionalOffsets offsets t i) 4) = _
    rw [hS 4 t i,truncate_diskTaylor _ (by decide : 3 ≤ 4)]
  obtain ⟨hSpeed,hCurv,hTorsion⟩ := unitCircle_frenet_normalizations t
  rw [hAxis'] at *
  refine ⟨hSpeed,hCurv,hTorsion,hQ,hT t,hLow,fun i => diskTaylor_totalDegree _ 4,
    hCubic,hT t,DiskJetData.truncateShapeCubic_vanishesBelow hLow,?_,?_⟩
  · intro i
    rw [hCubic i]
    exact diskTaylor_totalDegree _ 3
  · intro i a ha
    change (q.shape i - truncate 3 (q.shape i)).coeff a = 0
    simp [coeff_truncate,(by omega : a.degree ≤ 3)]

/-- The on-axis transverse derivative of a retained offset is the
corresponding component of the derivative of the original disk chart.
For the reference tilt, choose the binormal component and the first
transverse coordinate. -/
theorem retainedPhysicalJet_axisPartial {chart : Vec3 ℝ → Vec3 ℝ}
    (axis : ℝ → Vec3 ℝ) (frame : ℝ → Fin 3 → Vec3 ℝ) (t : ℝ)
    (hChart : ContDiffAt ℝ 3 chart (transverseSlice t 0)) (i : Fin 3) (j : Fin 2) :
    (((actualDiskJetData (physicalFrameOffsets chart axis frame) t).truncateShapeCubic).partial j i).coeff 0 =
      frame t i ⬝ᵥ fderiv ℝ chart (transverseSlice t 0) (transverseInclusion (transverseBasis j)) := by
  let f := meridionalOffsets (physicalFrameOffsets chart axis frame) t i
  have hSlice : ContDiffAt ℝ 3 (transverseSlice t) 0 :=
    transverseInclusion.contDiff.contDiffAt.add contDiffAt_const
  have hF : ContDiffAt ℝ 3 (chart ∘ transverseSlice t) 0 := hChart.comp 0 hSlice
  have hFEq : f = fun w => frame t i ⬝ᵥ (chart (transverseSlice t w)-axis t) := by
    funext w
    simp [f,meridionalOffsets,physicalFrameOffsets,transverseSlice_coordinates]
  have hf : ContDiffAt ℝ 3 f 0 := by
    rw [hFEq]
    have hComp := contDiffAt_pi.mp (hF.sub (contDiffAt_const (c := axis t)))
    simp only [dotProduct]
    exact ContDiffAt.sum (fun k _ => contDiffAt_const.mul (hComp k))
  change (pderiv j (truncate 3 (diskTaylor f 4))).coeff 0 = _
  rw [truncate_diskTaylor _ (by decide : 3 ≤ 4)]
  have hfg : ContDiffAt ℝ ((2 : WithTop ℕ∞)+1) f 0 := by norm_num; exact hf
  rw [← diskTaylor_transversePartial (n := 2) hfg j,diskTaylor_coeff_zero]
  have hChart₁ : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) chart (transverseSlice t 0) :=
    hChart.of_le (by norm_num)
  have hCoeff := physicalFrameOffsets_iteratedFDeriv
    axis frame t i 1 (by decide) hChart₁ (fun _ => transverseBasis j)
  simpa only [f,transversePartial,iteratedFDeriv_one_apply] using hCoeff

/-- For the original static axisymmetric reference, the physical
Boozer rows give compatibility of its actual retained circular jet. -/
theorem retainedStaticCircularPhysicalJet_of_axisChart {B chart : Vec3 ℝ → Vec3 ℝ}
    {p b β : Vec3 ℝ → ℝ} {ι I G P : ℝ → ℝ}
    (hAxis : diskAxisCurve chart = circleRadial)
    (hEquiv : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      chart (transverseSlice t w) = toroidalRotation t (chart (transverseSlice 0 w)))
    (hDiff : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      DifferentiableAt ℝ chart (transverseSlice t w))
    (B₀ N a : ℝ) (hB₀ : 0 < B₀) (ha : 0 < a)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hI : ContDiffOn ℝ 2 I (Icc 0 (B₀*a/2)))
    (hG : ContDiffOn ℝ 2 G (Icc 0 (B₀*a/2)))
    (hB : ContinuousAt B (chart (transverseSlice 0 0))) (hb₀ : b (transverseSlice 0 0) ≠ 0)
    (hβ : ContDiffAt ℝ 2 β (transverseSlice 0 0)) (hb : ContDiffAt ℝ 3 b (transverseSlice 0 0))
    (hChart : ∀ t, ContDiffAt ℝ 4 chart (transverseSlice t 0))
    (hInv : ∀ t, (fderiv ℝ chart (transverseSlice t 0)).IsInvertible)
    (hTube : ∀ w : Transverse, w ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ∃ χ rad, BoozerEquilibriumAt B chart p b β χ rad ι I G P (transverseSlice 0 (r • w)) B₀ N) :
    let axis := diskAxisCurve chart
    let frame t := ![curveAxisNormal axis t,curveAxisBinormal axis t,curveAxisTangent axis t]
    let q := (actualDiskJetData (physicalFrameOffsets chart axis frame) 0).truncateShapeCubic
    let W := boozerPitchTaylor ι B₀ N a
    let R := boozerGeometricTargetsTaylor ι I G β b B₀ 0 a
    q.VanishesBelow 1 ∧ q.toroidal = 0 ∧ (∀ i, (q.shape i).totalDegree ≤ 3) ∧
      (⟨q,1,1,0,W,R 2,R 3,R 1,R 0⟩ : RetainedGeometricJet ℝ).Compatible := by
  intro axis frame q W R
  have hCurv (t : ℝ) : let v := deriv (curveAxisTangent axis) t; 0 < v ⬝ᵥ v := by
    have h : axis = circleRadial := hAxis
    change 0 < deriv (curveAxisTangent axis) t ⬝ᵥ deriv (curveAxisTangent axis) t
    rw [h,unitCircle_frenetTangent,(hasDerivAt_circleTangent t).deriv,
      neg_dotProduct,dotProduct_neg,neg_neg,unitCircle_radial_dot_self]
    exact zero_lt_one
  obtain ⟨hL,hκ,hτ,_,_,hRawLow,_,_,hStatic,hLow,hDegree,_⟩ :=
    staticCircularPhysicalJet_of_equivariance hAxis hEquiv hDiff 0
  obtain ⟨hJ,hS,hA,hC⟩ := physicalBoozer_geometricJets_of_axisChart (P := P)
    B₀ N 0 a hB₀ ha hι hI hG hB hb₀ hβ hb hChart hInv hCurv hTube
  rw [hL,hκ,hτ] at hJ hS hA hC
  exact ⟨hLow,hStatic,hDegree,retainedGeometricJet_of_raw_rows hRawLow
    1 1 0 W (R 0) (R 1) (R 2) (R 3) hJ hS hA hC⟩

private theorem map_truncateShapeCubic {R S : Type*} [CommRing R] [CommRing S]
    (F : R →+* S) (q : DiskJetData R) :
    q.truncateShapeCubic.map F = (q.map F).truncateShapeCubic := by
  simp only [DiskJetData.map,DiskJetData.truncateShapeCubic,diskPolynomial_map_truncate]

/-- The zeroth parameter amplitude of the actual geometric trace data is
the same retained circular jet at every toroidal angle. The higher
parameter amplitudes are unrestricted by this reference identification. -/
theorem uniformStaticCircularPhysicalJet_of_equivariance {chart : Vec3 ℝ → Vec3 ℝ}
    (hAxis : diskAxisCurve chart = circleRadial)
    (hChart : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      chart (transverseSlice t w) = toroidalRotation t (chart (transverseSlice 0 w)))
    (hDiff : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ,
      DifferentiableAt ℝ chart (transverseSlice t w))
    {T : ℝ} [Fact (0 < T)] {δ : ℝ}
    (Q : DiskJetData (uniformTraceFunctions (X := AddCircle T) δ))
    (L κ τ : uniformTraceFunctions (X := AddCircle T) δ)
    (hEval : ∀ t : ℝ,
      let axis := diskAxisCurve chart
      let frame s := ![curveAxisNormal axis s,curveAxisBinormal axis s,curveAxisTangent axis s]
      let q := actualDiskJetData (physicalFrameOffsets chart axis frame) t
      let f := parameterTraceEvaluation δ δ (t : AddCircle T)
      Q.map f = q.map Complex.ofRealHom ∧ f L = (curveAxisSpeed axis t : ℂ) ∧
        f κ = (curveAxisCurvature axis t : ℂ) ∧ f τ = (curveAxisTorsion axis t : ℂ)) :
    let axis := diskAxisCurve chart
    let frame s := ![curveAxisNormal axis s,curveAxisBinormal axis s,curveAxisTangent axis s]
    let q₀ := (actualDiskJetData (physicalFrameOffsets chart axis frame) 0).truncateShapeCubic
    let A := uniformParameterAmplitudeHom (X := AddCircle T) δ
    let P := Q.truncateShapeCubic.map A
    P.map angularReferenceValue = q₀.map Complex.ofRealHom ∧
      (∀ i a, (P.shape i).coeff a ∈ constantBackgroundAmplitudes T) ∧
      (∀ i a, (P.toroidal i).coeff a ∈ constantBackgroundAmplitudes T) ∧
      (∀ θ, (A L).constant θ = 1 ∧ (A κ).constant θ = 1 ∧ (A τ).constant θ = 0) := by
  intro axis frame q₀ A P
  let c (θ : AddCircle T) : AngularAmplitude T →+* ℂ :=
    { toFun := fun x => x.constant θ,
      map_zero' := rfl, map_one' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  have hAt (θ : AddCircle T) :
      P.map (c θ) = q₀.map Complex.ofRealHom ∧ c θ (A L) = 1 ∧
        c θ (A κ) = 1 ∧ c θ (A τ) = 0 := by
    induction θ using QuotientAddGroup.induction_on with
    | _ t =>
      let f := parameterTraceEvaluation δ δ (t : AddCircle T)
      have h₁ : (c (t : AddCircle T)).comp A = f := rfl
      have h₂ : P.map (c (t : AddCircle T)) = Q.truncateShapeCubic.map f := by
        simp only [P,DiskJetData.map,MvPolynomial.map_map,h₁]
      obtain ⟨hq,hl,hk,ht⟩ := hEval t
      obtain ⟨hSpeed,hCurvature,hTorsion,hStatic,_,_,_,_,_,_,_,_⟩ :=
        staticCircularPhysicalJet_of_equivariance hAxis hChart hDiff t
      change Q.map f = _ at hq
      have hQ : Q.truncateShapeCubic.map f = q₀.map Complex.ofRealHom := by
        rw [map_truncateShapeCubic,hq,hStatic,← map_truncateShapeCubic]
      refine ⟨h₂.trans hQ,?_,?_,?_⟩
      · change f L = 1
        simpa only [hSpeed,Complex.ofReal_one] using hl
      · change f κ = 1
        simpa only [hCurvature,Complex.ofReal_one] using hk
      · change f τ = 0
        simpa only [hTorsion,Complex.ofReal_zero] using ht
  refine ⟨(hAt 0).1,?_,?_,fun θ => (hAt θ).2⟩
  · intro i a θ
    change c θ ((P.shape i).coeff a) = c 0 ((P.shape i).coeff a)
    have h := congrArg (fun q : DiskJetData ℂ => (q.shape i).coeff a)
      ((hAt θ).1.trans (hAt 0).1.symm)
    simpa only [DiskJetData.map,coeff_map] using h
  · intro i a θ
    change c θ ((P.toroidal i).coeff a) = c 0 ((P.toroidal i).coeff a)
    have h := congrArg (fun q : DiskJetData ℂ => (q.toroidal i).coeff a)
      ((hAt θ).1.trans (hAt 0).1.symm)
    simpa only [DiskJetData.map,coeff_map] using h

end GarrenBoozer.Geometry
