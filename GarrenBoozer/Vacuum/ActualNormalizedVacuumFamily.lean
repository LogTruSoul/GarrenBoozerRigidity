import GarrenBoozer.Vacuum.AxisDirectionExtension
import GarrenBoozer.Vacuum.NormalizedCircleVacuumBounds

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix MvPolynomial Set Filter Topology

private theorem familyAxisChart_regular_of_compactTraces
    {X : ℝ × Vec3 ℝ → Vec3 ℝ}
    (hTrace : ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (fun δ a => X (δ,a)) 0 (transverseSlice t 0))
    (hPer : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi)) :
    ∀ᶠ δ in 𝓝 0, ∀ t : ℝ, ContDiffAt ℝ 1 (fun a => X (δ,a)) (transverseSlice t 0) := by
  let v : Vec3 ℝ := (2*Real.pi) • basisPhi
  have hShift (δ : ℝ) : (fun z : Vec3 ℝ => X (δ,z+v)) = fun z => X (δ,z) := by
    funext z
    let w : Transverse := ![z 0,z 1]
    have hz : transverseSlice (z 2) w = z := by
      ext j
      fin_cases j <;> simp [transverseSlice_coordinates,w]
    have hz' : transverseSlice (z 2+2*Real.pi) w = z+v := by
      ext j
      fin_cases j <;> simp [transverseSlice_coordinates,w,v,basisPhi]
    have h := hPer (δ,w) (z 2)
    change X (δ,transverseSlice (z 2+2*Real.pi) w) = X (δ,transverseSlice (z 2) w) at h
    rwa [hz',hz] at h
  have hShiftBack (δ : ℝ) : (fun z : Vec3 ℝ => X (δ,z-v)) = fun z => X (δ,z) := by
    funext z
    simpa only [sub_add_cancel] using (congrFun (hShift δ) (z-v)).symm
  apply eventually_forall_of_periodic (P := 2*Real.pi) (x₀ := (0 : ℝ))
    (predicate := fun p => ContDiffAt ℝ 1 (fun a => X (p.1,a)) (transverseSlice p.2 0))
    (by positivity)
  · intro δ t
    have hSlice : transverseSlice (t+2*Real.pi) 0 = transverseSlice t 0 + v := by
      simp [transverseSlice,v,add_smul]
    change ContDiffAt ℝ 1 (fun a => X (δ,a)) (transverseSlice (t+2*Real.pi) 0) =
      ContDiffAt ℝ 1 (fun a => X (δ,a)) (transverseSlice t 0)
    rw [hSlice]
    apply propext
    constructor
    · intro h
      have hc := h.comp (transverseSlice t 0)
        ((contDiff_id.add contDiff_const : ContDiff ℝ 1 (fun z : Vec3 ℝ => z+v)).contDiffAt)
      change ContDiffAt ℝ 1 (fun z : Vec3 ℝ => X (δ,z+v)) (transverseSlice t 0) at hc
      rwa [hShift δ] at hc
    · intro h
      have h' : ContDiffAt ℝ 1 (fun a => X (δ,a)) (transverseSlice t 0+v-v) := by
        simpa only [add_sub_cancel_right] using h
      have hc := h'.comp (transverseSlice t 0+v)
        ((contDiff_id.sub contDiff_const : ContDiff ℝ 1 (fun z : Vec3 ℝ => z-v)).contDiffAt)
      change ContDiffAt ℝ 1 (fun z : Vec3 ℝ => X (δ,z-v)) (transverseSlice t 0+v) at hc
      rwa [hShiftBack δ] at hc
  · intro t
    let W := hTrace t
    let : CompactSpace W.spatialDomain := W.spatialCompact
    have hParam : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t), p.1 ∈ W.parameterDomain :=
      continuous_fst.continuousAt.tendsto.eventually (W.parameterOpen.mem_nhds W.parameterMember)
    have hLine : ContinuousAt (fun p : ℝ × ℝ => transverseSlice p.2 0) (0,t) := by
      change ContinuousAt ((fun t' : ℝ => transverseSlice t' 0) ∘ (Prod.snd : ℝ × ℝ → ℝ)) (0,t)
      exact (hasDerivAt_toroidalSliceLine t 0).continuousAt.comp continuous_snd.continuousAt
    have hSpace : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t), transverseSlice p.2 0 ∈ W.spatialDomain :=
      hLine.tendsto.eventually W.spatialNeighborhood
    filter_upwards [hParam,hSpace] with p hp hq
    exact (W.data.spatialRegular p.1 hp _ hq).of_le (by norm_num)

private theorem currentFreeDisk_measuredStrength_continuousAt_axis
    {B X : Vec3 ℝ → Vec3 ℝ} {I G : ℝ → ℝ} {β : Vec3 ℝ → ℝ} {scale L : ℝ}
    (h : CurrentFreeBoozerDiskAt B X I G β scale L) (t : ℝ) :
    ContinuousAt (fun a => Real.sqrt (B (X a) ⬝ᵥ B (X a))) (transverseSlice t 0) := by
  have hF : ContinuousAt (B ∘ X) (transverseSlice t 0) := by
    simpa only [transverseSlice_coordinates,Pi.zero_apply] using
      (h.axisField t).comp (h.axisChart t).continuousAt
  have hC := continuousAt_pi.mp hF
  apply Real.continuous_sqrt.continuousAt.comp
  have hSq := (((hC 0).mul (hC 0)).add ((hC 1).mul (hC 1))).add ((hC 2).mul (hC 2))
  change ContinuousAt (fun a => B (X a) 0 * B (X a) 0 + B (X a) 1 * B (X a) 1 +
    B (X a) 2 * B (X a) 2) (transverseSlice t 0) at hSq
  simpa only [dotProduct,Fin.sum_univ_three] using hSq

/-- The signed physical bounds in the circular meridional metric and modal rigidity. -/
abbrev ToroidalVacuumFamilyConclusions (m : ℤ) (X B : ℝ × Vec3 ℝ → Vec3 ℝ) : Prop :=
    let F := geometricAngularMode m (familyVariation
      (fun p : ℝ × ℝ => geometricChartRadius (pairedBoozerChart X) ((p.1,0),p.2)))
    let Gm := geometricAngularMode m (familyVariation
      (fun p : ℝ × ℝ => geometricChartHeight (pairedBoozerChart X) ((p.1,0),p.2)))
    (fixedBoozerStrengthMode m B X 0 = 0 → fderiv ℝ (fixedBoozerStrengthMode m B X) 0 = 0 →
      ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ,
      VacuumBoozerModeWitness m B X relabel phase ∧
      let R := relabeledGeometricRadius X relabel phase
      let Z := relabeledGeometricHeight X relabel phase
      let x := (m : ℝ)^2
      let g := diskStrengthJet (complexDiskTaylor (chartStrengthMode m B R Z) 3)
      (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
        (g.g20 = 0 ∧ g.g11 = 0 ∧ g.g02 = 0 →
          x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
        optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) ∧
        (Complex.normSq F + Complex.normSq Gm = 1 →
          12 / Real.sqrt 34 ≤ Real.sqrt (rmsSq (quadraticTrace g) + rmsSq (cubicTrace g)))) ∧
      (OriginalBoozerQAThrough 3 B X → F = 0 ∧ Gm = 0)

/-- The physical vacuum estimates with separate reference and ambient tubes.
The perturbation chart is confined to the ambient domain, whereas only the
domain used for Eulerian derivatives requires a section of the reference chart. -/
theorem toroidalVacuum_of_actual_normalized_circle_family_on_separate_tubes
    (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {Ω ambient : Set (Vec3 ℝ)}
    {I G ι P : ℝ × ℝ → ℝ} {scale : ℝ → ℝ} {β p : ℝ × Vec3 ℝ → ℝ} {L a : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hΩ : IsOpen Ω) (hL : 0 < L)
    (hSubset : Ω ⊆ ambient)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (0,transverseSlice t w) ∈ Ω)
    (hCover : ∀ q ∈ Ω, ∃ w ∈ s, ∃ t : ℝ, q = X (0,transverseSlice t w))
    (hRadius : ∀ q ∈ Ω, q 0^2+q 1^2 ≠ 0)
    (hAxis : diskAxisCurve (fun z => X (0,z)) = circleRadial)
    (hChart : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (fun δ z => X (δ,z)) 0 (transverseSlice t w))
    (hInv : ∀ w ∈ s, ∀ t : ℝ, (fderiv ℝ (fun z => X (0,z)) (transverseSlice t w)).IsInvertible)
    (hFlux : ∀ w ∈ s, ∀ t : ℝ, diskPsi (scale 0) (transverseSlice t w) < L)
    (hTube : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z < L → X (δ,z) ∈ ambient)
    (hVacuum : ∀ᶠ δ in 𝓝 0, ∀ q ∈ ambient, ContinuousAt (fun z => B (δ,z)) q ∧
      curl (fun z => B (δ,z)) q = 0 ∧ divergence (fun z => B (δ,z)) q = 0)
    (hBeta : ∀ w ∈ s,
      CompactSpatialDerivativeTracesAt 2 (fun δ z => β (δ,z)) 0 (transverseSlice 0 w))
    (hβPer : ∀ᶠ δ in 𝓝 0, ∀ u v : ℝ,
      Function.Periodic (fun t => β (δ,![u,v,t])) (2*Real.pi))
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0)
    (hScale : ContDiffAt ℝ 2 scale 0) (hScaleRef : scale 0 = 1)
    (hProfiles : ∀ᶠ δ in 𝓝 0,
      ContDiffOn ℝ 2 (fun ψ => I (δ,ψ)) (Icc 0 L) ∧
      ContDiffOn ℝ 2 (fun ψ => G (δ,ψ)) (Icc 0 L) ∧
      ContinuousWithinAt (fun ψ => ι (δ,ψ)) (Icc 0 L) 0)
    (hι : ∀ w ∈ s, DifferentiableAt ℝ ι (0,diskPsi (scale 0) (transverseSlice 0 w)))
    (hPunctured : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z ∈ Ioo 0 L →
      ∃ χ r, BoozerEquilibriumAt
        (fun q => B (δ,q)) (fun q => X (δ,q)) (fun q => p (δ,q)) (pulledBackStrength B X δ)
        (fun q => β (δ,q)) χ r (fun ψ => ι (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun ψ => P (δ,ψ)) z (scale δ) 0)
    (hPer : ∀ p : ℝ × Transverse, Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (ha : a ≠ 0)
    (hPhase : ∀ t : ℝ,
      homogeneousComponent 1
        (diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 1) = C a*uPoly)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference Ω)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w)) :
    ToroidalVacuumFamilyConclusions m X B := by
  unfold ToroidalVacuumFamilyConclusions
  intro F Gm
  have hNonzero (q : Vec3 ℝ) (hq : q ∈ Ω) : B (0,q) ≠ 0 := by
    rw [show B (0,q) = cartesianToroidalReference q from hReference hq]
    exact fun h => (cartesianToroidalReference_strengthSquared_pos q (hRadius q hq)).ne'
      (by rw [h,zero_dotProduct])
  have hPositive : ∀ᶠ δ in 𝓝 0, 0 < scale δ :=
    hScale.continuousAt.eventually (Ioi_mem_nhds (by rw [hScaleRef]; exact zero_lt_one))
  have hAxisChart := familyAxisChart_regular_of_compactTraces (hChart 0 h0s) hPer
  let W := hBeta 0 h0s
  let : CompactSpace W.spatialDomain := W.spatialCompact
  have hBetaAt : ∀ᶠ δ in 𝓝 0, ContinuousAt (fun z => β (δ,z)) (transverseSlice 0 0) := by
    have hNear : ∀ᶠ δ in 𝓝 0, δ ∈ W.parameterDomain := W.parameterOpen.mem_nhds W.parameterMember
    exact hNear.mono fun δ hδ => (W.data.spatialRegular δ hδ _ (mem_of_mem_nhds W.spatialNeighborhood)).continuousAt
  have hDisk : ∀ᶠ δ in 𝓝 0, CurrentFreeBoozerDiskAt (fun q => B (δ,q)) (fun z => X (δ,z))
      (fun ψ => I (δ,ψ)) (fun ψ => G (δ,ψ)) (fun z => β (δ,z)) (scale δ) L := by
    filter_upwards [hPositive,hProfiles,hTube,hVacuum,hPunctured,hAxisChart,hβPer,hBetaAt]
      with δ hS hPr hImg hVac hP hCh hPerβ hβ
    refine ⟨hS,hPr.1.continuousOn,hPr.2.1.continuousOn,?_,?_,hPerβ,?_,?_,?_,?_⟩
    · exact (hPr.1.differentiableOn (by norm_num)).mono Ioo_subset_Icc_self
    · exact (hPr.2.1.differentiableOn (by norm_num)).mono Ioo_subset_Icc_self
    · intro z hz
      obtain ⟨χ,r,h⟩ := hP z hz
      exact ⟨h.fieldDifferentiable,h.chartSmooth,(hVac _ (hImg z hz.2)).2.1,h.betaDifferentiable,
        χ,r,h.angleSmooth,h.polarCoordinates,h.covariantForm⟩
    · intro t
      exact (hVac _ (hImg ![0,0,t] (by simpa [diskPsi] using hL))).1
    · intro t
      simpa only [transverseSlice_coordinates,Pi.zero_apply] using hCh t
    · simpa only [transverseSlice_coordinates,Pi.zero_apply] using hβ
  have hG₀ : G (0,0) = 1 := hDisk.self_of_nhds.toroidalCov_eq_one_of_unitCircle hL hAxis
    (hReference (hMap 0 h0s 0))
  have hGNear : ∀ᶠ δ in 𝓝 0, G (δ,0) ≠ 0 :=
    hG.continuousAt.eventually_ne (by rw [hG₀]; exact one_ne_zero)
  have hBaxis : ∀ᶠ δ in 𝓝 0, ∀ t : ℝ, B (δ,X (δ,transverseSlice t 0)) ≠ 0 := by
    filter_upwards [hDisk,hGNear] with δ hd hNZ t
    intro hz
    have hFluxAxis : diskPsi (scale δ) (transverseSlice t 0) < L := by
      simpa [diskPsi,transverseSlice_coordinates] using hL
    have h := hd.covariantRow hL _ hFluxAxis (basisPhi : Vec3 ℝ)
    change B (δ,X (δ,transverseSlice t 0)) ⬝ᵥ _ = _ at h
    rw [hz,zero_dotProduct] at h
    simp [fderiv_diskPsi,transverseSlice_coordinates,basisPhi] at h
    exact hNZ h.symm
  let b := fun p : ℝ × Vec3 ℝ => pulledBackStrength B X p.1 p.2
  have hDirection := currentFreeBoozerFamily_direction_of_punctured (b := b) hL hDisk
    (hProfiles.mono (fun _ h => h.2.2)) hBaxis
    (hDisk.mono (fun δ hd t => currentFreeDisk_measuredStrength_continuousAt_axis hd t))
    (hPunctured.mono (fun δ hP z hz => by
      obtain ⟨χ,r,h⟩ := hP z hz
      exact ⟨rfl,h.contravariantField⟩))
  have hBounds (hValue : fixedBoozerStrengthMode m B X 0 = 0)
      (hLinear : fderiv ℝ (fixedBoozerStrengthMode m B X) 0 = 0) :=
    vacuum_bounds_of_normalized_circle_currentFree_BoozerDisk m hm hs h0s hΩ hL hMap hCover
      hNonzero hAxis hChart hInv hFlux (fun q hq => hVacuum.mono (fun _ h => (h q (hSubset hq)).2))
      hBeta hG hScale hι hDisk hPer ha hPhase hReference hStrength hValue hLinear hDirection
  refine ⟨hBounds,?_⟩
  intro hQA
  have hm₀ : m ≠ 0 := by
    intro h
    simp [h] at hm
  have hPeriodicStrength (w : Transverse) (_ : w ∈ s) : ∀ᶠ δ : ℝ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi) :=
    Eventually.of_forall (fixedBoozerStrength_periodic_of_chart hPer w)
  have hLow (k : ℕ) (hk : k ≤ 3) : iteratedFDeriv ℝ k (fixedBoozerStrengthMode m B X) 0 = 0 :=
    fixedBoozerStrengthMode_iteratedFDeriv_zero_of_finite_QA m hm₀ hs h0s hStrength hPeriodicStrength
      (by decide) hk hQA
  have hValue : fixedBoozerStrengthMode m B X 0 = 0 := by
    have h := congrArg (fun f : Transverse [×0]→L[ℝ] ℂ => f (fun _ => 0)) (hLow 0 (by decide))
    simpa only [iteratedFDeriv_zero_apply,ContinuousMultilinearMap.zero_apply] using h
  have hLinear : fderiv ℝ (fixedBoozerStrengthMode m B X) 0 = 0 := by
    ext v
    have h := congrArg (fun f : Transverse [×1]→L[ℝ] ℂ => f (fun _ => v)) (hLow 1 (by decide))
    simpa only [iteratedFDeriv_one_apply,ContinuousMultilinearMap.zero_apply,ContinuousLinearMap.zero_apply] using h
  obtain ⟨relabel,phase,hWitness,_⟩ := hBounds hValue hLinear
  have hRigid := hWitness.rigidity_of_finite_QA hm hs h0s hStrength hPeriodicStrength hQA
  rw [hWitness.axisGeometricCoordinates.1,hWitness.axisGeometricCoordinates.2] at hRigid
  exact hRigid

/-- Theorem 2 estimates and rigidity from a common current-free Boozer tube with the
measured field strength. The exact Boozer equations are supplied on the
punctured disk. The axis equations, nonzero axis strength near the
reference, and the two normalization derivatives are derived. -/
theorem toroidalVacuum_of_actual_normalized_circle_family
    (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {Ω : Set (Vec3 ℝ)}
    {I G ι P : ℝ × ℝ → ℝ} {scale : ℝ → ℝ} {β p : ℝ × Vec3 ℝ → ℝ} {L a : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hΩ : IsOpen Ω) (hL : 0 < L)
    (hCover : ∀ q ∈ Ω, ∃ w ∈ s, ∃ t : ℝ, q = X (0,transverseSlice t w))
    (hRadius : ∀ q ∈ Ω, q 0^2+q 1^2 ≠ 0)
    (hAxis : diskAxisCurve (fun z => X (0,z)) = circleRadial)
    (hChart : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (fun δ z => X (δ,z)) 0 (transverseSlice t w))
    (hInv : ∀ w ∈ s, ∀ t : ℝ, (fderiv ℝ (fun z => X (0,z)) (transverseSlice t w)).IsInvertible)
    (hFlux : ∀ w ∈ s, ∀ t : ℝ, diskPsi (scale 0) (transverseSlice t w) < L)
    (hTube : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z < L → X (δ,z) ∈ Ω)
    (hVacuum : ∀ᶠ δ in 𝓝 0, ∀ q ∈ Ω, ContinuousAt (fun z => B (δ,z)) q ∧
      curl (fun z => B (δ,z)) q = 0 ∧ divergence (fun z => B (δ,z)) q = 0)
    (hBeta : ∀ w ∈ s,
      CompactSpatialDerivativeTracesAt 2 (fun δ z => β (δ,z)) 0 (transverseSlice 0 w))
    (hβPer : ∀ᶠ δ in 𝓝 0, ∀ u v : ℝ,
      Function.Periodic (fun t => β (δ,![u,v,t])) (2*Real.pi))
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0)
    (hScale : ContDiffAt ℝ 2 scale 0) (hScaleRef : scale 0 = 1)
    (hProfiles : ∀ᶠ δ in 𝓝 0,
      ContDiffOn ℝ 2 (fun ψ => I (δ,ψ)) (Icc 0 L) ∧
      ContDiffOn ℝ 2 (fun ψ => G (δ,ψ)) (Icc 0 L) ∧
      ContinuousWithinAt (fun ψ => ι (δ,ψ)) (Icc 0 L) 0)
    (hι : ∀ w ∈ s, DifferentiableAt ℝ ι (0,diskPsi (scale 0) (transverseSlice 0 w)))
    (hPunctured : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z ∈ Ioo 0 L →
      ∃ χ r, BoozerEquilibriumAt
        (fun q => B (δ,q)) (fun q => X (δ,q)) (fun q => p (δ,q)) (pulledBackStrength B X δ)
        (fun q => β (δ,q)) χ r (fun ψ => ι (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun ψ => P (δ,ψ)) z (scale δ) 0)
    (hPer : ∀ p : ℝ × Transverse, Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (ha : a ≠ 0)
    (hPhase : ∀ t : ℝ,
      homogeneousComponent 1
        (diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 1) = C a*uPoly)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference Ω)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w)) :
    ToroidalVacuumFamilyConclusions m X B := by
  exact toroidalVacuum_of_actual_normalized_circle_family_on_separate_tubes
    m hm hs h0s hΩ hL Subset.rfl (fun w hw t => hTube.self_of_nhds _ (hFlux w hw t))
    hCover hRadius hAxis hChart hInv hFlux hTube hVacuum hBeta hβPer hG hScale hScaleRef
    hProfiles hι hPunctured hPer ha hPhase hReference hStrength

end GarrenBoozer.Vacuum
