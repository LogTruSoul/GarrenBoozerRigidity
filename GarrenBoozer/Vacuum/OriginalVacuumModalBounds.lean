import GarrenBoozer.Vacuum.OriginalVacuumScaleBounds
import GarrenBoozer.Vacuum.FiniteQAFamily
import GarrenBoozer.Geometry.CircularAxis
import GarrenBoozer.NearAxis.AxisChartJets

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix Filter Topology Set

/-- The positive unit-circle parametrization determines the toroidal
covariant constant at the reference axis by evaluation of the actual
covector on the axis tangent. -/
theorem CurrentFreeBoozerDiskAt.toroidalCov_eq_one_of_unitCircle
    {B chart : Vec3 ℝ → Vec3 ℝ} {I G : ℝ → ℝ} {beta : Vec3 ℝ → ℝ} {scale L : ℝ}
    (hL : 0 < L) (hDisk : CurrentFreeBoozerDiskAt B chart I G beta scale L)
    (hAxis : diskAxisCurve chart = circleRadial)
    (hReference : B (chart (transverseSlice 0 0)) =
      cartesianToroidalReference (chart (transverseSlice 0 0))) :
    G 0 = 1 := by
  have hSite : chart (transverseSlice 0 0) = ![1,0,0] := by
    simpa [diskAxisCurve,circleRadial] using congrFun hAxis (0 : ℝ)
  have hDiff : DifferentiableAt ℝ chart (transverseSlice 0 0) := by
    simpa [transverseSlice_coordinates] using (hDisk.axisChart 0).differentiableAt (by norm_num)
  have hDeriv := hDiff.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_toroidalSliceLine 0 0)
  have hTangent : fderiv ℝ chart (transverseSlice 0 0) basisPhi = ![0,1,0] := by
    have h := hDeriv.deriv.symm
    change _ = deriv (diskAxisCurve chart) 0 at h
    rw [h,hAxis,(hasDerivAt_circleRadial 0).deriv]
    simp [circleTangent]
  have hFlux : diskPsi scale (transverseSlice 0 0) < L := by
    simpa [diskPsi,transverseSlice_coordinates] using hL
  have hCov := hDisk.covariantRow hL _ hFlux (basisPhi : Vec3 ℝ)
  rw [hReference,hSite,hTangent] at hCov
  simpa [cartesianToroidalReference,dotProduct,Fin.sum_univ_three,fderiv_diskPsi,
    transverseSlice_coordinates,basisPhi] using hCov.symm

/-- The manuscript reference convention has a nonzero (u)-slope and
the same (v)-slope at every angle. The derivative in this hypothesis is
the linear Taylor term (a u) in the unit-strength normalization. -/
theorem originalVacuum_referenceDerivatives_of_poloidalPhase
    {B X : ℝ × Vec3 ℝ → Vec3 ℝ} {a : ℝ} (ha : a ≠ 0)
    (hPhase : ∀ t : ℝ, HasFDerivAt (fun w : Transverse => fixedBoozerStrength B X w (0,t))
      (a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)) 0) :
    fderiv ℝ (fun w : Transverse => fixedBoozerStrength B X w (0,0)) 0 (transverseBasis 0) ≠ 0 ∧
      ∀ t : ℝ, fderiv ℝ (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 0
        (transverseBasis 1) =
          fderiv ℝ (fun w : Transverse => fixedBoozerStrength B X w (0,0)) 0 (transverseBasis 1) := by
  constructor
  · rw [(hPhase 0).fderiv]
    simpa [transverseBasis] using ha
  · intro t
    rw [(hPhase t).fderiv,(hPhase 0).fderiv]

/-- Use only the degree-zero and degree-one vanishing of one original
strength mode. The displacement amplitudes in the bounds are those of
the original axis, while the strength jet is in the circular meridional
metric. -/
theorem VacuumBoozerModeWitness.bounds_on_original_axis_of_original_variation
    {m : ℤ} (hm : 2 ≤ m.natAbs) {B X : ℝ × Vec3 ℝ → Vec3 ℝ}
    {relabel : Transverse → Transverse} {phase : Transverse → ℝ}
    (h : VacuumBoozerModeWitness m B X relabel phase)
    (hReg : ContDiffAt ℝ 1 (fixedBoozerStrengthMode m B X) 0)
    (hLow : ∀ k ≤ 1, iteratedFDeriv ℝ k (fixedBoozerStrengthMode m B X) 0 = 0) :
    let R := relabeledGeometricRadius X relabel phase
    let Z := relabeledGeometricHeight X relabel phase
    let x := (m : ℝ)^2
    let F := geometricAngularMode m (familyVariation
      (fun p : ℝ × ℝ => geometricChartRadius (pairedBoozerChart X) ((p.1,0),p.2)))
    let G := geometricAngularMode m (familyVariation
      (fun p : ℝ × ℝ => geometricChartHeight (pairedBoozerChart X) ((p.1,0),p.2)))
    let g := diskStrengthJet (complexDiskTaylor (chartStrengthMode m B R Z) 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
      (g.g11 = 0 → x*(x-1)*‖G‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
      optimalSq x F G ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) ∧
      (Complex.normSq F + Complex.normSq G = 1 →
        12 / Real.sqrt 34 ≤ Real.sqrt (rmsSq (quadraticTrace g) + rmsSq (cubicTrace g))) := by
  obtain ⟨h₀,h₁,h₂⟩ := h.lower_of_original_variation hReg hLow
  have hb := h.bounds h₀ h₁ h₂
  have hu := h.unit_joint_bound hm h₀ h₁ h₂
  dsimp only at hb hu ⊢
  rw [h.axisGeometricCoordinates.1,h.axisGeometricCoordinates.2] at hb hu
  exact ⟨hb.1,hb.2.1,hb.2.2,hu⟩

/-- Quantitative vacuum inequalities on the actual labeled Boozer
family with the manuscript's lower-order condition on one signed
Fourier mode. The two reference derivatives record the chosen
poloidal phase, as in the circular reference setup. -/
theorem vacuum_bounds_of_original_currentFree_BoozerDisk_modal_lower
    (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {I G iota : ℝ × ℝ → ℝ} {fluxScale : ℝ → ℝ} {beta b : ℝ × Vec3 ℝ → ℝ} {L : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hPhys : IsOpen physicalRegion) (hL : 0 < L)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (0,transverseSlice t w) ∈ physicalRegion)
    (hCover : ∀ q ∈ physicalRegion, ∃ w ∈ s, ∃ t : ℝ, q = X (0,transverseSlice t w))
    (hRadius : ∀ q ∈ physicalRegion, q 0 ^ 2 + q 1 ^ 2 ≠ 0)
    (hAxis : X (0,transverseSlice 0 0) = ![1,0,0])
    (hEmbedded : InjOn (fun t => X (0,transverseSlice t 0)) (Ico 0 (2*Real.pi)))
    (hPositive : 0 < G (0,0))
    (hChart : ∀ w ∈ s, ∀ t : ℝ, CompactSpatialDerivativeTracesAt 4 (fun δ a => X (δ,a)) 0 (transverseSlice t w))
    (hInv : ∀ w ∈ s, ∀ t : ℝ, (fderiv ℝ (fun a => X (0,a)) (transverseSlice t w)).IsInvertible)
    (hFlux : ∀ w ∈ s, ∀ t : ℝ, diskPsi (fluxScale 0) (transverseSlice t w) < L)
    (hVacuum : ∀ q ∈ physicalRegion, ∀ᶠ δ in 𝓝 0,
      curl (fun p => B (δ,p)) q = 0 ∧ divergence (fun p => B (δ,p)) q = 0)
    (hBeta : ∀ w ∈ s, CompactSpatialDerivativeTracesAt 2 (fun δ a => beta (δ,a)) 0 (transverseSlice 0 w))
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0) (hScale : ContDiffAt ℝ 2 fluxScale 0)
    (hIota : ∀ w ∈ s, DifferentiableAt ℝ iota (0,diskPsi (fluxScale 0) (transverseSlice 0 w)))
    (hDisk : ∀ᶠ δ in 𝓝 0, CurrentFreeBoozerDiskAt (fun q => B (δ,q)) (fun a => X (δ,a))
      (fun ψ => I (δ,ψ)) (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fluxScale δ) L)
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (hSlope : fderiv ℝ (fun w : Transverse => fixedBoozerStrength B X w (0,0)) 0
      (transverseBasis 0) ≠ 0)
    (hReferencePhase : ∀ t : ℝ, fderiv ℝ (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 0
      (transverseBasis 1) =
        fderiv ℝ (fun w : Transverse => fixedBoozerStrength B X w (0,0)) 0 (transverseBasis 1))
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference physicalRegion)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (hLow : ∀ k ≤ 1, iteratedFDeriv ℝ k (fixedBoozerStrengthMode m B X) 0 = 0)
    (hDirection : ∀ᶠ δ in 𝓝 0, ∀ a : Vec3 ℝ, diskPsi (fluxScale δ) a < L →
      let c := evaluateDiskCoordinates a (fluxScale δ) 0 (fun ψ => iota (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun a => beta (δ,a)) (fun a => b (δ,a))
      DifferentiableAt ℝ (fun p => X (δ,p)) a ∧
      b (δ,a) = Real.sqrt (B (δ,X (δ,a)) ⬝ᵥ B (δ,X (δ,a))) ∧
      fderiv ℝ (fun p => X (δ,p)) a c.direction = c.T • B (δ,X (δ,a))) :
    ∃ relabel : Transverse → Transverse, ∃ phase : Transverse → ℝ,
    VacuumBoozerModeWitness m B X relabel phase ∧
    let R := relabeledGeometricRadius X relabel phase
    let Z := relabeledGeometricHeight X relabel phase
    let x := (m : ℝ)^2
    let F := geometricAngularMode m (familyVariation
      (fun p : ℝ × ℝ => geometricChartRadius (pairedBoozerChart X) ((p.1,0),p.2)))
    let Gm := geometricAngularMode m (familyVariation
      (fun p : ℝ × ℝ => geometricChartHeight (pairedBoozerChart X) ((p.1,0),p.2)))
    let g := diskStrengthJet (complexDiskTaylor (chartStrengthMode m B R Z) 3)
    (x-1)*‖F‖/2 ≤ Real.sqrt (rmsSq (quadraticTrace g)) ∧
      (g.g11 = 0 → x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
      optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) ∧
      (Complex.normSq F + Complex.normSq Gm = 1 →
        12 / Real.sqrt 34 ≤ Real.sqrt (rmsSq (quadraticTrace g) + rmsSq (cubicTrace g))) := by
  obtain ⟨relabel,phase,h⟩ := vacuum_modeWitness_of_original_currentFree_BoozerDisk_of_firstOrderReferenceQA
    m hm hs h0s hPhys hL hMap hCover hRadius hAxis hEmbedded hPositive hChart hInv hFlux hVacuum
    hBeta hG hScale hIota hDisk hPeriodic hSlope hReferencePhase hReference hDirection
  have hP (w : Transverse) (_ : w ∈ s) : ∀ᶠ δ : ℝ in 𝓝 0,
      Function.Periodic (fun t => fixedBoozerStrength B X w (δ,t)) (2*Real.pi) :=
    Eventually.of_forall (fixedBoozerStrength_periodic_of_chart hPeriodic w)
  have hReg := (fixedBoozerStrengthMode_contDiffAt_of_compactTraces m hs h0s hStrength hP).of_le
    (show (1 : WithTop ℕ∞) ≤ 4 by norm_num)
  exact ⟨relabel,phase,h,h.bounds_on_original_axis_of_original_variation hm hReg hLow⟩

end GarrenBoozer.Vacuum
