import GarrenBoozer.Vacuum.OriginalVacuumModalBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix MvPolynomial Filter Topology Set

private theorem circleRadial_injOn_period : InjOn circleRadial (Ico 0 (2*Real.pi)) := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  intro x hx y hy hxy
  have hCos : Real.cos x = Real.cos y := congrFun hxy (0 : Fin 3)
  have hSin : Real.sin x = Real.sin y := congrFun hxy (1 : Fin 3)
  have hAngle : (x : AddCircle (2*Real.pi)) = (y : AddCircle (2*Real.pi)) :=
    Real.Angle.cos_sin_inj hCos hSin
  have hInj : InjOn ((↑) : ℝ → AddCircle (2*Real.pi)) (Ico 0 (2*Real.pi)) := by
    simpa only [zero_add] using AddCircle.injOn_coe_Ico (2*Real.pi) (0 : ℝ)
  exact hInj hx hy hAngle

private theorem normalizedReferenceStrength_diskTaylor_derivative
    {f : Transverse → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 1 f 0)
    (hTaylor : diskTaylor f 1 = 1 + C a * uPoly) :
    HasFDerivAt f (a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)) 0 := by
  let D : Transverse →L[ℝ] ℝ :=
    a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
  let p := fun w : Transverse => D w + 1
  have hp : ContDiffAt ℝ 1 p 0 := D.contDiff.contDiffAt.add contDiffAt_const
  have hDp : HasFDerivAt p D 0 := D.hasFDerivAt.add_const 1
  have hpTaylor : diskTaylor p 1 = 1 + C a * uPoly := by
    apply MvPolynomial.funext
    intro w
    simp [diskTaylor,Finset.sum_range_succ,eval_multilinearDiagonalPolynomial,hDp.fderiv,
      uPoly,iteratedFDeriv_one_apply]
    simp [p,D,add_comm]
  have he := diskTaylor_iteratedFDeriv_eq hf hp (hTaylor.trans hpTaylor.symm) (le_refl 1)
  have hD : fderiv ℝ f 0 = D := by
    ext w
    have h := congrArg (fun E : Transverse [×1]→L[ℝ] ℝ => E (fun _ => w)) he
    simpa only [iteratedFDeriv_one_apply,hDp.fderiv] using h
  change HasFDerivAt f D 0
  rw [← hD]
  exact (hf.differentiableAt (by norm_num)).hasFDerivAt

/-- On the positively parametrized unit circle the zeroth reference
strength is fixed by the physical toroidal field. Specifying its linear
Taylor term therefore specifies the entire degree-one polynomial. -/
theorem normalizedCircle_referenceStrengthTaylor_of_linear
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {physicalRegion : Set (Vec3 ℝ)}
    (hAxis : diskAxisCurve (fun p => X (0,p)) = circleRadial)
    (hMap : ∀ t : ℝ, X (0,transverseSlice t 0) ∈ physicalRegion)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference physicalRegion)
    (a t : ℝ)
    (hPhase : homogeneousComponent 1
      (diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 1) = C a*uPoly) :
    diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 1 = 1+C a*uPoly := by
  let f := fun w : Transverse => fixedBoozerStrength B X w (0,t)
  have hSite : X (0,transverseSlice t 0) = circleRadial t := congrFun hAxis t
  have hRadius : diskPsi 2 (X (0,transverseSlice t 0)) = 1 := by
    rw [hSite]
    change (2 : ℝ)*(Real.cos t^2+Real.sin t^2)/2 = 1
    rw [add_comm,Real.sin_sq_add_cos_sq t]
    norm_num
  have hValue : f 0 = 1 := by
    have hNZ : diskPsi 2 (X (0,transverseSlice t 0)) ≠ 0 := by rw [hRadius]; exact one_ne_zero
    simp only [f,fixedBoozerStrength,hReference (hMap t),
      cartesianToroidalReference_measured_strength _ hNZ,hRadius,Real.sqrt_one,inv_one]
  have hLin : (C a*uPoly : DiskPolynomial ℝ).IsHomogeneous 1 :=
    (isHomogeneous_X _ _).C_mul a
  ext j
  change (diskTaylor f 1).coeff j = (1+C a*uPoly).coeff j
  by_cases h₀ : j = 0
  · subst j
    simp [diskTaylor_coeff_zero,hValue,hLin.coeff_eq_zero (by decide : (0 : Fin 2 →₀ ℕ).degree ≠ 1)]
  · rw [MvPolynomial.coeff_add,coeff_one,if_neg (Ne.symm h₀),zero_add]
    by_cases hj : j.degree = 1
    · have h := congrArg (fun p : DiskPolynomial ℝ => p.coeff j) hPhase
      simpa [f,coeff_homogeneousComponent,hj] using h
    · have hp : 1 < j.degree := by
        have h : j.degree ≠ 0 := fun he => h₀ ((Finsupp.degree_eq_zero_iff j).mp he)
        omega
      rw [coeff_eq_zero_of_totalDegree_lt ((diskTaylor_totalDegree f 1).trans_lt hp)]
      exact (hLin.coeff_eq_zero hj).symm

/-- The quantitative toroidal-vacuum bounds on a positively parametrized
unit-circle reference, with linear strength term `a u` in its original
Boozer disk. The vanishing hypothesis concerns only the first variation
in the chosen signed mode. -/
theorem vacuum_bounds_of_normalized_circle_currentFree_BoozerDisk
    (m : ℤ) (hm : 2 ≤ m.natAbs)
    {X B : ℝ × Vec3 ℝ → Vec3 ℝ} {s : Set Transverse} {physicalRegion : Set (Vec3 ℝ)}
    {I G iota : ℝ × ℝ → ℝ} {fluxScale : ℝ → ℝ} {beta b : ℝ × Vec3 ℝ → ℝ} {L a : ℝ}
    (hs : IsOpen s) (h0s : (0 : Transverse) ∈ s) (hPhys : IsOpen physicalRegion) (hL : 0 < L)
    (hMap : ∀ w ∈ s, ∀ t : ℝ, X (0,transverseSlice t w) ∈ physicalRegion)
    (hCover : ∀ q ∈ physicalRegion, ∃ w ∈ s, ∃ t : ℝ, q = X (0,transverseSlice t w))
    (hNonvanishing : ∀ q ∈ physicalRegion, B (0,q) ≠ 0)
    (hAxis : diskAxisCurve (fun p => X (0,p)) = circleRadial)
    (hChart : ∀ w ∈ s, ∀ t : ℝ, CompactSpatialDerivativeTracesAt 4 (fun δ p => X (δ,p)) 0 (transverseSlice t w))
    (hInv : ∀ w ∈ s, ∀ t : ℝ, (fderiv ℝ (fun p => X (0,p)) (transverseSlice t w)).IsInvertible)
    (hFlux : ∀ w ∈ s, ∀ t : ℝ, diskPsi (fluxScale 0) (transverseSlice t w) < L)
    (hVacuum : ∀ q ∈ physicalRegion, ∀ᶠ δ in 𝓝 0,
      curl (fun p => B (δ,p)) q = 0 ∧ divergence (fun p => B (δ,p)) q = 0)
    (hBeta : ∀ w ∈ s, CompactSpatialDerivativeTracesAt 2 (fun δ p => beta (δ,p)) 0 (transverseSlice 0 w))
    (hG : ContDiffAt ℝ 2 (fun δ => G (δ,0)) 0) (hScale : ContDiffAt ℝ 2 fluxScale 0)
    (hIota : ∀ w ∈ s, DifferentiableAt ℝ iota (0,diskPsi (fluxScale 0) (transverseSlice 0 w)))
    (hDisk : ∀ᶠ δ in 𝓝 0, CurrentFreeBoozerDiskAt (fun q => B (δ,q)) (fun p => X (δ,p))
      (fun ψ => I (δ,ψ)) (fun ψ => G (δ,ψ)) (fun p => beta (δ,p)) (fluxScale δ) L)
    (hPeriodic : ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => pairedBoozerChart X (p,t)) (2*Real.pi))
    (ha : a ≠ 0)
    (hReferencePhase : ∀ t : ℝ,
      homogeneousComponent 1
        (diskTaylor (fun w : Transverse => fixedBoozerStrength B X w (0,t)) 1) = C a * uPoly)
    (hReference : EqOn (fun q => B (0,q)) cartesianToroidalReference physicalRegion)
    (hStrength : ∀ w ∈ s, ∀ t : ℝ,
      CompactSpatialDerivativeTracesAt 4 (pulledBackStrength B X) 0 (transverseSlice t w))
    (hValue : fixedBoozerStrengthMode m B X 0 = 0)
    (hLinear : fderiv ℝ (fixedBoozerStrengthMode m B X) 0 = 0)
    (hDirection : ∀ᶠ δ in 𝓝 0, ∀ p : Vec3 ℝ, diskPsi (fluxScale δ) p < L →
      let c := evaluateDiskCoordinates p (fluxScale δ) 0 (fun ψ => iota (δ,ψ)) (fun ψ => I (δ,ψ))
        (fun ψ => G (δ,ψ)) (fun p => beta (δ,p)) (fun p => b (δ,p))
      DifferentiableAt ℝ (fun q => X (δ,q)) p ∧
      b (δ,p) = Real.sqrt (B (δ,X (δ,p)) ⬝ᵥ B (δ,X (δ,p))) ∧
      fderiv ℝ (fun q => X (δ,q)) p c.direction = c.T • B (δ,X (δ,p))) :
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
      (g.g20 = 0 ∧ g.g11 = 0 ∧ g.g02 = 0 →
        x*(x-1)*‖Gm‖/Real.sqrt 32 ≤ Real.sqrt (rmsSq (cubicTrace g))) ∧
      optimalSq x F Gm ≤ rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) ∧
      (Complex.normSq F + Complex.normSq Gm = 1 →
        12 / Real.sqrt 34 ≤ Real.sqrt (rmsSq (quadraticTrace g) + rmsSq (cubicTrace g))) := by
  have hRadius (q : Vec3 ℝ) (hq : q ∈ physicalRegion) : q 0^2+q 1^2 ≠ 0 := by
    intro hz
    exact hNonvanishing q hq (by simp [hReference hq,cartesianToroidalReference,hz])
  have hAxisSite : X (0,transverseSlice 0 0) = ![1,0,0] := by
    simpa [diskAxisCurve,circleRadial] using congrFun hAxis (0 : ℝ)
  have hEmbedded : InjOn (fun t => X (0,transverseSlice t 0)) (Ico 0 (2*Real.pi)) := by
    change InjOn (diskAxisCurve (fun p => X (0,p))) _
    rw [hAxis]
    exact circleRadial_injOn_period
  have hNormalized : G (0,0) = 1 := hDisk.self_of_nhds.toroidalCov_eq_one_of_unitCircle
    hL hAxis (hReference (hMap 0 h0s 0))
  have hPositive : 0 < G (0,0) := hNormalized ▸ zero_lt_one
  let D : Transverse →L[ℝ] ℝ :=
    a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
  have hPhase (t : ℝ) : HasFDerivAt (fun w : Transverse => fixedBoozerStrength B X w (0,t)) D 0 := by
    have hCh : ContDiffAt ℝ 1 (pulledBackStrength B X 0) (transverseSlice t 0) :=
      (hStrength 0 h0s t).contDiffAt_spatialSlice.of_le (by norm_num)
    have hSlice : ContDiffAt ℝ 1 (transverseSlice t) (0 : Transverse) :=
      transverseInclusion.contDiff.contDiffAt.add contDiffAt_const
    have hTaylor := normalizedCircle_referenceStrengthTaylor_of_linear hAxis (hMap 0 h0s)
      hReference a t (hReferencePhase t)
    exact normalizedReferenceStrength_diskTaylor_derivative (hCh.comp 0 hSlice) hTaylor
  obtain ⟨hSlope,hPhaseV⟩ := originalVacuum_referenceDerivatives_of_poloidalPhase ha hPhase
  have hLow (k : ℕ) (hk : k ≤ 1) : iteratedFDeriv ℝ k (fixedBoozerStrengthMode m B X) 0 = 0 := by
    interval_cases k
    · ext v
      simp [hValue]
    · ext v
      simp [iteratedFDeriv_one_apply,hLinear]
  obtain ⟨relabel,phase,hWitness,hBound⟩ := vacuum_bounds_of_original_currentFree_BoozerDisk_modal_lower
    m hm hs h0s hPhys hL hMap hCover hRadius hAxisSite hEmbedded hPositive hChart hInv hFlux hVacuum
    hBeta hG hScale hIota hDisk hPeriodic hSlope hPhaseV hReference hStrength hLow hDirection
  exact ⟨relabel,phase,hWitness,hBound.1,fun h => hBound.2.1 h.2.1,hBound.2.2⟩

end GarrenBoozer.Vacuum
