import GarrenBoozer.Vacuum.OneSidedActualVacuumFamily

namespace GarrenBoozer.Vacuum

open Filter Set Topology Geometry NearAxis Matrix

/-- Agreement through the local flux tube preserves the measured strength
variations and all finite quasi-axisymmetry conditions at the axis. -/
theorem fixedBoozerObservations_congr_on_fluxTube
    {B X Y : ℝ × Vec3 ℝ → Vec3 ℝ} {scale : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hScale : ContinuousAt scale 0)
    (hChart : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z < L → X (δ,z) = Y (δ,z)) :
    (∀ m : ℤ, fixedBoozerStrengthMode m B X =ᶠ[𝓝 0] fixedBoozerStrengthMode m B Y) ∧
      ∀ n : ℕ, OriginalBoozerQAThrough n B X ↔ OriginalBoozerQAThrough n B Y := by
  let radius := fun w : Transverse => w 0^2 + w 1^2
  have hRadius : Continuous radius := by unfold radius; fun_prop
  have hFlux (δ t : ℝ) (w : Transverse) :
      diskPsi (scale δ) (transverseSlice t w) = scale δ * radius w/2 := by
    simp [radius,diskPsi,transverseSlice_coordinates]
  have hRadius₀ : radius 0 = 0 := by simp [radius]
  have hSmall (v : ℝ) : ∀ᶠ w : Transverse in 𝓝 0, v * radius w/2 < L := by
    have hCont : ContinuousAt (fun w : Transverse => v * radius w/2) 0 := by fun_prop
    exact hCont.eventually (Iio_mem_nhds (show v * radius 0/2 < L by simpa [hRadius₀] using hL))
  constructor
  · intro m
    filter_upwards [hSmall (scale 0)] with w hw
    have hFluxNear : ∀ᶠ δ in 𝓝 0, scale δ * radius w/2 < L :=
      ((hScale.mul continuousAt_const).div_const 2).eventually (Iio_mem_nhds hw)
    have hSlice : ∀ᶠ δ in 𝓝 0, ∀ t : ℝ, X (δ,transverseSlice t w) = Y (δ,transverseSlice t w) := by
      filter_upwards [hChart,hFluxNear] with δ hδ hNear
      intro t
      exact hδ _ ((hFlux δ t w).trans_lt hNear)
    unfold fixedBoozerStrengthMode
    congr 1
    funext t
    have hStrength : fixedBoozerStrength B X w =ᶠ[𝓝 (0,t)] fixedBoozerStrength B Y w := by
      have hFst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (0,t) := continuous_fst.continuousAt
      filter_upwards [hFst.eventually hSlice] with p hp
      simp only [fixedBoozerStrength,hp p.2]
    unfold familyVariation
    rw [hStrength.fderiv_eq]
  · intro n
    have hTaylor (k : ℕ) (t : ℝ) : ∀ᶠ δ in 𝓝 0,
        iteratedFDeriv ℝ k (fun w : Transverse => fixedBoozerStrength B X w (δ,t)) 0 =
          iteratedFDeriv ℝ k (fun w : Transverse => fixedBoozerStrength B Y w (δ,t)) 0 := by
      filter_upwards [hChart] with δ hδ
      have hEq : (fun w : Transverse => fixedBoozerStrength B X w (δ,t)) =ᶠ[𝓝 0]
          fun w => fixedBoozerStrength B Y w (δ,t) := by
        filter_upwards [hSmall (scale δ)] with w hw
        rw [fixedBoozerStrength,fixedBoozerStrength,hδ _ ((hFlux δ t w).trans_lt hw)]
      exact (hEq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
    unfold OriginalBoozerQAThrough
    constructor
    · intro h k hk t
      filter_upwards [h k hk t,hTaylor k t,hTaylor k 0] with δ hQA ht h₀
      exact ht.symm.trans (hQA.trans h₀)
    · intro h k hk t
      filter_upwards [h k hk t,hTaylor k t,hTaylor k 0] with δ hQA ht h₀
      exact ht.trans (hQA.trans h₀.symm)

/-- The original geometric-angle axis coordinates and their first
variations agree for charts that agree along the axis near the reference. -/
theorem axisBoozerVariations_congr
    {X Y : ℝ × Vec3 ℝ → Vec3 ℝ}
    (hAxis : ∀ᶠ δ in 𝓝 0, ∀ t : ℝ, X (δ,transverseSlice t 0) = Y (δ,transverseSlice t 0)) :
    familyVariation (fun p : ℝ × ℝ => geometricChartRadius (pairedBoozerChart X) ((p.1,0),p.2)) =
        familyVariation (fun p : ℝ × ℝ => geometricChartRadius (pairedBoozerChart Y) ((p.1,0),p.2)) ∧
      familyVariation (fun p : ℝ × ℝ => geometricChartHeight (pairedBoozerChart X) ((p.1,0),p.2)) =
        familyVariation (fun p : ℝ × ℝ => geometricChartHeight (pairedBoozerChart Y) ((p.1,0),p.2)) := by
  have hPair (t : ℝ) : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t), ∀ u : ℝ,
      pairedBoozerChart X ((p.1,0),u) = pairedBoozerChart Y ((p.1,0),u) := by
    have hFst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (0,t) := continuous_fst.continuousAt
    exact hFst.eventually hAxis
  have hInv (p : ℝ × ℝ) (hp : ∀ u : ℝ, pairedBoozerChart X ((p.1,0),u) =
      pairedBoozerChart Y ((p.1,0),u)) :
      periodicAngularInverse (geometricChartAngle (pairedBoozerChart X)) ((p.1,0),p.2) =
        periodicAngularInverse (geometricChartAngle (pairedBoozerChart Y)) ((p.1,0),p.2) := by
    unfold periodicAngularInverse
    apply congrArg (fun f : ℝ → ℝ => Function.invFun f p.2)
    funext u
    simp only [geometricChartAngle,hp u]
  constructor
  · funext t
    have hEq : (fun p : ℝ × ℝ => geometricChartRadius (pairedBoozerChart X) ((p.1,0),p.2))
        =ᶠ[𝓝 (0,t)] fun p : ℝ × ℝ => geometricChartRadius (pairedBoozerChart Y) ((p.1,0),p.2) := by
      filter_upwards [hPair t] with p hp
      simp only [geometricChartRadius,hInv p hp,hp]
    unfold familyVariation
    rw [hEq.fderiv_eq]
  · funext t
    have hEq : (fun p : ℝ × ℝ => geometricChartHeight (pairedBoozerChart X) ((p.1,0),p.2))
        =ᶠ[𝓝 (0,t)] fun p : ℝ × ℝ => geometricChartHeight (pairedBoozerChart Y) ((p.1,0),p.2) := by
      filter_upwards [hPair t] with p hp
      simp only [geometricChartHeight,hInv p hp,hp]
    unfold familyVariation
    rw [hEq.fderiv_eq]

/-- Return the rigidity implication to the original local magnetic labels. -/
theorem vacuum_rigidity_congr_on_fluxTube {m : ℤ}
    {B X Y : ℝ × Vec3 ℝ → Vec3 ℝ} {scale : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hScale : ContinuousAt scale 0)
    (hChart : ∀ᶠ δ in 𝓝 0, ∀ z : Vec3 ℝ, diskPsi (scale δ) z < L → X (δ,z) = Y (δ,z))
    (hBounds : ToroidalVacuumFamilyConclusions m Y B) (hQA : OriginalBoozerQAThrough 3 B X) :
    geometricAngularMode m (familyVariation
      (fun p : ℝ × ℝ => geometricChartRadius (pairedBoozerChart X) ((p.1,0),p.2))) = 0 ∧
      geometricAngularMode m (familyVariation
        (fun p : ℝ × ℝ => geometricChartHeight (pairedBoozerChart X) ((p.1,0),p.2))) = 0 := by
  have hAxis : ∀ᶠ δ in 𝓝 0, ∀ t : ℝ, X (δ,transverseSlice t 0) = Y (δ,transverseSlice t 0) := by
    filter_upwards [hChart] with δ hδ
    intro t
    exact hδ _ (by simpa [diskPsi,transverseSlice_coordinates] using hL)
  obtain ⟨hR,hZ⟩ := axisBoozerVariations_congr hAxis
  rw [hR,hZ]
  exact hBounds.2 (((fixedBoozerObservations_congr_on_fluxTube hL hScale hChart).2 3).mp hQA)

end GarrenBoozer.Vacuum
