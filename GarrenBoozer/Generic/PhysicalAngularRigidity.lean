import GarrenBoozer.Generic.AngularReferenceProfiles
import GarrenBoozer.Generic.PhysicalFirstShapeSupport
import GarrenBoozer.Generic.PhysicalDoubledModes

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial AddCircle Pressure
open scoped ComplexConjugate

noncomputable section

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
local notation "Angle" => AddCircle (2*Real.pi)
local notation "A" => AngularAmplitude (2*Real.pi)
local notation "B" => constantBackgroundAmplitudes (2*Real.pi)

private theorem restrictedShape_degree (g : RetainedGeometricJet A) (S : Subring A)
    (hS : g.CoefficientsIn S) (hShape : CircularPhysicalShape g.data g.speed g.curvature g.torsion)
    (i : Fin 3) : ((g.restrict S hS).data.shape i).totalDegree ≤ 3 := by
  let q := g.restrict S hS
  have hMap : MvPolynomial.map S.subtype (q.data.shape i) = g.data.shape i :=
    congrArg (fun r : RetainedGeometricJet A => r.data.shape i) (g.map_restrict S hS)
  have hSupp := support_map_of_injective (q.data.shape i) (f := S.subtype) Subtype.val_injective
  rw [hMap] at hSupp
  change (q.data.shape i).totalDegree ≤ 3
  simpa only [totalDegree,← hSupp] using hShape.shapeDegree i

private theorem circularFirstShape_zero_of_angularReferenceProfiles
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular) (m : ℤ) (hm : m ≠ 0)
    (g : RetainedGeometricJet A) (hRows : g.Compatible) (hBack : g.CoefficientsIn B)
    (hShape : CircularPhysicalShape g.data g.speed g.curvature g.torsion)
    (hSpeed : ∀ θ : Angle, g.speed.linear θ = g.speed.linear 0)
    (hP : CircularAngularReferenceProfiles x y g)
    (hk : fourierCoefficientCLM m g.curvature.linear = 0)
    (ht : fourierCoefficientCLM m g.torsion.linear = 0) :
    ∀ i j, fourierCoefficientCLM m ((g.data.shape i).coeff j).linear = 0 := by
  let q := g.restrict B hBack
  let s := AmplitudeTwo.scalar.comp Complex.ofRealHom
  let v := (TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom
  obtain ⟨hq,hTilt⟩ := hShape.restrict_data g B hBack
  have hL : firstFourierAmplitudeHom m q.speed = 1 := by
    apply TrivSqZeroExt.ext
    · exact hShape.speedBackground 0
    · exact fourierCoefficient_angleIndependent m hm g.speed.linear hSpeed
  have hAngle (i : Fin 3) (e : Fin 2 →₀ ℕ) :
      ((q.data.toroidal i).coeff e).1.constant 0 = 0 ∧
      fourierCoefficientCLM m ((q.data.toroidal i).coeff e).1.linear =
        ((m : ℂ)*Complex.I)*fourierCoefficientCLM m ((q.data.shape i).coeff e).1.linear := by
    simp only [q,RetainedGeometricJet.restrict,DiskJetData.restrictScalars,coeff_restrictPolynomialScalars]
    exact ⟨(hShape.angularCoefficients i e).1,((hShape.angularCoefficients i e).2 m).1⟩
  have hs : firstModalProject.comp s = v := by ext z : 1; rfl
  have hc : (circularTargets x y s).map firstModalProject = circularTargets x y v := by
    rw [circularTargets_map,hs]
  have hTransfer {n : ℕ} {a b c : DiskPolynomial (TrivSqZeroExt ℂ ℂ)}
      (h : JetEq n a b) (he : b = c) : JetEq n a c := he ▸ h
  have hZero := circularFirstShape_zero_of_angularProjection x y hx m hm q hq (hRows.restrict B hBack)
    (restrictedShape_degree g B hBack hShape) hAngle (hShape.curvatureBackground 0)
    (hShape.torsionBackground 0) hTilt hL
    ((hP.pitch.firstProjection hm hBack.pitch).trans (congrArg CircularTargets.pitch hc))
    (hTransfer (hP.jacobian.firstProjection m hm hBack.jacobian) (congrArg CircularTargets.jacobian hc))
    (hTransfer (hP.metric.firstProjection m hm hBack.metric) (congrArg CircularTargets.metric hc))
    (hTransfer (hP.covariantU.firstProjection m hm hBack.covariantU) (congrArg CircularTargets.covariantU hc))
    (hTransfer (hP.covariantV.firstProjection m hm hBack.covariantV) (congrArg CircularTargets.covariantV hc)) hk ht
  intro i j
  simpa only [q,RetainedGeometricJet.restrict,DiskJetData.restrictScalars,coeff_restrictPolynomialScalars] using hZero i j

/-- Mixed-mode rigidity for the actual circular angular data and
reference profiles. The support bound is obtained by the first-order
chart polynomial, then used in the doubled quadratic projection. -/
theorem CircularFrequencyChart.physicalAngular_mixedRigidity
    (chart : CircularFrequencyChart) (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular)
    (n : ℕ) (hDegree : (chart.modulus x y 1).natDegree = n+1)
    (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0) (hNorm : chart.canonicalCoordinateDet x y hx n h₀ ≠ 0)
    (g : RetainedGeometricJet A) (hRows : g.Compatible) (hBack : g.CoefficientsIn B)
    (hShape : CircularPhysicalShape g.data g.speed g.curvature g.torsion)
    (hSpeed₁ : ∀ θ : Angle, g.speed.linear θ = g.speed.linear 0)
    (hSpeed₂ : ∀ θ : Angle, g.speed.quadratic θ = g.speed.quadratic 0)
    (hP : CircularAngularReferenceProfiles x y g) :
    ∀ m : ℤ, 2 ≤ m.natAbs → fourierCoefficientCLM m g.curvature.linear = 0 ∧
      fourierCoefficientCLM m g.torsion.linear = 0 := by
  intro m hm
  by_contra hNonzero
  have hFirst (j : ℤ) (hj : j ≠ 0) :=
    circularFirstModeRows_of_angularReferenceProfiles x y hx j hj g hRows hBack hShape hSpeed₁ hP
  have hPoly : chart.modulus x y 1 ≠ 0 := fun he => h₀ (by rw [he,Polynomial.coeff_zero])
  obtain ⟨M,hM,hκM,hτM,hQM,hM₁⟩ := chart.exists_highestRetainedSpectrum x y hPoly g.data
    g.curvature.linear g.torsion.linear hShape.curvatureReal hShape.torsionReal (fun j _ hj => hFirst j hj)
    ⟨m,hm,by tauto⟩
    (fun j hj hk ht => circularFirstShape_zero_of_angularReferenceProfiles
      x y hx j hj g hRows hBack hShape hSpeed₁ hP hk ht)
    (fun j i e => ((hShape.angularCoefficients i e).2 j).1)
  have hM₀ : M ≠ 0 := by omega
  have hMpos : 0 ≤ M := by omega
  let S := boundedAngularAmplitudes (T := 2*Real.pi) M
  have hConst (v : A) (hv : v ∈ B) (hL : ∀ θ : Angle, v.linear θ = v.linear 0) : v ∈ S := by
    refine ⟨hv,?_⟩
    intro j hj
    have hj₀ : j ≠ 0 := by
      intro he
      subst j
      exact hj (Finset.mem_Icc.mpr ⟨by omega,hMpos⟩)
    exact fourierCoefficient_angleIndependent j hj₀ v.linear hL
  have hBounded : g.CoefficientsIn S :=
    ⟨fun i e => ⟨hBack.shape i e,(hQM i e).1⟩,fun i e => ⟨hBack.angularShape i e,(hQM i e).2⟩,
      hConst _ hBack.speed hSpeed₁,⟨hBack.curvature,hκM⟩,⟨hBack.torsion,hτM⟩,
      fun e => hConst _ (hBack.pitch e) (hP.pitch.axisymmetric e).1,
      fun e => hConst _ (hBack.covariantU e) (hP.covariantU.1.axisymmetric e).1,
      fun e => hConst _ (hBack.covariantV e) (hP.covariantV.1.axisymmetric e).1,
      fun e => hConst _ (hBack.metric e) (hP.metric.1.axisymmetric e).1,
      fun e => hConst _ (hBack.jacobian e) (hP.jacobian.1.axisymmetric e).1⟩
  let q := g.restrict S hBounded
  let f := highestFourierAmplitudeHom (T := 2*Real.pi) M hMpos
  obtain ⟨hq,hTilt⟩ := hShape.restrict_data g S hBounded
  have hL : f q.speed = 1 := by
    change highestFourierAmplitude M g.speed = 1
    rw [highestFourierAmplitude_angleIndependent M hM₀ _ hSpeed₁ hSpeed₂,
      hShape.speedBackground 0,map_one]
  have hAngle (i : Fin 3) (e : Fin 2 →₀ ℕ) :
      let p := ((q.data.shape i).coeff e).1
      let v := ((q.data.toroidal i).coeff e).1
      v.constant 0 = 0 ∧
        fourierCoefficientCLM M v.linear = ((M : ℂ)*Complex.I)*fourierCoefficientCLM M p.linear ∧
        fourierCoefficientCLM (2*M) v.quadratic = (2*((M : ℂ)*Complex.I))*
          fourierCoefficientCLM (2*M) p.quadratic := by
    simp only [q,RetainedGeometricJet.restrict,DiskJetData.restrictScalars,coeff_restrictPolynomialScalars]
    obtain ⟨hc,hd⟩ := hShape.angularCoefficients i e
    refine ⟨hc,(hd M).1,?_⟩
    rw [(hd (2*M)).2]
    push_cast
    ring
  have hDouble := circularDoubledRows_of_angularProjection x y hx M hM q hq (hRows.restrict S hBounded)
    (restrictedShape_degree g S hBounded hShape) hAngle (hShape.curvatureBackground 0) (hShape.torsionBackground 0)
    hTilt hL (hP.pitch.highestProjection hMpos hM₀ hBounded.pitch)
    (hP.jacobian.highestProjection M hMpos hM₀ hBounded.jacobian)
    (hP.metric.highestProjection M hMpos hM₀ hBounded.metric)
    (hP.covariantU.highestProjection M hMpos hM₀ hBounded.covariantU)
    (hP.covariantV.highestProjection M hMpos hM₀ hBounded.covariantV)
  have hRig := chart.toroidalMode_rigidity x y hx n hDegree h₀ hNorm M hM₀
    (fourierCoefficientCLM M g.curvature.linear) (fourierCoefficientCLM M g.torsion.linear)
    (f q.curvature).quadratic (f q.torsion).quadratic (hFirst M hM₀) hDouble
  exact hM₁.elim (fun h => h hRig.1) (fun h => h hRig.2)

end
end GarrenBoozer.Generic
