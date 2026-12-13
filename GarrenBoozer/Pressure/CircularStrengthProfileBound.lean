import GarrenBoozer.Pressure.PhysicalAngularGeometry
import GarrenBoozer.Pressure.AngularMixedRigidity
import GarrenBoozer.Pressure.AngularStrengthBound
import GarrenBoozer.Pressure.PhysicalStrengthTargets

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial AddCircle

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

local notation "Period" => (2*Real.pi)
local notation "Angle" => AddCircle Period
local notation "A" => AngularAmplitude Period
local notation "Refs" => constantBackgroundAmplitudes Period

private theorem angleIndependent_supported {m : ℤ} (hm : 0 ≤ m) (a : C(Angle,ℂ))
    (ha : ∀ θ, a θ = a 0) : supportedWithin m a := by
  intro n hn
  have hn₀ : n ≠ 0 := by
    intro he
    subst n
    exact hn (Finset.mem_Icc.mpr ⟨by omega,hm⟩)
  exact fourierCoefficient_angleIndependent n hn₀ a ha

/-- Recover the bounded first spectrum needed by the doubled-mode
proof from the axis alone, with the prescribed cubic strength and
normalized reference targets in the original angular traces. -/
theorem pressure_cubic_cost_of_circular_strength_profile (c t : ℝ) (m : ℤ) (hm : 2 ≤ m)
    (g : RetainedGeometricJet A) (hg : g.Compatible)
    (hShape : CircularPhysicalShape g.data g.speed g.curvature g.torsion)
    (hBack : g.CoefficientsIn Refs)
    (hSpeed₁ : ∀ θ : Angle, g.speed.linear θ = g.speed.linear 0)
    (hSpeed₂ : ∀ θ : Angle, g.speed.quadratic θ = g.speed.quadratic 0)
    (hκ : supportedWithin m g.curvature.linear) (hτ : supportedWithin m g.torsion.linear)
    (hPitch : CircularReferenceProfile g.pitch (circularPressureModalPitch c))
    (hU : CircularReferenceProfile g.covariantU (circularPressureModalCovariantU c))
    (hV : CircularReferenceProfile g.covariantV (circularPressureModalCovariantV c))
    (hJ : CircularReferenceProfile g.jacobian (circularPressureModalJacobian c))
    (S₀ strength : DiskPolynomial A) (weight : boundedAngularAmplitudes (T := Period) m)
    (hS₀ : CircularReferenceProfile S₀ (circularPressureModalMetric c t))
    (hSBack : ∀ e, S₀.coeff e ∈ Refs)
    (hMetric : JetEq 3 g.metric (S₀-C weight.val*strength))
    (hOrder : VanishesBelow 3 strength)
    (hPure : ∀ e, (strength.coeff e).constant = 0 ∧ (strength.coeff e).linear = 0)
    (hw : weight.val.constant 0 = 2)
    (hNonzero : fourierCoefficientCLM m g.curvature.linear ≠ 0 ∨
      fourierCoefficientCLM m g.torsion.linear ≠ 0) :
    let x := (m : ℝ)^2
    let k := fourierCoefficientCLM m g.curvature.linear
    let a := stagedPressureAmplitude c x k
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    stagedPressureLinearCompatible c x t k (fourierCoefficientCLM m g.torsion.linear) ∧
      ∃ z : DiskPolynomial (boundedAngularAmplitudes (T := Period) m),
        MvPolynomial.map (boundedAngularAmplitudes (T := Period) m).subtype z = strength ∧
        s^2*pressureUnitSquaredCost c x ≤ strengthSq
          (doubledCubicStrength (MvPolynomial.map (highestFourierAmplitudeHom m (by omega)) z)) := by
  intro x k a s
  let B := boundedAngularAmplitudes (T := Period) m
  let q := {g with metric := S₀-C weight.val*strength}
  have hq : q.Compatible :=
    hg.replaceTargets _ _ _ _ (fun _ _ => rfl) (fun e h => (hMetric e h).symm)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hGeo : CircularPhysicalShape q.data q.speed q.curvature q.torsion := hShape
  have hb : ∀ e, strength.coeff e ∈ B := by
    intro e
    refine ⟨?_,?_⟩
    · simp [(hPure e).1]
    · simp [supportedWithin,(hPure e).2]
  have hb₀ (e : Fin 2 →₀ ℕ) : strength.coeff e ∈ Refs := (hb e).1
  have hMetric_in (R : Subring A) (p z : DiskPolynomial A) (w : A)
      (hp : ∀ e, p.coeff e ∈ R) (hz : ∀ e, z.coeff e ∈ R) (hw : w ∈ R) :
      ∀ e, (p-C w*z).coeff e ∈ R := by
    intro e
    rw [coeff_sub,coeff_C_mul]
    exact R.sub_mem (hp e) (R.mul_mem hw (hz e))
  have hBack' : q.CoefficientsIn Refs :=
    ⟨hBack.shape,hBack.angularShape,hBack.speed,hBack.curvature,hBack.torsion,hBack.pitch,
      hBack.covariantU,hBack.covariantV,
      hMetric_in Refs S₀ strength _ hSBack hb₀ weight.property.1,hBack.jacobian⟩
  let base := q.restrict Refs hBack'
  obtain ⟨hBase,ht₀⟩ := hGeo.restrict_data q Refs hBack'
  let z₀ := restrictPolynomialScalars Refs strength hb₀
  let M₀ := restrictPolynomialScalars Refs S₀ hSBack
  let w₀ : Refs := ⟨weight.val,weight.property.1⟩
  have hBaseMetric : base.metric = M₀-C w₀*z₀ := by
    apply MvPolynomial.map_injective (Refs).subtype Subtype.val_injective
    simp only [base,RetainedGeometricJet.restrict,M₀,z₀,map_restrictPolynomialScalars,
      map_sub,map_mul,map_C]
    rfl
  have hFirst (n : ℤ) (hn : n ≠ 0) :
      stagedPressureLinearCompatible c ((n : ℝ)^2) t
        (fourierCoefficientCLM n g.curvature.linear) (fourierCoefficientCLM n g.torsion.linear) ∧
      (fourierCoefficientCLM n g.curvature.linear = 0 →
        fourierCoefficientCLM n g.torsion.linear = 0 → ∀ i e, e.degree ≤ 3 →
          fourierCoefficientCLM n ((g.data.shape i).coeff e).linear = 0) := by
    let f := firstFourierAmplitudeHom n (T := Period)
    have hL : f base.speed = 1 := by
      apply TrivSqZeroExt.ext
      · exact hShape.speedBackground 0
      · exact fourierCoefficient_angleIndependent n hn _ hSpeed₁
    have hZ₀ : MvPolynomial.map f z₀ = 0 := by
      apply MvPolynomial.ext
      intro e
      rw [coeff_map,coeff_restrictPolynomialScalars,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
      apply TrivSqZeroExt.ext
      · exact congrArg (fun v : C(Angle,ℂ) => v 0) (hPure e).1
      · change fourierCoefficientCLM n (strength.coeff e).linear = 0
        rw [(hPure e).2,map_zero]
    have hMetric' : MvPolynomial.map f base.metric =
        MvPolynomial.map firstModalProject (circularPressureModalMetric c t) := by
      rw [hBaseMetric,map_sub,map_mul,hZ₀,mul_zero]
      have hRef := hS₀.firstProjection hn hSBack
      change MvPolynomial.map f M₀ = _ at hRef
      rw [← hRef]
      simp [sub_eq_add_neg]
    have hAngle (i : Fin 3) (e : Fin 2 →₀ ℕ) :
        ((base.data.toroidal i).coeff e).val.constant 0 = 0 ∧
          fourierCoefficientCLM n ((base.data.toroidal i).coeff e).val.linear =
            ((n : ℂ)*Complex.I)*fourierCoefficientCLM n ((base.data.shape i).coeff e).val.linear := by
      simp only [base,RetainedGeometricJet.restrict,DiskJetData.restrictScalars,
        coeff_restrictPolynomialScalars]
      exact ⟨(hShape.angularCoefficients i e).1,((hShape.angularCoefficients i e).2 n).1⟩
    obtain ⟨hFirst,hZero⟩ := circularPressure_first_of_angular_retainedJet c t n base.data hBase
      base.speed base.curvature base.torsion base.pitch base.covariantU base.covariantV base.metric
      base.jacobian (hq.restrict Refs hBack') hAngle hL
      (hShape.curvatureBackground 0) (hShape.torsionBackground 0)
      (by rw [DiskJetData.coeff_map_partial]; exact ht₀)
      (hPitch.firstProjection hn hBack.pitch)
      (fun e _ => congrArg (fun v : DiskPolynomial FirstModalJet => v.coeff e)
        (hU.firstProjection hn hBack.covariantU))
      (fun e _ => congrArg (fun v : DiskPolynomial FirstModalJet => v.coeff e)
        (hV.firstProjection hn hBack.covariantV))
      (fun e _ => congrArg (fun v : DiskPolynomial FirstModalJet => v.coeff e) hMetric')
      (fun e _ => congrArg (fun v : DiskPolynomial FirstModalJet => v.coeff e)
        (hJ.firstProjection hn hBack.jacobian))
    refine ⟨hFirst,fun hk ht i e he => ?_⟩
    simpa only [base,RetainedGeometricJet.restrict,DiskJetData.restrictScalars,
      coeff_restrictPolynomialScalars] using hZero hn hk ht i e he
  have hSupport := pressure_shape_spectrum_of_axis_spectrum m (by omega) g.curvature.linear
    g.torsion.linear g.data hκ hτ hShape.shapeDegree
    (fun n hn => (hFirst n hn).2) (fun n i e => by
      rw [toroidalMultiplier_twoPi]
      exact ((hShape.angularCoefficients i e).2 n).1)
  have hProfile {p : DiskPolynomial A} {p₀ : DiskPolynomial (AmplitudeTwo ℂ)}
      (h : CircularReferenceProfile p p₀) (hc : ∀ e, p.coeff e ∈ Refs) : ∀ e, p.coeff e ∈ B :=
    fun e => ⟨hc e,angleIndependent_supported (by omega) _ (h.axisymmetric e).1⟩
  have hSB := hProfile hS₀ hSBack
  have hBound : q.CoefficientsIn B :=
    ⟨fun i e => ⟨hBack.shape i e,(hSupport i e).1⟩,
      fun i e => ⟨hBack.angularShape i e,(hSupport i e).2⟩,
      ⟨hBack.speed,angleIndependent_supported (by omega) _ hSpeed₁⟩,
      ⟨hBack.curvature,hκ⟩,⟨hBack.torsion,hτ⟩,hProfile hPitch hBack.pitch,
      hProfile hU hBack.covariantU,hProfile hV hBack.covariantV,
      hMetric_in B S₀ strength _ hSB hb weight.property,hProfile hJ hBack.jacobian⟩
  let r := q.restrict B hBound
  let z := restrictPolynomialScalars B strength hb
  let M := restrictPolynomialScalars B S₀ hSB
  let f := highestFourierAmplitudeHom m (T := Period) (by omega)
  obtain ⟨hr,hTilt⟩ := hGeo.restrict_data q B hBound
  have hZ : VanishesBelow 3 z := by
    intro e he
    apply Subtype.ext
    change ((restrictPolynomialScalars B strength hb).coeff e).val = 0
    rw [coeff_restrictPolynomialScalars]
    exact hOrder e he
  have hMetric'' : r.metric = M-C weight*z := by
    apply MvPolynomial.map_injective B.subtype Subtype.val_injective
    simp only [r,RetainedGeometricJet.restrict,M,z,map_restrictPolynomialScalars,
      map_sub,map_mul,map_C]
    rfl
  have hL : f r.speed = 1 := by
    change highestFourierAmplitude m g.speed = 1
    rw [highestFourierAmplitude_angleIndependent m (by omega) _ hSpeed₁ hSpeed₂,
      hShape.speedBackground 0,map_one]
  have hAngle (i : Fin 3) (e : Fin 2 →₀ ℕ) :
      ((r.data.toroidal i).coeff e).val.constant 0 = 0 ∧
        fourierCoefficientCLM m ((r.data.toroidal i).coeff e).val.linear =
          ((m : ℂ)*Complex.I)*fourierCoefficientCLM m ((r.data.shape i).coeff e).val.linear ∧
        fourierCoefficientCLM (2*m) ((r.data.toroidal i).coeff e).val.quadratic =
          ((↑(2*m : ℤ) : ℂ)*Complex.I)*fourierCoefficientCLM (2*m) ((r.data.shape i).coeff e).val.quadratic := by
    simp only [r,RetainedGeometricJet.restrict,DiskJetData.restrictScalars,coeff_restrictPolynomialScalars]
    exact ⟨(hShape.angularCoefficients i e).1,((hShape.angularCoefficients i e).2 m).1,
      ((hShape.angularCoefficients i e).2 (2*m)).2⟩
  have hLow (e : Fin 2 →₀ ℕ) : ((MvPolynomial.map f z).coeff e).constant = 0 ∧
      ((MvPolynomial.map f z).coeff e).linear = 0 := by
    rw [coeff_map,coeff_restrictPolynomialScalars]
    constructor
    · exact congrArg (fun v : C(Angle,ℂ) => v 0) (hPure e).1
    · change fourierCoefficientCLM m (strength.coeff e).linear = 0
      rw [(hPure e).2,map_zero]
  refine ⟨(hFirst m (by omega)).1,z,map_restrictPolynomialScalars _ _ _,?_⟩
  exact pressure_strengthSq_unitBound_of_angular_strengthProfile c t m hm r
    (hq.restrict B hBound) hr z M weight hZ (fun e _ => congrArg (fun p => p.coeff e) hMetric'')
    hAngle hw (fun e _ => (hLow e).1) (fun e _ => (hLow e).2) hL
    (hShape.curvatureBackground 0) (hShape.torsionBackground 0)
    (by rw [RetainedGeometricJet.map,DiskJetData.coeff_map_partial]; exact hTilt)
    (hPitch.highestProjection (by omega) (by omega) (hProfile hPitch hBack.pitch))
    (fun e _ => congrArg (fun p : DiskPolynomial (AmplitudeTwo ℂ) => p.coeff e)
      (hU.highestProjection (by omega) (by omega) (hProfile hU hBack.covariantU)))
    (fun e _ => congrArg (fun p : DiskPolynomial (AmplitudeTwo ℂ) => p.coeff e)
      (hV.highestProjection (by omega) (by omega) (hProfile hV hBack.covariantV)))
    (fun e _ => congrArg (fun p : DiskPolynomial (AmplitudeTwo ℂ) => p.coeff e)
      (hS₀.highestProjection (by omega) (by omega) hSB))
    (fun e _ => congrArg (fun p : DiskPolynomial (AmplitudeTwo ℂ) => p.coeff e)
      (hJ.highestProjection (by omega) (by omega) (hProfile hJ hBack.jacobian)))
    hNonzero

end

end GarrenBoozer.Pressure
