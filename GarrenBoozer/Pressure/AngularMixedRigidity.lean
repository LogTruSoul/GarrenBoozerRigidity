import GarrenBoozer.Pressure.AngularFirstRigidity
import GarrenBoozer.Pressure.AngularDoubledRigidity
import GarrenBoozer.Pressure.MixedModes
import GarrenBoozer.NearAxis.RetainedGeometricJet
import GarrenBoozer.Pressure.ModalResidualVariation

/-! The mixed-mode obstruction for actual angular traces of the
normalized retained pressure equations. Finite support of the first
variation is a conclusion of the first modal equation, not an input. -/

namespace GarrenBoozer.Pressure

open NearAxis AddCircle MvPolynomial
open scoped ComplexConjugate

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private abbrev Trace := AngularAmplitude (2*Real.pi)

private def AxisymmetricVariations (a : Trace) : Prop :=
  (∀ θ, a.linear θ = a.linear 0) ∧ (∀ θ, a.quadratic θ = a.quadratic 0)

structure CircularReferenceProfile (q : DiskPolynomial Trace) (q₀ : DiskPolynomial (AmplitudeTwo ℂ)) : Prop where
  axisymmetric : ∀ j, AxisymmetricVariations (q.coeff j)
  reference : MvPolynomial.map (AmplitudeTwo.scalar.comp angularReferenceValue) q = q₀

structure CircularPressureAngularJet (c t : ℝ) where
  jet : RetainedGeometricJet Trace
  compatible : jet.Compatible
  constantBackground : jet.CoefficientsIn (constantBackgroundAmplitudes (2*Real.pi))
  shapeOrder : jet.data.VanishesBelow 1
  shapeDegree : ∀ i, (jet.data.shape i).totalDegree ≤ 3
  speedReference : jet.speed.constant 0 = 1
  speedVariation : AxisymmetricVariations jet.speed
  curvatureReference : jet.curvature.constant 0 = 1
  torsionReference : jet.torsion.constant 0 = 0
  tiltReference : ((jet.data.partial 0 1).coeff 0).constant 0 = 0
  curvatureReal : ∀ θ, conj (jet.curvature.linear θ) = jet.curvature.linear θ
  torsionReal : ∀ θ, conj (jet.torsion.linear θ) = jet.torsion.linear θ
  pitchReference : CircularReferenceProfile jet.pitch (circularPressureModalPitch c)
  covariantUReference : CircularReferenceProfile jet.covariantU (circularPressureModalCovariantU c)
  covariantVReference : CircularReferenceProfile jet.covariantV (circularPressureModalCovariantV c)
  metricReference : CircularReferenceProfile jet.metric (circularPressureModalMetric c t)
  jacobianReference : CircularReferenceProfile jet.jacobian (circularPressureModalJacobian c)
  angularCoefficients : ∀ (i : Fin 3) (a : Fin 2 →₀ ℕ),
    let p := (jet.data.shape i).coeff a
    let pθ := (jet.data.toroidal i).coeff a
    pθ.constant 0 = 0 ∧ ∀ m : ℤ,
      fourierCoefficientCLM m pθ.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear ∧
      fourierCoefficientCLM m pθ.quadratic = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.quadratic

theorem CircularReferenceProfile.firstProjection {p : DiskPolynomial Trace}
    {p₀ : DiskPolynomial (AmplitudeTwo ℂ)} (h : CircularReferenceProfile p p₀)
    (hm : m ≠ 0) (hp : ∀ a, p.coeff a ∈ constantBackgroundAmplitudes (2*Real.pi)) :
    MvPolynomial.map (firstFourierAmplitudeHom (T := 2*Real.pi) m)
      (restrictPolynomialScalars _ p hp) = MvPolynomial.map firstModalProject p₀ := by
  rw [← h.reference, MvPolynomial.map_map]
  simpa only [MvPolynomial.map_map, RingHom.comp_assoc] using
    firstModalPolynomial_of_axisymmetricVariations m hm (restrictPolynomialScalars _ p hp)
      (MvPolynomial.map angularReferenceValue p)
      (by intro a; rw [coeff_restrictPolynomialScalars, coeff_map]; rfl)
      (by intro a θ; rw [coeff_restrictPolynomialScalars]; exact (h.axisymmetric a).1 θ)

theorem CircularReferenceProfile.highestProjection {p : DiskPolynomial Trace}
    {p₀ : DiskPolynomial (AmplitudeTwo ℂ)} (h : CircularReferenceProfile p p₀)
    (hm : 0 ≤ m) (hm₀ : m ≠ 0)
    (hp : ∀ a, p.coeff a ∈ boundedAngularAmplitudes (T := 2*Real.pi) m) :
    MvPolynomial.map (highestFourierAmplitudeHom (T := 2*Real.pi) m hm)
      (restrictPolynomialScalars _ p hp) = p₀ := by
  rw [← h.reference]
  simpa only [MvPolynomial.map_map] using
    modalPolynomial_of_axisymmetricVariations m hm hm₀ (restrictPolynomialScalars _ p hp)
      (MvPolynomial.map angularReferenceValue p)
      (by intro a; rw [coeff_restrictPolynomialScalars, coeff_map]; rfl)
      (by intro a θ; rw [coeff_restrictPolynomialScalars]; exact (h.axisymmetric a).1 θ)
      (by intro a θ; rw [coeff_restrictPolynomialScalars]; exact (h.axisymmetric a).2 θ)

private theorem CircularPressureAngularJet.restrict_data {c t : ℝ} (Q : CircularPressureAngularJet c t)
    (A : Subring Trace) (h : Q.jet.CoefficientsIn A) :
    (Q.jet.restrict A h).data.VanishesBelow 1 ∧
      (A.subtype (((Q.jet.restrict A h).data.partial 0 1).coeff 0)).constant 0 = 0 := by
  have hData : ((Q.jet.restrict A h).data.map A.subtype) = Q.jet.data :=
    congrArg RetainedGeometricJet.data (Q.jet.map_restrict A h)
  refine ⟨?_, ?_⟩
  · intro i
    constructor <;> intro a ha <;> apply Subtype.ext
    · rw [show (Q.jet.restrict A h).data.shape i = restrictPolynomialScalars A (Q.jet.data.shape i) (h.shape i) from rfl,
        coeff_restrictPolynomialScalars]
      exact (Q.shapeOrder i).1 a ha
    · rw [show (Q.jet.restrict A h).data.toroidal i = restrictPolynomialScalars A (Q.jet.data.toroidal i) (h.angularShape i) from rfl,
        coeff_restrictPolynomialScalars]
      exact (Q.shapeOrder i).2 a ha
  · rw [← DiskJetData.coeff_map_partial, hData]
    exact Q.tiltReference

theorem CircularPressureAngularJet.firstMode {c t : ℝ} (Q : CircularPressureAngularJet c t)
    (m : ℤ) (hm : m ≠ 0) :
    stagedPressureLinearCompatible c ((m : ℝ)^2) t
      (fourierCoefficientCLM m Q.jet.curvature.linear) (fourierCoefficientCLM m Q.jet.torsion.linear) ∧
    (fourierCoefficientCLM m Q.jet.curvature.linear = 0 → fourierCoefficientCLM m Q.jet.torsion.linear = 0 →
      ∀ i a, a.degree ≤ 3 → fourierCoefficientCLM m ((Q.jet.data.shape i).coeff a).linear = 0) := by
  let A := constantBackgroundAmplitudes (2*Real.pi)
  let r := Q.jet.restrict A Q.constantBackground
  obtain ⟨hq, ht₀⟩ := Q.restrict_data A Q.constantBackground
  obtain ⟨hA, hB, hS, hJ, hCurl⟩ := Q.compatible.restrict A Q.constantBackground
  have hL : firstFourierAmplitudeHom m r.speed = 1 := by
    apply TrivSqZeroExt.ext
    · exact Q.speedReference
    · exact fourierCoefficient_angleIndependent m hm Q.jet.speed.linear Q.speedVariation.1
  have hAngle (i : Fin 3) (a : Fin 2 →₀ ℕ) :
      ((r.data.toroidal i).coeff a).1.constant 0 = 0 ∧
        fourierCoefficientCLM m ((r.data.toroidal i).coeff a).1.linear =
          ((m : ℂ)*Complex.I)*fourierCoefficientCLM m ((r.data.shape i).coeff a).1.linear := by
    change _ ∧ _
    simp only [r, RetainedGeometricJet.restrict, DiskJetData.restrictScalars, coeff_restrictPolynomialScalars]
    exact ⟨(Q.angularCoefficients i a).1, ((Q.angularCoefficients i a).2 m).1⟩
  have hMain := circularPressure_first_of_angular_jet c t m r.data hq r.speed r.curvature r.torsion
    r.pitch r.covariantU r.covariantV r.metric r.jacobian hA hB hS hJ hCurl hAngle hL
    Q.curvatureReference Q.torsionReference (by rw [DiskJetData.coeff_map_partial]; exact ht₀)
    (Q.pitchReference.firstProjection hm Q.constantBackground.pitch)
    (Q.covariantUReference.firstProjection hm Q.constantBackground.covariantU)
    (Q.covariantVReference.firstProjection hm Q.constantBackground.covariantV)
    (Q.metricReference.firstProjection hm Q.constantBackground.metric)
    (Q.jacobianReference.firstProjection hm Q.constantBackground.jacobian)
  refine ⟨hMain.1, fun hk hτ i a ha => ?_⟩
  have hh := hMain.2 hm hk hτ i a ha
  simpa only [r, RetainedGeometricJet.restrict, DiskJetData.restrictScalars, coeff_restrictPolynomialScalars] using hh

private theorem CircularPressureAngularJet.highest {c t : ℝ} (Q : CircularPressureAngularJet c t)
    (M : ℤ) (hM : 2 ≤ M) (hκ : supportedWithin M Q.jet.curvature.linear)
    (hτ : supportedWithin M Q.jet.torsion.linear)
    (hQ : ∀ i a, supportedWithin M ((Q.jet.data.shape i).coeff a).linear ∧
      supportedWithin M ((Q.jet.data.toroidal i).coeff a).linear) :
    fourierCoefficientCLM M Q.jet.curvature.linear = 0 ∧ fourierCoefficientCLM M Q.jet.torsion.linear = 0 := by
  let A := boundedAngularAmplitudes (T := 2*Real.pi) M
  have hM₀ : M ≠ 0 := by omega
  have hM₁ : 0 ≤ M := by omega
  have hAxis (p : Trace) (hp : AxisymmetricVariations p) : supportedWithin M p.linear := by
    intro n hn
    have hn₀ : n ≠ 0 := by
      intro he
      subst n
      exact hn (Finset.mem_Icc.mpr ⟨by omega, hM₁⟩)
    exact fourierCoefficient_angleIndependent n hn₀ p.linear hp.1
  have hB : Q.jet.CoefficientsIn A :=
    ⟨fun i a => ⟨Q.constantBackground.shape i a, (hQ i a).1⟩,
      fun i a => ⟨Q.constantBackground.angularShape i a, (hQ i a).2⟩,
      ⟨Q.constantBackground.speed, hAxis _ Q.speedVariation⟩,
      ⟨Q.constantBackground.curvature, hκ⟩, ⟨Q.constantBackground.torsion, hτ⟩,
      fun a => ⟨Q.constantBackground.pitch a, hAxis _ (Q.pitchReference.axisymmetric a)⟩,
      fun a => ⟨Q.constantBackground.covariantU a, hAxis _ (Q.covariantUReference.axisymmetric a)⟩,
      fun a => ⟨Q.constantBackground.covariantV a, hAxis _ (Q.covariantVReference.axisymmetric a)⟩,
      fun a => ⟨Q.constantBackground.metric a, hAxis _ (Q.metricReference.axisymmetric a)⟩,
      fun a => ⟨Q.constantBackground.jacobian a, hAxis _ (Q.jacobianReference.axisymmetric a)⟩⟩
  let r := Q.jet.restrict A hB
  obtain ⟨hq, ht₀⟩ := Q.restrict_data A hB
  obtain ⟨hA, hC, hS, hJ, hCurl⟩ := Q.compatible.restrict A hB
  have hL : highestFourierAmplitudeHom M hM₁ r.speed = 1 := by
    change highestFourierAmplitude M Q.jet.speed = 1
    rw [highestFourierAmplitude_angleIndependent M hM₀ _ Q.speedVariation.1 Q.speedVariation.2,
      Q.speedReference, map_one]
  have hAngle (i : Fin 3) (a : Fin 2 →₀ ℕ) :
      let p := ((r.data.shape i).coeff a).1
      let pθ := ((r.data.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧
        fourierCoefficientCLM M pθ.linear = ((M : ℂ)*Complex.I)*fourierCoefficientCLM M p.linear ∧
        fourierCoefficientCLM (2*M) pθ.quadratic = ((↑(2*M : ℤ) : ℂ)*Complex.I)*
          fourierCoefficientCLM (2*M) p.quadratic := by
    simp only [r, RetainedGeometricJet.restrict, DiskJetData.restrictScalars, coeff_restrictPolynomialScalars]
    exact ⟨(Q.angularCoefficients i a).1, ((Q.angularCoefficients i a).2 M).1,
      ((Q.angularCoefficients i a).2 (2*M)).2⟩
  exact circularPressure_highest_of_angular_jet c t M hM r.data hq r.speed r.curvature r.torsion
    r.pitch r.covariantU r.covariantV r.metric r.jacobian hA hC hS hJ hCurl hAngle hL
    Q.curvatureReference Q.torsionReference
    (by rwa [DiskJetData.coeff_map_partial])
    (Q.pitchReference.highestProjection hM₁ hM₀ hB.pitch)
    (Q.covariantUReference.highestProjection hM₁ hM₀ hB.covariantU)
    (Q.covariantVReference.highestProjection hM₁ hM₀ hB.covariantV)
    (Q.metricReference.highestProjection hM₁ hM₀ hB.metric)
    (Q.jacobianReference.highestProjection hM₁ hM₀ hB.jacobian)

/-- The linear test forces bounded spectral support for all first
shapes. The highest nonrigid frequency, if present, then forces an
impossible doubled row in the same angular jet. -/
theorem CircularPressureAngularJet.mixed_rigidity {c t : ℝ} (Q : CircularPressureAngularJet c t)
    (m : ℤ) (hm : 2 ≤ m.natAbs) :
    fourierCoefficientCLM m Q.jet.curvature.linear = 0 ∧ fourierCoefficientCLM m Q.jet.torsion.linear = 0 := by
  by_contra h
  have hn : m ≤ -2 ∨ 2 ≤ m := by omega
  have hN : ∃ n : ℤ, (n ≤ -2 ∨ 2 ≤ n) ∧
      (fourierCoefficientCLM n Q.jet.curvature.linear ≠ 0 ∨
       fourierCoefficientCLM n Q.jet.torsion.linear ≠ 0) := by
    refine ⟨m, hn, ?_⟩
    by_cases hk : fourierCoefficientCLM m Q.jet.curvature.linear = 0
    · exact Or.inr fun ht => h ⟨hk, ht⟩
    · exact Or.inl hk
  obtain ⟨M, hM, hk, hτ, hQ, hNonzero⟩ := pressure_retainedAngular_spectrum c t Q.jet.curvature.linear
    Q.jet.torsion.linear Q.jet.data Q.curvatureReal Q.torsionReal
    (fun n hn => by
      have hn₀ : n ≠ 0 := by omega
      simpa only [Int.cast_pow] using (Q.firstMode n hn₀).1)
    hN Q.shapeDegree (fun n hn => (Q.firstMode n hn).2) (fun n i a => by
      rw [toroidalMultiplier_twoPi]
      exact ((Q.angularCoefficients i a).2 n).1)
  obtain ⟨hMκ, hMτ⟩ := Q.highest M hM hk hτ hQ
  exact hNonzero.elim (fun hn => hn hMκ) (fun hn => hn hMτ)

end

end GarrenBoozer.Pressure
