import GarrenBoozer.Pressure.AngularDoubledRigidity
import GarrenBoozer.Pressure.ModalStrengthGeometry
import GarrenBoozer.Pressure.CubicStrengthMode
import GarrenBoozer.NearAxis.RetainedOfRawGeometry

namespace GarrenBoozer.Pressure

open NearAxis AddCircle MvPolynomial

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- Apply the cubic-strength lower bound to a doubled Fourier coefficient
extracted from one angular shape and its geometric residuals. -/
theorem pressure_strengthSq_unitBound_of_angular_retainedJet (c t : ℝ) (m : ℤ) (hm : 2 ≤ m)
    (q : DiskJetData (boundedAngularAmplitudes (T := 2*Real.pi) m))
    (hq : q.VanishesBelow 1)
    (L κ τ : boundedAngularAmplitudes (T := 2*Real.pi) m)
    (P U V S J : DiskPolynomial (boundedAngularAmplitudes (T := 2*Real.pi) m))
    (z : Fin 4 → ℂ)
    (hRows : (⟨q,L,κ,τ,P,U,V,S,J⟩ : RetainedGeometricJet _).Compatible)
    (hAngle : ∀ (i : Fin 3) (a : Fin 2 →₀ ℕ),
      let p := ((q.shape i).coeff a).1
      let pθ := ((q.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧
        fourierCoefficientCLM m pθ.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear ∧
        fourierCoefficientCLM (2*m) pθ.quadratic = ((↑(2*m : ℤ) : ℂ)*Complex.I)*
          fourierCoefficientCLM (2*m) p.quadratic) :
    let f := highestFourierAmplitudeHom (T := 2*Real.pi) m (by omega)
    let r := q.map f
    let x := (m : ℝ)^2
    let a := stagedPressureAmplitude c x (f κ).linear
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    f L = 1 → (f κ).constant = 1 → (f τ).constant = 0 → ((r.partial 0 1).coeff 0).constant = 0 →
    MvPolynomial.map f P = circularPressureModalPitch c →
    JetEq 3 (MvPolynomial.map f U) (circularPressureModalCovariantU c) →
    JetEq 3 (MvPolynomial.map f V) (circularPressureModalCovariantV c) →
    JetEq 3 (MvPolynomial.map f S)
      (circularPressureModalMetric c t-2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z)) →
    JetEq 2 (MvPolynomial.map f J) (circularPressureModalJacobian c) →
    ((f κ).linear ≠ 0 ∨ (f τ).linear ≠ 0) →
    s^2*pressureUnitSquaredCost c x ≤ strengthSq z := by
  intro f r x a s hL hκ₀ hτ₀ hTilt₀ hP hU hV hM hJac hNonzero
  let k := (f κ).linear
  let k₂ := (f κ).quadratic
  let τ₁ := (f τ).linear
  let τ₂ := (f τ).quadratic
  have hκ : f κ = circularModalCurvature k k₂ := AmplitudeTwo.ext hκ₀ rfl rfl
  have hτ : f τ = ⟨0,τ₁,τ₂⟩ := AmplitudeTwo.ext hτ₀ rfl rfl
  obtain ⟨hr,hrAngle⟩ := modalGeometry_of_boundedAngularJet m hm q hq hAngle
  let tilt := circularModalEllipseFactor k k₂*(r.partial 0 1).coeff 0
  let σ := tilt.linear
  let σ₂ := tilt.quadratic
  have hTilt : tilt = ⟨0,σ,σ₂⟩ := by
    apply AmplitudeTwo.ext
    · change (circularModalEllipseFactor k k₂).constant*((r.partial 0 1).coeff 0).constant = 0
      rw [hTilt₀,mul_zero]
    · rfl
    · rfl
  have hRows' := hRows.map f
  change (⟨r,f L,f κ,f τ,MvPolynomial.map f P,MvPolynomial.map f U,MvPolynomial.map f V,
    MvPolynomial.map f S,MvPolynomial.map f J⟩ : RetainedGeometricJet SecondShapeJet).Compatible at hRows'
  rw [hL,hκ,hτ,hP] at hRows'
  have hComplete := hRows'.replaceTargets _ _ _ _
    (fun e he => (hJac e he).symm) (fun e he => (hM e he).symm)
    (fun e he => (hU e he).symm) (fun e he => (hV e he).symm)
  exact pressure_strengthSq_unitBound_of_one_retainedModalJet c t m (by omega)
    k k₂ σ σ₂ τ₁ τ₂ z r hr hNonzero hrAngle hTilt hComplete

/-- Raw cubic covariants imply the retained-curl version of the angular bound. -/
theorem pressure_strengthSq_unitBound_of_angular_jet (c t : ℝ) (m : ℤ) (hm : 2 ≤ m)
    (q : DiskJetData (boundedAngularAmplitudes (T := 2*Real.pi) m))
    (hq : q.VanishesBelow 1)
    (L κ τ : boundedAngularAmplitudes (T := 2*Real.pi) m)
    (P U V S J : DiskPolynomial (boundedAngularAmplitudes (T := 2*Real.pi) m))
    (z : Fin 4 → ℂ)
    (hA : JetEq 3 (q.rawCovariant L κ τ P U 0) 0)
    (hC : JetEq 3 (q.rawCovariant L κ τ P V 1) 0)
    (hS : JetEq 3 (q.rawMetric L κ τ P S) 0)
    (hJ : JetEq 2 (q.rawJacobian L κ τ J) 0)
    (hAngle : ∀ (i : Fin 3) (a : Fin 2 →₀ ℕ),
      let p := ((q.shape i).coeff a).1
      let pθ := ((q.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧
        fourierCoefficientCLM m pθ.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear ∧
        fourierCoefficientCLM (2*m) pθ.quadratic = ((↑(2*m : ℤ) : ℂ)*Complex.I)*
          fourierCoefficientCLM (2*m) p.quadratic) :
    let f := highestFourierAmplitudeHom (T := 2*Real.pi) m (by omega)
    let r := q.map f
    let x := (m : ℝ)^2
    let a := stagedPressureAmplitude c x (f κ).linear
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    f L = 1 → (f κ).constant = 1 → (f τ).constant = 0 → ((r.partial 0 1).coeff 0).constant = 0 →
    MvPolynomial.map f P = circularPressureModalPitch c →
    JetEq 3 (MvPolynomial.map f U) (circularPressureModalCovariantU c) →
    JetEq 3 (MvPolynomial.map f V) (circularPressureModalCovariantV c) →
    JetEq 3 (MvPolynomial.map f S)
      (circularPressureModalMetric c t-2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z)) →
    JetEq 2 (MvPolynomial.map f J) (circularPressureModalJacobian c) →
    ((f κ).linear ≠ 0 ∨ (f τ).linear ≠ 0) →
    s^2*pressureUnitSquaredCost c x ≤ strengthSq z := by
  apply pressure_strengthSq_unitBound_of_angular_retainedJet c t m hm q hq L κ τ P U V S J z ?_ hAngle
  refine ⟨fun e he => hA e (by omega),fun e he => hC e (by omega),hS,hJ,?_⟩
  rw [DiskJetData.curlRow,hA.homogeneous_eq le_rfl,hC.homogeneous_eq le_rfl]
  simp [transverseCurl]

/-- Apply the retained angular bound directly to the Fourier
coefficients of a cubic strength polynomial and its physical
metric weight. Only the reference value of the weight enters. -/
theorem pressure_strengthSq_unitBound_of_angular_strengthProfile
    (c t : ℝ) (m : ℤ) (hm : 2 ≤ m)
    (g : RetainedGeometricJet (boundedAngularAmplitudes (T := 2*Real.pi) m))
    (hRows : g.Compatible) (hq : g.data.VanishesBelow 1)
    (b S₀ : DiskPolynomial (boundedAngularAmplitudes (T := 2*Real.pi) m))
    (weight : boundedAngularAmplitudes (T := 2*Real.pi) m)
    (hb : VanishesBelow 3 b)
    (hMetric : JetEq 3 g.metric (S₀-C weight*b))
    (hAngle : ∀ (i : Fin 3) (e : Fin 2 →₀ ℕ),
      let p := ((g.data.shape i).coeff e).1
      let pθ := ((g.data.toroidal i).coeff e).1
      pθ.constant 0 = 0 ∧
        fourierCoefficientCLM m pθ.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear ∧
        fourierCoefficientCLM (2*m) pθ.quadratic = ((↑(2*m : ℤ) : ℂ)*Complex.I)*
          fourierCoefficientCLM (2*m) p.quadratic) :
    let f := highestFourierAmplitudeHom (T := 2*Real.pi) m (by omega)
    let r := g.map f
    let p := MvPolynomial.map f b
    let x := (m : ℝ)^2
    let a := stagedPressureAmplitude c x r.curvature.linear
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    (f weight).constant = 2 →
    (∀ e : Fin 2 →₀ ℕ, e.degree = 3 → (p.coeff e).constant = 0) →
    (∀ e : Fin 2 →₀ ℕ, e.degree = 3 → (p.coeff e).linear = 0) →
    r.speed = 1 → r.curvature.constant = 1 → r.torsion.constant = 0 →
    ((r.data.partial 0 1).coeff 0).constant = 0 →
    r.pitch = circularPressureModalPitch c →
    JetEq 3 r.covariantU (circularPressureModalCovariantU c) →
    JetEq 3 r.covariantV (circularPressureModalCovariantV c) →
    JetEq 3 (MvPolynomial.map f S₀) (circularPressureModalMetric c t) →
    JetEq 2 r.jacobian (circularPressureModalJacobian c) →
    (r.curvature.linear ≠ 0 ∨ r.torsion.linear ≠ 0) →
    s^2*pressureUnitSquaredCost c x ≤ strengthSq (doubledCubicStrength p) := by
  intro f r p x a s hw h₀ h₁ hL hκ hτ hTilt hP hU hV hS₀ hJ hNonzero
  have hb' : VanishesBelow 3 p := by
    intro e he
    rw [coeff_map,hb e he,map_zero]
  have hCorrection := cubicStrengthMode_normalizedMetric p (f weight) hw hb' h₀ h₁
  have hS : JetEq 3 r.metric (circularPressureModalMetric c t-
      2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm (doubledCubicStrength p))) := by
    have hMapped := hMetric.map f
    rw [map_sub,map_mul,map_C] at hMapped
    change JetEq 3 (MvPolynomial.map f g.metric) (MvPolynomial.map f S₀-C (f weight)*p) at hMapped
    intro e he
    change (MvPolynomial.map f g.metric).coeff e = _
    rw [hMapped e he,coeff_sub,hS₀ e he,hCorrection e he,coeff_sub]
  exact pressure_strengthSq_unitBound_of_angular_retainedJet c t m hm g.data hq g.speed
    g.curvature g.torsion g.pitch g.covariantU g.covariantV g.metric g.jacobian
    (doubledCubicStrength p) hRows hAngle hL hκ hτ hTilt hP hU hV hS hJ hNonzero

end

end GarrenBoozer.Pressure
