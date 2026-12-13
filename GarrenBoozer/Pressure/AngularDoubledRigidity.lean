import GarrenBoozer.Pressure.ModalRigidity
import GarrenBoozer.NearAxis.FourierSupport
import GarrenBoozer.NearAxis.FourierAmplitude
import GarrenBoozer.NearAxis.EvaluatorNaturality
import GarrenBoozer.NearAxis.ScalarRestriction

/-! The highest Fourier mode and twice that mode are extracted from
the same angular jet. This applies to mixed angular tangents with
the first-order spectrum bound obtained from the linear equations. -/

namespace GarrenBoozer.Pressure

open NearAxis AddCircle MvPolynomial

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- Keep the first and doubled coefficients and the toroidal derivative
of the same angular shape. -/
theorem modalGeometry_of_boundedAngularJet (m : ℤ) (hm : 2 ≤ m)
    (q : DiskJetData (boundedAngularAmplitudes (T := 2*Real.pi) m))
    (hq : q.VanishesBelow 1)
    (hAngle : ∀ (i : Fin 3) (a : Fin 2 →₀ ℕ),
      let p := ((q.shape i).coeff a).1
      let pθ := ((q.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧
        fourierCoefficientCLM m pθ.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear ∧
        fourierCoefficientCLM (2*m) pθ.quadratic = ((↑(2*m : ℤ) : ℂ)*Complex.I)*
          fourierCoefficientCLM (2*m) p.quadratic) :
    let f := highestFourierAmplitudeHom (T := 2*Real.pi) m (by omega)
    let r := q.map f
    r.VanishesBelow 1 ∧ ∀ i, r.toroidal i = diskAmplitudeAngle ((m : ℂ)*Complex.I) (r.shape i) := by
  intro f r
  constructor
  · intro i
    constructor <;> intro a ha
    · simp only [r,DiskJetData.map,coeff_map,(hq i).1 a ha,map_zero]
    · simp only [r,DiskJetData.map,coeff_map,(hq i).2 a ha,map_zero]
  · intro i
    apply MvPolynomial.ext
    intro a
    obtain ⟨hp₀,hp₁,hp₂⟩ := hAngle i a
    simp only [r,DiskJetData.map,coeff_map,coeff_diskAmplitudeAngle]
    change highestFourierAmplitude m ((q.toroidal i).coeff a).1 =
      AmplitudeTwo.angle ((m : ℂ)*Complex.I) (highestFourierAmplitude m ((q.shape i).coeff a).1)
    rw [← toroidalMultiplier_twoPi m]
    apply highestFourierAmplitude_angle_of_coefficients hp₀
    · rwa [toroidalMultiplier_twoPi]
    · rwa [toroidalMultiplier_twoPi]

theorem circularPressure_highest_of_angular_jet (c t : ℝ) (m : ℤ) (hm : 2 ≤ m)
    (q : DiskJetData (boundedAngularAmplitudes (T := 2*Real.pi) m))
    (hq : q.VanishesBelow 1)
    (L κ τ : boundedAngularAmplitudes (T := 2*Real.pi) m)
    (P U V S J : DiskPolynomial (boundedAngularAmplitudes (T := 2*Real.pi) m))
    (hA : JetEq 2 (q.rawCovariant L κ τ P U 0) 0)
    (hB : JetEq 2 (q.rawCovariant L κ τ P V 1) 0)
    (hS : JetEq 3 (q.rawMetric L κ τ P S) 0)
    (hJ : JetEq 2 (q.rawJacobian L κ τ J) 0)
    (hCurl : q.curlRow 3 L κ τ P U V = 0)
    (hAngle : ∀ (i : Fin 3) (a : Fin 2 →₀ ℕ),
      let p := ((q.shape i).coeff a).1
      let pθ := ((q.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧
        fourierCoefficientCLM m pθ.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear ∧
        fourierCoefficientCLM (2*m) pθ.quadratic = ((↑(2*m : ℤ) : ℂ)*Complex.I)*
          fourierCoefficientCLM (2*m) p.quadratic) :
    let f := highestFourierAmplitudeHom (T := 2*Real.pi) m (by omega)
    let r := q.map f
    f L = 1 → (f κ).constant = 1 → (f τ).constant = 0 → ((r.partial 0 1).coeff 0).constant = 0 →
    MvPolynomial.map f P = circularPressureModalPitch c →
    MvPolynomial.map f U = circularPressureModalCovariantU c →
    MvPolynomial.map f V = circularPressureModalCovariantV c →
    MvPolynomial.map f S = circularPressureModalMetric c t →
    MvPolynomial.map f J = circularPressureModalJacobian c →
    fourierCoefficientCLM m κ.1.linear = 0 ∧ fourierCoefficientCLM m τ.1.linear = 0 := by
  intro f r hL hκ₀ hτ₀ hTilt₀ hP hU hV hM hJac
  let d := (m : ℂ)*Complex.I
  let k := (f κ).linear
  let k₂ := (f κ).quadratic
  let τ₁ := (f τ).linear
  let τ₂ := (f τ).quadratic
  have hκ : f κ = circularModalCurvature k k₂ := AmplitudeTwo.ext hκ₀ rfl rfl
  have hτ : f τ = ⟨0, τ₁, τ₂⟩ := AmplitudeTwo.ext hτ₀ rfl rfl
  obtain ⟨hr,hrAngle⟩ := modalGeometry_of_boundedAngularJet m hm q hq hAngle
  let tilt := circularModalEllipseFactor k k₂*(r.partial 0 1).coeff 0
  let σ := tilt.linear
  let σ₂ := tilt.quadratic
  have hTilt : tilt = ⟨0, σ, σ₂⟩ := by
    apply AmplitudeTwo.ext
    · change (circularModalEllipseFactor k k₂).constant * ((r.partial 0 1).coeff 0).constant = 0
      rw [hTilt₀, mul_zero]
    · rfl
    · rfl
  have hma : 2 ≤ m.natAbs := by omega
  exact circularPressure_rigidity_of_one_modal_curlJet c t m hma k k₂ σ σ₂ τ₁ τ₂ r hr hrAngle hTilt
    (by simpa only [r, DiskJetData.map_rawCovariant, hL, hκ, hτ, hP, hU, map_zero] using hA.map f)
    (by simpa only [r, DiskJetData.map_rawCovariant, hL, hκ, hτ, hP, hV, map_zero] using hB.map f)
    (by simpa only [r, DiskJetData.map_rawMetric, hL, hκ, hτ, hP, hM, map_zero] using hS.map f)
    (by simpa only [r, DiskJetData.map_rawJacobian, hL, hκ, hτ, hJac, map_zero] using hJ.map f)
    (by simpa only [r, map_diskCurlRow, hL, hκ, hτ, hP, hU, hV, map_zero] using
      congrArg (MvPolynomial.map f) hCurl)

end

end GarrenBoozer.Pressure
