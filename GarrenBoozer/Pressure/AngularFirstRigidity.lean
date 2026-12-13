import GarrenBoozer.Pressure.FirstCurlRigidity
import GarrenBoozer.Pressure.FirstModalResidualVariation
import GarrenBoozer.NearAxis.RetainedOfRawGeometry

/-! Combining the first angular Fourier projection with the normalized
one-jet pressure theorem. Each mode is treated before finding the
maximum of the physical first-order spectrum. -/

namespace GarrenBoozer.Pressure

open NearAxis AddCircle MvPolynomial

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private abbrev Angular := constantBackgroundAmplitudes (2 * Real.pi)

/-- The first-mode equations use only the projected target jets.
A second-order strength correction can remain in the angular metric. -/
theorem circularPressure_first_of_angular_retainedJet (c t : ℝ) (m : ℤ)
    (q : DiskJetData Angular) (hq : q.VanishesBelow 1)
    (L κ τ : Angular) (P U V S J : DiskPolynomial Angular)
    (hRows : (⟨q,L,κ,τ,P,U,V,S,J⟩ : RetainedGeometricJet Angular).Compatible)
    (hAngle : ∀ (i : Fin 3) (a : Fin 2 →₀ ℕ),
      let p := ((q.shape i).coeff a).1
      let pθ := ((q.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧ fourierCoefficientCLM m pθ.linear =
        ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear) :
    let f := firstFourierAmplitudeHom (T := 2*Real.pi) m
    let r := q.map f
    let k := (f κ).snd
    let τ₁ := (f τ).snd
    f L = 1 → (f κ).fst = 1 → (f τ).fst = 0 → ((r.partial 0 1).coeff 0).fst = 0 →
    MvPolynomial.map f P = MvPolynomial.map firstModalProject (circularPressureModalPitch c) →
    JetEq 3 (MvPolynomial.map f U) (MvPolynomial.map firstModalProject (circularPressureModalCovariantU c)) →
    JetEq 3 (MvPolynomial.map f V) (MvPolynomial.map firstModalProject (circularPressureModalCovariantV c)) →
    JetEq 3 (MvPolynomial.map f S) (MvPolynomial.map firstModalProject (circularPressureModalMetric c t)) →
    JetEq 2 (MvPolynomial.map f J) (MvPolynomial.map firstModalProject (circularPressureModalJacobian c)) →
    stagedPressureLinearCompatible c ((m : ℝ)^2) t k τ₁ ∧
      (m ≠ 0 → k = 0 → τ₁ = 0 →
        ∀ i a, a.degree ≤ 3 → fourierCoefficientCLM m ((q.shape i).coeff a).1.linear = 0) := by
  intro f r k τ₁ hL hκ₀ hτ₀ hTilt₀ hP hU hV hM hJac
  have hκ : f κ = firstModalCurvature k := TrivSqZeroExt.ext hκ₀ rfl
  have hτ : f τ = firstModalTorsion τ₁ := TrivSqZeroExt.ext hτ₀ rfl
  let tilt := firstModalEllipseFactor k*(r.partial 0 1).coeff 0
  let σ := tilt.snd
  have hTilt : tilt = ((0, σ) : FirstModalJet) := by
    apply TrivSqZeroExt.ext
    · change (firstModalEllipseFactor k).fst * ((r.partial 0 1).coeff 0).fst = 0
      rw [hTilt₀, mul_zero]
    · rfl
  have hr : r.VanishesBelow 1 := by
    intro i
    constructor <;> intro a ha
    · simp only [r, DiskJetData.map, coeff_map, (hq i).1 a ha, map_zero]
    · simp only [r, DiskJetData.map, coeff_map, (hq i).2 a ha, map_zero]
  have hRows' := hRows.map f
  change (⟨r,f L,f κ,f τ,MvPolynomial.map f P,MvPolynomial.map f U,MvPolynomial.map f V,
    MvPolynomial.map f S,MvPolynomial.map f J⟩ : RetainedGeometricJet FirstModalJet).Compatible at hRows'
  rw [hL,hκ,hτ,hP] at hRows'
  obtain ⟨ha,hb,hs,hj,hc⟩ := hRows'.replaceTargets _ _ _ _
    (fun e he => (hJac e he).symm) (fun e he => (hM e he).symm)
    (fun e he => (hU e he).symm) (fun e he => (hV e he).symm)
  have hAll := circularPressure_first_of_one_modal_curlJet c t m k σ τ₁ r hr
    (firstModalShapeAngle_of_coefficients m q hAngle) hTilt ha hb hs hj hc
  refine ⟨hAll.1, fun hm hk ht i a ha' => ?_⟩
  have hshape := hAll.2 hm hk ht i a ha'
  change (f ((q.shape i).coeff a)).snd = 0
  simpa only [r, DiskJetData.map, coeff_map] using hshape

theorem circularPressure_first_of_angular_jet (c t : ℝ) (m : ℤ)
    (q : DiskJetData Angular) (hq : q.VanishesBelow 1)
    (L κ τ : Angular) (P U V S J : DiskPolynomial Angular)
    (hA : JetEq 2 (q.rawCovariant L κ τ P U 0) 0)
    (hB : JetEq 2 (q.rawCovariant L κ τ P V 1) 0)
    (hS : JetEq 3 (q.rawMetric L κ τ P S) 0)
    (hJ : JetEq 2 (q.rawJacobian L κ τ J) 0)
    (hCurl : q.curlRow 3 L κ τ P U V = 0)
    (hAngle : ∀ (i : Fin 3) (a : Fin 2 →₀ ℕ),
      let p := ((q.shape i).coeff a).1
      let pθ := ((q.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧ fourierCoefficientCLM m pθ.linear =
        ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear) :
    let f := firstFourierAmplitudeHom (T := 2*Real.pi) m
    let r := q.map f
    let k := (f κ).snd
    let τ₁ := (f τ).snd
    f L = 1 → (f κ).fst = 1 → (f τ).fst = 0 → ((r.partial 0 1).coeff 0).fst = 0 →
    MvPolynomial.map f P = MvPolynomial.map firstModalProject (circularPressureModalPitch c) →
    MvPolynomial.map f U = MvPolynomial.map firstModalProject (circularPressureModalCovariantU c) →
    MvPolynomial.map f V = MvPolynomial.map firstModalProject (circularPressureModalCovariantV c) →
    MvPolynomial.map f S = MvPolynomial.map firstModalProject (circularPressureModalMetric c t) →
    MvPolynomial.map f J = MvPolynomial.map firstModalProject (circularPressureModalJacobian c) →
    stagedPressureLinearCompatible c ((m : ℝ)^2) t k τ₁ ∧
      (m ≠ 0 → k = 0 → τ₁ = 0 →
        ∀ i a, a.degree ≤ 3 → fourierCoefficientCLM m ((q.shape i).coeff a).1.linear = 0) := by
  intro f r k τ₁ hL hκ hτ hTilt hP hU hV hM hJac
  exact circularPressure_first_of_angular_retainedJet c t m q hq L κ τ P U V S J
    ⟨hA,hB,hS,hJ,hCurl⟩ hAngle hL hκ hτ hTilt hP
    (fun e _ => congrArg (fun p : DiskPolynomial FirstModalJet => p.coeff e) hU)
    (fun e _ => congrArg (fun p : DiskPolynomial FirstModalJet => p.coeff e) hV)
    (fun e _ => congrArg (fun p : DiskPolynomial FirstModalJet => p.coeff e) hM)
    (fun e _ => congrArg (fun p : DiskPolynomial FirstModalJet => p.coeff e) hJac)

end

end GarrenBoozer.Pressure
