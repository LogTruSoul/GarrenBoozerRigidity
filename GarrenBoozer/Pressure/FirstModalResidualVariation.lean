import GarrenBoozer.NearAxis.FourierAmplitude
import GarrenBoozer.NearAxis.FourierSupport
import GarrenBoozer.NearAxis.EvaluatorNaturality
import GarrenBoozer.NearAxis.ClosedCovariantRows
import GarrenBoozer.NearAxis.ScalarRestriction
import GarrenBoozer.Pressure.FirstModalRawRows

/-! Linear modal reduction of the retained equations before imposing any
support condition. Angular data need only have constant reference traces. -/

namespace GarrenBoozer.Pressure

open NearAxis AddCircle MvPolynomial

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private abbrev Angular := constantBackgroundAmplitudes (2 * Real.pi)

theorem firstModalPolynomial_of_axisymmetricVariations (m : ℤ) (hm : m ≠ 0)
    (p : DiskPolynomial Angular) (b : DiskPolynomial ℂ)
    (h₀ : ∀ a, (p.coeff a).1.constant 0 = b.coeff a)
    (h₁ : ∀ a θ, (p.coeff a).1.linear θ = (p.coeff a).1.linear 0) :
    MvPolynomial.map (firstFourierAmplitudeHom (T := 2*Real.pi) m) p =
      MvPolynomial.map (firstModalProject.comp AmplitudeTwo.scalar) b := by
  apply MvPolynomial.ext
  intro a
  simp only [coeff_map]
  apply TrivSqZeroExt.ext
  · exact h₀ a
  · exact fourierCoefficient_angleIndependent m hm ((p.coeff a).1.linear) (h₁ a)

theorem firstModalShapeAngle_of_coefficients (m : ℤ) (q : DiskJetData Angular)
    (h : ∀ (i : Fin 3) (a : Fin 2 →₀ ℕ),
      let p := ((q.shape i).coeff a).1
      let pθ := ((q.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧ fourierCoefficientCLM m pθ.linear =
        ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear)
    (i : Fin 3) :
    let f := firstFourierAmplitudeHom (T := 2*Real.pi) m
    (q.map f).toroidal i = firstModalDiskAngle ((m : ℂ)*Complex.I) ((q.map f).shape i) := by
  intro f
  apply MvPolynomial.ext
  intro a
  obtain ⟨h₀, h₁⟩ := h i a
  simp only [DiskJetData.map, coeff_map, coeff_firstModalDiskAngle]
  apply TrivSqZeroExt.ext
  · exact h₀
  · exact h₁

theorem firstModalShapeAngle_of_weakDerivatives (m : ℤ) (q : DiskJetData Angular)
    (h : ∀ (i : Fin 3) (a : Fin 2 →₀ ℕ),
      let p := ((q.shape i).coeff a).1
      let pθ := ((q.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧ WeakToroidalDerivative p.linear pθ.linear)
    (i : Fin 3) :
    let f := firstFourierAmplitudeHom (T := 2*Real.pi) m
    (q.map f).toroidal i = firstModalDiskAngle ((m : ℂ)*Complex.I) ((q.map f).shape i) :=
  firstModalShapeAngle_of_coefficients m q (fun j a =>
    ⟨(h j a).1, by
      simpa only [fourierCoefficientCLM_apply, toroidalMultiplier_twoPi] using
        fourierCoeff_weakToroidalDerivative (h j a).2 m⟩) i

theorem firstModalGeometricJets_of_angularRows (m : ℤ)
    (q : DiskJetData Angular) (L κ τ : Angular) (p A C S J : DiskPolynomial Angular)
    (hA : JetEq 2 (q.rawCovariant L κ τ p A 0) 0)
    (hC : JetEq 2 (q.rawCovariant L κ τ p C 1) 0)
    (hS : JetEq 3 (q.rawMetric L κ τ p S) 0)
    (hJ : JetEq 2 (q.rawJacobian L κ τ J) 0)
    (hCurl : q.curlRow 3 L κ τ p A C = 0) :
    let f := firstFourierAmplitudeHom (T := 2*Real.pi) m
    let r := q.map f
    let pp := MvPolynomial.map f p
    let aa := MvPolynomial.map f A
    let cc := MvPolynomial.map f C
    JetEq 2 (r.rawCovariant (f L) (f κ) (f τ) pp aa 0) 0 ∧
      JetEq 2 (r.rawCovariant (f L) (f κ) (f τ) pp cc 1) 0 ∧
      JetEq 3 (r.rawMetric (f L) (f κ) (f τ) pp (MvPolynomial.map f S)) 0 ∧
      JetEq 2 (r.rawJacobian (f L) (f κ) (f τ) (MvPolynomial.map f J)) 0 ∧
      r.curlRow 3 (f L) (f κ) (f τ) pp aa cc = 0 := by
  intro f r pp aa cc
  exact ⟨by simpa only [r, pp, aa, DiskJetData.map_rawCovariant, map_zero] using hA.map f,
    by simpa only [r, pp, cc, DiskJetData.map_rawCovariant, map_zero] using hC.map f,
    by simpa only [r, pp, DiskJetData.map_rawMetric, map_zero] using hS.map f,
    by simpa only [r, DiskJetData.map_rawJacobian, map_zero] using hJ.map f,
    by simpa only [r, pp, aa, cc, map_diskCurlRow, map_zero] using congrArg (MvPolynomial.map f) hCurl⟩

end

end GarrenBoozer.Pressure
