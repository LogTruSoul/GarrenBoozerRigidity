import GarrenBoozer.NearAxis.ResidualVariation
import GarrenBoozer.NearAxis.FourierAmplitude
import GarrenBoozer.Pressure.SecondAmplitudeUniqueness

/-! Fourier extraction of the actual leading and doubled harmonics of
the four retained geometric residuals. -/

namespace GarrenBoozer.Pressure

open NearAxis AddCircle MvPolynomial

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

theorem modalPolynomial_of_axisymmetricVariations (m : ℤ) (hm : 0 ≤ m) (hm₀ : m ≠ 0)
    (p : DiskPolynomial (boundedAngularAmplitudes (T := T) m)) (b : DiskPolynomial ℂ)
    (h₀ : ∀ d, (p.coeff d).1.constant 0 = b.coeff d)
    (h₁ : ∀ d θ, (p.coeff d).1.linear θ = (p.coeff d).1.linear 0)
    (h₂ : ∀ d θ, (p.coeff d).1.quadratic θ = (p.coeff d).1.quadratic 0) :
    MvPolynomial.map (highestFourierAmplitudeHom (T := T) m hm) p =
      MvPolynomial.map AmplitudeTwo.scalar b := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_map]
  change highestFourierAmplitude m (p.coeff d).1 = AmplitudeTwo.scalar (b.coeff d)
  rw [highestFourierAmplitude_angleIndependent m hm₀ _ (h₁ d) (h₂ d), h₀ d]

/-- Truncating the radial shape before projecting the angular trace
ensures only the proven radial orders of its weak derivative are used. -/
theorem modalShapeAngle_truncate_of_weakDerivatives (m : ℤ) (hm : 0 ≤ m) (n : ℕ)
    (q : DiskJetData (boundedAngularAmplitudes (T := T) m)) (i : Fin 3)
    (h : ∀ a : Fin 2 →₀ ℕ, a.degree ≤ n →
      let p := ((q.shape i).coeff a).1
      let pθ := ((q.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧ WeakToroidalDerivative p.linear pθ.linear ∧
        WeakToroidalDerivative p.quadratic pθ.quadratic) :
    let f := highestFourierAmplitudeHom (T := T) m hm
    truncate n ((q.map f).toroidal i) =
      diskAmplitudeAngle (2*Real.pi*Complex.I*m/T) (truncate n ((q.map f).shape i)) := by
  intro f
  apply MvPolynomial.ext
  intro a
  rw [coeff_truncate, coeff_diskAmplitudeAngle, coeff_truncate]
  by_cases ha : a.degree ≤ n
  · simp only [ha, ↓reduceIte, DiskJetData.map, coeff_map]
    obtain ⟨h₀, h₁, h₂⟩ := h a ha
    exact highestFourierAmplitude_angle (m := m) (p := ((q.shape i).coeff a).1)
      (pθ := ((q.toroidal i).coeff a).1) h₀ h₁ h₂
  · simp only [ha, ↓reduceIte]
    apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle]

theorem modalRawJacobian_of_angularRows (m : ℤ) (hm : 0 ≤ m)
    (q : DiskJetData (boundedAngularAmplitudes (T := T) m))
    (L κ τ : boundedAngularAmplitudes (T := T) m)
    (rhs : DiskPolynomial (boundedAngularAmplitudes (T := T) m))
    (h : JetEq 2 (q.rawJacobian L κ τ rhs) 0) :
    let f := highestFourierAmplitudeHom (T := T) m hm
    JetEq 2 ((q.map f).rawJacobian (f L) (f κ) (f τ) (MvPolynomial.map f rhs)) 0 := by
  intro f
  rw [← DiskJetData.map_rawJacobian]
  intro d hd
  rw [coeff_map, h d hd]
  simp

theorem modalRawMetric_of_angularRows (m : ℤ) (hm : 0 ≤ m)
    (q : DiskJetData (boundedAngularAmplitudes (T := T) m))
    (L κ τ : boundedAngularAmplitudes (T := T) m)
    (p rhs : DiskPolynomial (boundedAngularAmplitudes (T := T) m))
    (h : JetEq 3 (q.rawMetric L κ τ p rhs) 0) :
    let f := highestFourierAmplitudeHom (T := T) m hm
    JetEq 3 ((q.map f).rawMetric (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhs)) 0 := by
  intro f
  rw [← DiskJetData.map_rawMetric]
  intro d hd
  rw [coeff_map, h d hd]
  simp

theorem modalRawCovariant_of_angularRows (m : ℤ) (hm : 0 ≤ m)
    (q : DiskJetData (boundedAngularAmplitudes (T := T) m))
    (L κ τ : boundedAngularAmplitudes (T := T) m)
    (p rhs : DiskPolynomial (boundedAngularAmplitudes (T := T) m)) (j : Fin 2)
    (h : JetEq 3 (q.rawCovariant L κ τ p rhs j) 0) :
    let f := highestFourierAmplitudeHom (T := T) m hm
    JetEq 3 ((q.map f).rawCovariant (f L) (f κ) (f τ) (MvPolynomial.map f p) (MvPolynomial.map f rhs) j) 0 := by
  intro f
  rw [← DiskJetData.map_rawCovariant]
  intro d hd
  rw [coeff_map, h d hd]
  simp

/-- A weak toroidal derivative of the angular shape data becomes the
coefficientwise derivative in the highest-mode amplitude algebra. -/
theorem modalShapeAngle_of_weakDerivatives (m : ℤ) (hm : 0 ≤ m)
    (q : DiskJetData (boundedAngularAmplitudes (T := T) m))
    (h : ∀ (i : Fin 3) (a : Fin 2 →₀ ℕ),
      let p := ((q.shape i).coeff a).1
      let pθ := ((q.toroidal i).coeff a).1
      pθ.constant 0 = 0 ∧ WeakToroidalDerivative p.linear pθ.linear ∧
        WeakToroidalDerivative p.quadratic pθ.quadratic) (i : Fin 3) :
    let f := highestFourierAmplitudeHom (T := T) m hm
    (q.map f).toroidal i = diskAmplitudeAngle (2*Real.pi*Complex.I*m/T) ((q.map f).shape i) := by
  intro f
  apply MvPolynomial.ext
  intro a
  simp only [DiskJetData.map, coeff_map, coeff_diskAmplitudeAngle]
  obtain ⟨h₀, h₁, h₂⟩ := h i a
  exact highestFourierAmplitude_angle (m := m) (p := ((q.shape i).coeff a).1)
    (pθ := ((q.toroidal i).coeff a).1) h₀ h₁ h₂

end

end GarrenBoozer.Pressure
