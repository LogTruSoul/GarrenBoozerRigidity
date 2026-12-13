import GarrenBoozer.Pressure.ModalRigidity

/-! Applying the first-mode test to the cubic curl avoids extracting
an angular derivative of the discarded quartic longitudinal profile. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial

noncomputable section

private theorem firstModalDiskAngle_add (d : ℂ) (p q : DiskPolynomial FirstModalJet) :
    firstModalDiskAngle d (p+q) = firstModalDiskAngle d p+firstModalDiskAngle d q := by
  apply MvPolynomial.ext
  intro a
  simp only [AddMonoidAlgebra.coeff_add, coeff_firstModalDiskAngle]
  apply TrivSqZeroExt.ext
  · change (0 : ℂ) = 0+0
    simp
  · change d*((p.coeff a).snd+(q.coeff a).snd) = d*(p.coeff a).snd+d*(q.coeff a).snd
    ring

private theorem firstModalDiskAngle_zero (d : ℂ) :
    firstModalDiskAngle d 0 = 0 := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_firstModalDiskAngle]
  change firstModalAngle d 0 = 0
  apply TrivSqZeroExt.ext <;> simp [firstModalAngle]

private theorem firstModalDiskAngle_homogeneous (d : ℂ) {n : ℕ} {p : DiskPolynomial FirstModalJet}
    (hp : p.IsHomogeneous n) : (firstModalDiskAngle d p).IsHomogeneous n := by
  intro a ha
  apply hp
  intro h
  apply ha
  rw [coeff_firstModalDiskAngle, h]
  apply TrivSqZeroExt.ext <;> simp [firstModalAngle]

/-- The raw linear equations are obtained without assuming that the
first angular family has finite Fourier support. The same test excludes
extra first-order shape modes outside the axis response spectrum. -/
theorem circularPressure_first_of_one_modal_curlJet (c t : ℝ) (m : ℤ)
    (k σ τ : ℂ) (q : DiskJetData FirstModalJet) (hq : q.VanishesBelow 1) :
    let d := (m : ℂ)*Complex.I
    let κ := firstModalCurvature k
    let ρ := firstModalTorsion τ
    let P := MvPolynomial.map firstModalProject (circularPressureModalPitch c)
    let A := MvPolynomial.map firstModalProject (circularPressureModalCovariantU c)
    let B := MvPolynomial.map firstModalProject (circularPressureModalCovariantV c)
    let S := MvPolynomial.map firstModalProject (circularPressureModalMetric c t)
    let J := MvPolynomial.map firstModalProject (circularPressureModalJacobian c)
    (∀ i, q.toroidal i = firstModalDiskAngle d (q.shape i)) →
    firstModalEllipseFactor k*(q.partial 0 1).coeff 0 = ((0, σ) : FirstModalJet) →
    JetEq 2 (q.rawCovariant 1 κ ρ P A 0) 0 → JetEq 2 (q.rawCovariant 1 κ ρ P B 1) 0 →
    JetEq 3 (q.rawMetric 1 κ ρ P S) 0 → JetEq 2 (q.rawJacobian 1 κ ρ J) 0 →
    q.curlRow 3 1 κ ρ P A B = 0 →
    stagedPressureLinearCompatible c ((m : ℝ)^2) t k τ ∧
      (m ≠ 0 → k = 0 → τ = 0 →
        ∀ i a, a.degree ≤ 3 → ((q.shape i).coeff a).snd = 0) := by
  intro d κ ρ P A B S J hAngle hTilt hA hB hS hJ hCurl
  let inv := firstModalProject (AmplitudeTwo.scalar (1/4 : ℂ))
  have hInv : ((4 : ℕ) : FirstModalJet)*1*inv = 1 := by
    have h₄ : (4 : AmplitudeTwo ℂ) * AmplitudeTwo.scalar (1/4 : ℂ) = 1 := by
      rw [← map_ofNat AmplitudeTwo.scalar 4, ← map_mul]
      norm_num
    simpa only [inv, map_mul, map_ofNat, map_one, Nat.cast_ofNat, mul_one] using congrArg firstModalProject h₄
  obtain ⟨Z, _, hr, hA₃, hB₃, hS', hJ'⟩ := q.completeCubicGeometricRows hq 1 κ ρ inv P A B S J
    (firstModalDiskAngle d) (fun _ hp => firstModalDiskAngle_homogeneous d hp) hInv hA hB hS hJ hCurl
  let r := singleShapeTerm (firstModalDiskAngle d) 2 Z
  let s := q+r
  have hs : s.VanishesBelow 1 := hq.add (hr.mono (by decide))
  have hAngleR (i : Fin 3) : r.toroidal i = firstModalDiskAngle d (r.shape i) := by
    by_cases hi : i = 2
    · simp [r, singleShapeTerm, hi]
    · simp [r, singleShapeTerm, Pi.single_eq_of_ne hi, firstModalDiskAngle_zero]
  have hAngleS (i : Fin 3) : s.toroidal i = firstModalDiskAngle d (s.shape i) := by
    simp only [s, DiskJetData.toroidal_add, DiskJetData.shape_add, Pi.add_apply,
      firstModalDiskAngle_add, hAngle i, hAngleR i]
  have hTiltS : firstModalEllipseFactor k*(s.partial 0 1).coeff 0 = ((0, σ) : FirstModalJet) := by
    rw [show s = q+r from rfl, DiskJetData.partial_axis_add (hr.mono (by decide : 2 ≤ 4))]
    exact hTilt
  have hRows : circularPressureFirstActualRetainedRows c t τ k s := ⟨hA₃, hB₃, hS', hJ'⟩
  obtain ⟨hLead, hRic, hLinear⟩ :=
    circularPressure_linear_of_one_raw_first_jet c t m k σ τ s hs hAngleS hTiltS hRows
  refine ⟨hLinear, ?_⟩
  intro hm hk hτ
  have hd : d ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
  subst k
  subst τ
  intro i a ha
  have hZero := circularPressure_firstModalCoefficients_zero_of_zeroAxis c t d σ hd
    s hAngleS hLead hRic hRows i a ha
  have hz : (r.shape i).coeff a = 0 := (hr i).1 a (by omega)
  change (((q.shape i)+(r.shape i)).coeff a).snd = 0 at hZero
  rw [AddMonoidAlgebra.coeff_add] at hZero
  change (((q.shape i).coeff a)+(r.shape i).coeff a).snd = 0 at hZero
  rw [hz, add_zero] at hZero
  exact hZero

end

end GarrenBoozer.Pressure
