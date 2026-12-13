import GarrenBoozer.NearAxis.ResidualVariation
import GarrenBoozer.Pressure.DerivedSecondSymbol
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! First-mode raw extraction without a supposition on the first-order Fourier
support. Reindexing the first-order variable as the square of the amplitude
variable is an exact ring homomorphism. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Matrix Coefficients

noncomputable section

abbrev FirstModalJet := TrivSqZeroExt ℂ ℂ

/-- Discard the quadratic coefficient of a second-amplitude jet. -/
def firstModalProject : SecondShapeJet →+* FirstModalJet where
  toFun p := ((p.constant, p.linear) : FirstModalJet)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · rfl
    · let a : FirstModalJet := (p.constant, p.linear)
      let b : FirstModalJet := (q.constant, q.linear)
      change (p*q).linear = (a*b).snd
      rw [TrivSqZeroExt.snd_mul]
      simp [a, b, op_smul_eq_smul, smul_eq_mul, mul_comm]

/-- Send the first-amplitude variable to the square of the second-amplitude
variable. The latter square generates a square-zero ideal. -/
def firstModalLift : FirstModalJet →+* SecondShapeJet where
  toFun p := ⟨p.fst, 0, p.snd⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by apply AmplitudeTwo.ext <;> simp
  map_mul' _ _ := by
    apply AmplitudeTwo.ext <;> simp [op_smul_eq_smul, smul_eq_mul]

@[simp] theorem firstModalLift_apply (p : FirstModalJet) :
    firstModalLift p = ⟨p.fst, 0, p.snd⟩ := rfl

theorem firstModalLift_injective : Function.Injective firstModalLift := by
  intro p q h
  apply TrivSqZeroExt.ext
  · exact congrArg AmplitudeTwo.constant h
  · exact congrArg AmplitudeTwo.quadratic h

theorem firstModalLift_data_injective : Function.Injective (DiskJetData.map firstModalLift) := by
  intro p q h
  apply congrArg₂ DiskJetData.mk
  · funext i
    exact MvPolynomial.map_injective firstModalLift firstModalLift_injective
      (congrFun (congrArg DiskJetData.shape h) i)
  · funext i
    exact MvPolynomial.map_injective firstModalLift firstModalLift_injective
      (congrFun (congrArg DiskJetData.toroidal h) i)

def firstModalAngle (d : ℂ) (p : FirstModalJet) : FirstModalJet := (0, d*p.snd)

private def firstModalAngleAdd (d : ℂ) : FirstModalJet →+ FirstModalJet where
  toFun := firstModalAngle d
  map_zero' := by apply TrivSqZeroExt.ext <;> simp [firstModalAngle]
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · change (0 : ℂ) = 0+0
      norm_num
    · change d*(p.snd+q.snd) = d*p.snd+d*q.snd
      ring

/-- Toroidal differentiation multiplies the first-amplitude coefficient by `d`. -/
def firstModalDiskAngle (d : ℂ) (p : DiskPolynomial FirstModalJet) : DiskPolynomial FirstModalJet :=
  AddMonoidAlgebra.map (firstModalAngleAdd d) p

@[simp] theorem coeff_firstModalDiskAngle (d : ℂ) (p : DiskPolynomial FirstModalJet) (a : Fin 2 →₀ ℕ) :
    (firstModalDiskAngle d p).coeff a = firstModalAngle d (p.coeff a) :=
  coeff_addMonoidAlgebraMap (firstModalAngleAdd d) p a

/-- Reindexing the amplitude variable squares it, hence halves the frequency
parameter in the description of toroidal differentiation. -/
theorem firstModalLift_angle (d : ℂ) (p : FirstModalJet) :
    firstModalLift (firstModalAngle d p) = AmplitudeTwo.angle (d/2) (firstModalLift p) := by
  apply AmplitudeTwo.ext
  · rfl
  · simp [AmplitudeTwo.angle]
  · change d*p.snd = 2*(d/2)*p.snd
    ring

theorem firstModalLift_diskAngle (d : ℂ) (p : DiskPolynomial FirstModalJet) :
    MvPolynomial.map firstModalLift (firstModalDiskAngle d p) =
      diskAmplitudeAngle (d/2) (MvPolynomial.map firstModalLift p) := by
  ext1 a
  simp only [coeff_map, coeff_firstModalDiskAngle, coeff_diskAmplitudeAngle, firstModalLift_angle]

/-- Curvature and ellipse factor in the first-amplitude ring. -/
def firstModalCurvature (k : ℂ) : FirstModalJet := (1, k)

def firstModalEllipseFactor (k : ℂ) : FirstModalJet := (1, -k)

def firstModalTorsion (τ : ℂ) : FirstModalJet := (0, τ)

/-- The leading first-mode ellipse and its toroidal derivative. -/
def firstModalLeadingShape (d k σ : ℂ) : DiskJetData FirstModalJet :=
  let a := firstModalEllipseFactor k
  let b : FirstModalJet := (0, σ)
  let c := firstModalCurvature k
  let shape (L : FirstModalJet → FirstModalJet) : ShapeVector FirstModalJet :=
    ![C (L a)*uPoly, C (L b)*uPoly+C (L c)*vPoly, 0]
  ⟨shape id, shape (firstModalAngle d)⟩

theorem firstModalLift_leadingShape (d k σ : ℂ) :
    (firstModalLeadingShape d k σ).map firstModalLift =
      circularPressureSecondLeadingShape (d/2) 0 k 0 σ := by
  have hA : firstModalLift (firstModalEllipseFactor k) = circularModalEllipseFactor 0 k := by
    change (⟨1, 0, -k⟩ : SecondShapeJet) = _
    apply AmplitudeTwo.ext <;> norm_num [circularModalEllipseFactor]
  have hB : firstModalLift ((0, σ) : FirstModalJet) = (⟨0, 0, σ⟩ : SecondShapeJet) := rfl
  have hC : firstModalLift (firstModalCurvature k) = circularModalCurvature 0 k := rfl
  have hDA := (firstModalLift_angle d (firstModalEllipseFactor k)).trans
    (congrArg (AmplitudeTwo.angle (d/2)) hA)
  have hDB := (firstModalLift_angle d ((0, σ) : FirstModalJet)).trans
    (congrArg (AmplitudeTwo.angle (d/2)) hB)
  have hDC := (firstModalLift_angle d (firstModalCurvature k)).trans
    (congrArg (AmplitudeTwo.angle (d/2)) hC)
  apply congrArg₂ DiskJetData.mk
  · funext i
    fin_cases i <;>
      simp [DiskJetData.map, firstModalLeadingShape, circularPressureSecondLeadingShape,
        -firstModalLift_apply, uPoly, vPoly, hA, hB, hC] <;> exact hB
  · funext i
    fin_cases i <;>
      simp [DiskJetData.map, firstModalLeadingShape, circularPressureSecondLeadingShape,
        -firstModalLift_apply, uPoly, vPoly, hDA, hDB, hDC]

/-- The actual transverse truncation in the first-amplitude ring. -/
def firstModalShapeTruncate (n : ℕ) (q : DiskJetData FirstModalJet) : DiskJetData FirstModalJet :=
  ⟨fun i ↦ truncate n (q.shape i), fun i ↦ truncate n (q.toroidal i)⟩

theorem firstModalLift_shapeTruncate (n : ℕ) (q : DiskJetData FirstModalJet) :
    (firstModalShapeTruncate n q).map firstModalLift = modalShapeTruncate n (q.map firstModalLift) := by
  apply congrArg₂ DiskJetData.mk <;> funext i <;> ext1 a <;>
    simp only [DiskJetData.map, firstModalShapeTruncate, modalShapeTruncate, coeff_map, coeff_truncate] <;>
    split <;> simp <;> rfl

/-- A leading ellipse identified on the lifted raw data pulls back to the
actual first-amplitude data, since the amplitude reindexing is injective. -/
theorem firstModalLeading_of_liftLeading (d k σ : ℂ) (q : DiskJetData FirstModalJet)
    (h : modalShapeTruncate 1 (q.map firstModalLift) = circularPressureSecondLeadingShape (d/2) 0 k 0 σ) :
    firstModalShapeTruncate 1 q = firstModalLeadingShape d k σ := by
  apply firstModalLift_data_injective
  rw [firstModalLift_shapeTruncate, firstModalLift_leadingShape, h]

private def reindexProfiles : SecondShapeJet →+* SecondShapeJet := firstModalLift.comp firstModalProject

private theorem reindexProfiles_eq : firstModalLift.comp firstModalProject = reindexProfiles := rfl

private theorem reindexProfiles_scalar (z : ℂ) : reindexProfiles (AmplitudeTwo.scalar z) =
    AmplitudeTwo.scalar z := rfl

private theorem map_firstModalProfiles (c t : ℂ) :
    MvPolynomial.map reindexProfiles (circularPressureModalPitch c) = circularPressureModalPitch c ∧
    MvPolynomial.map reindexProfiles (circularPressureModalJacobian c) = circularPressureModalJacobian c ∧
    MvPolynomial.map reindexProfiles (circularPressureModalCovariantU c) = circularPressureModalCovariantU c ∧
    MvPolynomial.map reindexProfiles (circularPressureModalCovariantV c) = circularPressureModalCovariantV c ∧
    MvPolynomial.map reindexProfiles (circularPressureModalMetric c t) = circularPressureModalMetric c t := by
  let CS (z : ℂ) : DiskPolynomial SecondShapeJet := C (AmplitudeTwo.scalar z)
  let shear := -(5292*c^2+8127*c+5513)/2646
  let b30 := (7056*c^2+61992*c-1764*t+54373)/5292
  let T : DiskPolynomial SecondShapeJet := 1-2*uPoly+CS (-265/126-2*c)*uPoly^2+CS (-643/126+2*c)*vPoly^2
  let β : DiskPolynomial SecondShapeJet := CS (12/7)*vPoly+CS (3*(4*c-3)/7)*uPoly*vPoly
  let S : DiskPolynomial SecondShapeJet := 1-2*uPoly+CS (-247/126-2*c)*uPoly^2+CS (-625/126+2*c)*vPoly^2+
    CS (67/6+6*c-2*b30)*uPoly^3+CS (91/6-6*c-2*t)*uPoly*vPoly^2
  change MvPolynomial.map reindexProfiles (CS (1/3)+CS shear*(uPoly^2+vPoly^2)) =
      CS (1/3)+CS shear*(uPoly^2+vPoly^2) ∧ MvPolynomial.map reindexProfiles T = T ∧
    MvPolynomial.map reindexProfiles (T*(β*uPoly-CS (1/3)*vPoly)) = T*(β*uPoly-CS (1/3)*vPoly) ∧
    MvPolynomial.map reindexProfiles (T*(β*vPoly+CS (1/3)*uPoly)) = T*(β*vPoly+CS (1/3)*uPoly) ∧
    MvPolynomial.map reindexProfiles S = S
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [CS, T, β, S, uPoly, vPoly, map_add, map_sub, map_mul, map_pow,
      map_one, map_ofNat, map_C, map_X, reindexProfiles_scalar]

/-- The normalized raw retained equations in the first-amplitude ring. The
targets are the coefficient projection of the same cubic profiles used for A₂. -/
def circularPressureFirstActualRetainedRows (c t τ k : ℂ) (q : DiskJetData FirstModalJet) : Prop :=
  let p := MvPolynomial.map firstModalProject (circularPressureModalPitch c)
  let κ := firstModalCurvature k
  let T := firstModalTorsion τ
  JetEq 3 (q.rawCovariant 1 κ T p (MvPolynomial.map firstModalProject (circularPressureModalCovariantU c)) 0) 0 ∧
    JetEq 3 (q.rawCovariant 1 κ T p (MvPolynomial.map firstModalProject (circularPressureModalCovariantV c)) 1) 0 ∧
    JetEq 3 (q.rawMetric 1 κ T p (MvPolynomial.map firstModalProject (circularPressureModalMetric c t))) 0 ∧
    JetEq 2 (q.rawJacobian 1 κ T (MvPolynomial.map firstModalProject (circularPressureModalJacobian c))) 0

private theorem firstModalLift_jetEq_zero {n : ℕ} {p : DiskPolynomial FirstModalJet} (h : JetEq n p 0) :
    JetEq n (MvPolynomial.map firstModalLift p) 0 := by
  intro a ha
  simp [coeff_map, h a ha] <;> rfl

set_option maxHeartbeats 500000 in
/-- The raw first-mode jet equations lift before imposing a Riccati equation.
The actual torsion becomes the quadratic coefficient in the target ring. -/
theorem firstModalLift_actualRows_beforeRiccati (c t k τ : ℂ) (q : DiskJetData FirstModalJet)
    (h : circularPressureFirstActualRetainedRows c t τ k q) :
    let r := q.map firstModalLift
    let κ := circularModalCurvature 0 k
    let T : SecondShapeJet := ⟨0, 0, τ⟩
    JetEq 3 (r.rawCovariant 1 κ T (circularPressureModalPitch c) (circularPressureModalCovariantU c) 0) 0 ∧
      JetEq 3 (r.rawCovariant 1 κ T (circularPressureModalPitch c) (circularPressureModalCovariantV c) 1) 0 ∧
      JetEq 3 (r.rawMetric 1 κ T (circularPressureModalPitch c) (circularPressureModalMetric c t)) 0 ∧
      JetEq 2 (r.rawJacobian 1 κ T (circularPressureModalJacobian c)) 0 := by
  have hκ : firstModalLift (firstModalCurvature k) = circularModalCurvature 0 k := rfl
  have hτ : firstModalLift (firstModalTorsion τ) = (⟨0, 0, τ⟩ : SecondShapeJet) := rfl
  obtain ⟨hP, hJ, hA, hC, hS⟩ := map_firstModalProfiles c t
  obtain ⟨ha, hc, hs, hj⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [DiskJetData.map_rawCovariant, MvPolynomial.map_map, reindexProfiles_eq, hP, hA,
      hκ, hτ, map_one] using firstModalLift_jetEq_zero ha
  · simpa only [DiskJetData.map_rawCovariant, MvPolynomial.map_map, reindexProfiles_eq, hP, hC,
      hκ, hτ, map_one] using firstModalLift_jetEq_zero hc
  · simpa only [DiskJetData.map_rawMetric, MvPolynomial.map_map, reindexProfiles_eq, hP, hS,
      hκ, hτ, map_one] using firstModalLift_jetEq_zero hs
  · simpa only [DiskJetData.map_rawJacobian, MvPolynomial.map_map, reindexProfiles_eq, hJ,
      hκ, hτ, map_one] using firstModalLift_jetEq_zero hj

private theorem firstModalLift_actualRows (c t d k σ τ : ℂ) (q : DiskJetData FirstModalJet)
    (hRiccati : d*σ+2*τ = 0) (h : circularPressureFirstActualRetainedRows c t τ k q) :
    circularPressureSecondActualRetainedRows c t (d/2) 0 k 0 σ (q.map firstModalLift) := by
  have hTilt : τ = -(d/2)*σ := by linear_combination hRiccati/2
  have hτ : (⟨0, 0, τ⟩ : SecondShapeJet) = circularModalTorsion (d/2) 0 0 σ := by
    rw [hTilt]
    apply AmplitudeTwo.ext <;> norm_num [circularModalTorsion]
  have hRaw := firstModalLift_actualRows_beforeRiccati c t k τ q h
  dsimp only [] at hRaw
  rw [hτ] at hRaw
  exact hRaw

/-- The three staged first-mode equations follow from any actual retained
first-amplitude modal jet with the normalized leading ellipse. This uses
neither first Fourier support nor actual doubled-mode compatibility. -/
theorem circularPressure_linearRows_of_actualFirstModalJet (c t d k σ τ : ℂ)
    (q : DiskJetData FirstModalJet)
    (hModal : ∀ i, q.toroidal i = firstModalDiskAngle d (q.shape i))
    (hLeading : firstModalShapeTruncate 1 q = firstModalLeadingShape d k σ)
    (hRiccati : d*σ+2*τ = 0)
    (hRows : circularPressureFirstActualRetainedRows c t τ k q) (j : Fin 3) :
    stagedDoubledColumns c (-(d^2)/4) t 0 j*k+stagedDoubledColumns c (-(d^2)/4) t 1 j*τ = 0 := by
  let r := q.map firstModalLift
  have hModal' (i : Fin 3) : r.toroidal i = diskAmplitudeAngle (d/2) (r.shape i) := by
    change MvPolynomial.map firstModalLift (q.toroidal i) = _
    rw [hModal i, firstModalLift_diskAngle]
    rfl
  have hLeading' : modalShapeTruncate 1 r = circularPressureSecondLeadingShape (d/2) 0 k 0 σ := by
    rw [show r = q.map firstModalLift from rfl, ← firstModalLift_shapeTruncate, hLeading,
      firstModalLift_leadingShape]
  obtain ⟨h₂, h₃d, h₃a⟩ := circularPressureSecondModalObstructions_of_retainedRows c t (d/2) 0 k 0 σ r
    hModal' hLeading' (firstModalLift_actualRows c t d k σ τ q hRiccati hRows)
  have hE : circularPressureSecondAmplitudeRows c t (d/2) 0 k 0 σ j = 0 := by
    fin_cases j
    · exact h₂
    · exact h₃d
    · exact h₃a
  have hR₂ : (d/2)*σ+τ+(d/2)*0*0+(0^2+4*0^2)/6 = 0 := by
    linear_combination hRiccati/2
  rw [circularPressureSecondAmplitudeRows_eq c t (d/2) 0 k 0 σ τ hR₂] at hE
  have hf : circularPressureQuadraticForcing c t (d/2) 0 0 j = 0 := by
    simpa using circularPressureQuadraticForcing_smul c t (d/2) 0 0 0 j
  have hFreq : -((d/2)^2) = -(d^2)/4 := by ring
  simpa only [hFreq, hf, add_zero] using hE


/-- At a nonzero frequency with vanishing first curvature and torsion responses,
the actual first-amplitude shape coefficients vanish through the retained
cubic transverse order. The leading ellipse and raw profiles are normalized. -/
theorem circularPressure_firstModalCoefficients_zero_of_zeroAxis (c t d σ : ℂ) (hd : d ≠ 0)
    (q : DiskJetData FirstModalJet)
    (hModal : ∀ i, q.toroidal i = firstModalDiskAngle d (q.shape i))
    (hLeading : firstModalShapeTruncate 1 q = firstModalLeadingShape d 0 σ)
    (hRiccati : d*σ+2*0 = 0)
    (hRows : circularPressureFirstActualRetainedRows c t 0 0 q)
    (i : Fin 3) (a : Fin 2 →₀ ℕ) (ha : a.degree ≤ 3) : ((q.shape i).coeff a).snd = 0 := by
  have hσ : σ = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hd
    simpa using hRiccati
  subst σ
  let r := q.map firstModalLift
  have hModal' (j : Fin 3) : r.toroidal j = diskAmplitudeAngle (d/2) (r.shape j) := by
    change MvPolynomial.map firstModalLift (q.toroidal j) = _
    rw [hModal j, firstModalLift_diskAngle]
    rfl
  have hLeading' : modalShapeTruncate 1 r = circularPressureSecondLeadingShape (d/2) 0 0 0 0 := by
    rw [show r = q.map firstModalLift from rfl, ← firstModalLift_shapeTruncate, hLeading,
      firstModalLift_leadingShape]
  have h := circularPressureSecondZeroAxis_toroidal_coeff c t (d/2) r hModal' hLeading'
    (firstModalLift_actualRows c t d 0 0 0 q hRiccati hRows) i a ha
  have h' := congrArg AmplitudeTwo.quadratic h
  change ((MvPolynomial.map firstModalLift (q.toroidal i)).coeff a).quadratic = 0 at h'
  rw [coeff_map, hModal i, coeff_firstModalDiskAngle] at h'
  change d*((q.shape i).coeff a).snd = 0 at h'
  exact (mul_eq_zero.mp h').resolve_left hd

end
end GarrenBoozer.Pressure
