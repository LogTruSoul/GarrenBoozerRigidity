import GarrenBoozer.Pressure.SecondAmplitudeUniqueness

/-! Extract homogeneous steps from modal polynomial data, retaining independent
higher-order shape terms. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Matrix

noncomputable section

local notation "A₂" => AmplitudeTwo ℂ

/-- Retain the transverse Taylor polynomials of the shape and its toroidal derivative. -/
def modalShapeTruncate (n : ℕ) (q : DiskJetData A₂) : DiskJetData A₂ :=
  ⟨fun i ↦ truncate n (q.shape i), fun i ↦ truncate n (q.toroidal i)⟩

/-- The homogeneous step supplied by an actual modal shape. Its toroidal
components are obtained by applying the coefficientwise angular derivative. -/
def modalHomogeneousShapeStep (n : ℕ) (q : DiskJetData A₂) : HomogeneousShapeStep A₂ n :=
  ⟨homogeneousComponent n (q.shape 2), homogeneousComponent n (q.shape 0),
    homogeneousComponent n (q.shape 1), homogeneousComponent_isHomogeneous ..,
    homogeneousComponent_isHomogeneous .., homogeneousComponent_isHomogeneous ..⟩

private theorem modalTruncate_succ_eq (n : ℕ) (p : DiskPolynomial A₂) :
    truncate n p + homogeneousComponent (n+1) p = truncate (n+1) p := by
  ext1 a
  by_cases h₁ : a.degree ≤ n
  · have h₂ : a.degree ≠ n+1 := by omega
    have h₃ : a.degree ≤ n+1 := by omega
    simp [coeff_truncate, coeff_homogeneousComponent, h₁, h₂, h₃]
  · by_cases h₂ : a.degree = n+1
    · simp [coeff_truncate, coeff_homogeneousComponent, h₁, h₂]
    · have h₃ : ¬ a.degree ≤ n+1 := by omega
      simp [coeff_truncate, coeff_homogeneousComponent, h₁, h₂, h₃]

/-- The retained full shape is a lower truncation plus the next homogeneous step.
The toroidal component is the actual one whenever its coefficients obey the modal derivative. -/
theorem modalShapeTruncate_succ_eq_apply (n : ℕ) (d : ℂ) (q : DiskJetData A₂)
    (h : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i)) :
    (modalHomogeneousShapeStep (n+1) q).apply (modalShapeTruncate n q) (diskAmplitudeAngle d) =
      modalShapeTruncate (n+1) q := by
  apply congrArg₂ DiskJetData.mk
  · funext i
    fin_cases i <;>
      simp [HomogeneousShapeStep.apply, singleShapeTerm, modalShapeTruncate,
        modalHomogeneousShapeStep, modalTruncate_succ_eq]
  · funext i
    fin_cases i <;>
      simp [HomogeneousShapeStep.apply, singleShapeTerm, modalShapeTruncate,
        modalHomogeneousShapeStep, diskAmplitudeAngle_homogeneousComponent, ← h, modalTruncate_succ_eq]

/-- Every polynomial modal shape has an arbitrary remainder above its retained truncation. -/
theorem modalShape_exists_higherRemainder (n : ℕ) (q : DiskJetData A₂) :
    ∃ r : DiskJetData A₂, r.VanishesBelow (n+1) ∧ q = modalShapeTruncate n q+r := by
  let t := modalShapeTruncate n q
  let r : DiskJetData A₂ := ⟨fun i ↦ q.shape i - t.shape i, fun i ↦ q.toroidal i - t.toroidal i⟩
  refine ⟨r, ?_, ?_⟩
  · intro i
    constructor
    · intro a ha
      change (q.shape i-truncate n (q.shape i)).coeff a = 0
      have h : a.degree ≤ n := by omega
      simp [coeff_truncate, h]
    · intro a ha
      change (q.toroidal i-truncate n (q.toroidal i)).coeff a = 0
      have h : a.degree ≤ n := by omega
      simp [coeff_truncate, h]
  · apply congrArg₂ DiskJetData.mk
    · funext i
      change q.shape i = truncate n (q.shape i)+(q.shape i-truncate n (q.shape i))
      ring
    · funext i
      change q.toroidal i = truncate n (q.toroidal i)+(q.toroidal i-truncate n (q.toroidal i))
      ring

/-- Modal derivative compatibility makes the actual polynomial a homogeneous step
on its lower truncation, followed by arbitrary higher-order shape data. -/
theorem modalShape_exists_step_and_higher (n : ℕ) (d : ℂ) (q : DiskJetData A₂)
    (h : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i)) :
    ∃ r : DiskJetData A₂, r.VanishesBelow (n+2) ∧
      q = (modalHomogeneousShapeStep (n+1) q).apply (modalShapeTruncate n q) (diskAmplitudeAngle d)+r := by
  obtain ⟨r, hr, hq⟩ := modalShape_exists_higherRemainder (n+1) q
  exact ⟨r, hr, hq.trans (congrArg (·+r) (modalShapeTruncate_succ_eq_apply n d q h).symm)⟩

private theorem jetSub {n : ℕ} {p p' q q' : DiskPolynomial A₂}
    (hp : JetEq n p p') (hq : JetEq n q q') : JetEq n (p-q) (p'-q') := by
  intro a ha
  simp [hp a ha, hq a ha]

private theorem jetDot {n : ℕ} {p p' q q' : ShapeVector A₂}
    (hp : ∀ i, JetEq n (p i) (p' i)) (hq : ∀ i, JetEq n (q i) (q' i)) :
    JetEq n (p ⬝ᵥ q) (p' ⬝ᵥ q') := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((hp 0).mul (hq 0)).add ((hp 1).mul (hq 1))).add ((hp 2).mul (hq 2))

private theorem jetCross {n : ℕ} {p p' q q' : ShapeVector A₂}
    (hp : ∀ i, JetEq n (p i) (p' i)) (hq : ∀ i, JetEq n (q i) (q' i)) :
    ∀ i, JetEq n ((p ⨯₃ q) i) ((p' ⨯₃ q') i) := by
  intro i
  fin_cases i <;> simp only [cross_apply]
  · exact jetSub ((hp 1).mul (hq 2)) ((hp 2).mul (hq 1))
  · exact jetSub ((hp 2).mul (hq 0)) ((hp 0).mul (hq 2))
  · exact jetSub ((hp 0).mul (hq 1)) ((hp 1).mul (hq 0))

private theorem jetHomogeneous_eq {n : ℕ} {p q : DiskPolynomial A₂} (h : JetEq n p q) :
    homogeneousComponent n p = homogeneousComponent n q := by
  ext1 a
  by_cases he : a.degree = n
  · simp [coeff_homogeneousComponent, he, h _ (by rw [he])]
  · simp [coeff_homogeneousComponent, he]

theorem modalJetEq_homogeneous_eq_of_le {m n : ℕ} {p q : DiskPolynomial A₂}
    (h : JetEq m p q) (hn : n ≤ m) : homogeneousComponent n p = homogeneousComponent n q :=
  jetHomogeneous_eq (fun a ha ↦ h a (ha.trans hn))

private theorem shapeHigherRawJetEq (n : ℕ) (q r : DiskJetData A₂) (hr : r.VanishesBelow (n+2))
    (L κ τ : A₂) (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial A₂) :
    JetEq n ((q+r).rawCovariant L κ τ pitch rhsA 0) (q.rawCovariant L κ τ pitch rhsA 0) ∧
    JetEq n ((q+r).rawCovariant L κ τ pitch rhsC 1) (q.rawCovariant L κ τ pitch rhsC 1) ∧
    JetEq (n+1) ((q+r).rawMetric L κ τ pitch rhsS) (q.rawMetric L κ τ pitch rhsS) ∧
    JetEq n ((q+r).rawJacobian L κ τ rhsJ) (q.rawJacobian L κ τ rhsJ) := by
  have hField (i : Fin 3) :
      JetEq (n+1) ((q+r).fieldLine L κ τ pitch i) (q.fieldLine L κ τ pitch i) := by
    intro a ha
    rw [DiskJetData.fieldLine_add]
    simp [hr.fieldLineChange L κ τ pitch i a (by omega)]
  have hField' (i : Fin 3) : JetEq n ((q+r).fieldLine L κ τ pitch i) (q.fieldLine L κ τ pitch i) :=
    fun a ha ↦ hField i a (by omega)
  have hPart (j : Fin 2) (i : Fin 3) : JetEq n ((q+r).partial j i) (q.partial j i) := by
    intro a ha
    rw [DiskJetData.partial_add]
    simp [show (r.partial j i).coeff a = 0 from (hr i).1.pderiv j a (by omega)]
  have hTangent (i : Fin 3) :
      JetEq n ((q+r).toroidalTangent L κ τ i) (q.toroidalTangent L κ τ i) := by
    intro a ha
    rw [DiskJetData.toroidalTangent_add]
    simp [hr.toroidalChange L κ τ i a (by omega)]
  exact ⟨jetSub (jetDot hField' (hPart 0)) (fun _ _ ↦ rfl),
    jetSub (jetDot hField' (hPart 1)) (fun _ _ ↦ rfl),
    jetSub (jetDot hField hField) (fun _ _ ↦ rfl),
    jetSub (jetDot (jetCross (hPart 0) (hPart 1)) hTangent) (fun _ _ ↦ rfl)⟩

/-- The retained triangular compatibility of the extracted step comes from
the actual modal raw rows. Transverse orders at least `n+2` do not enter. -/
theorem modalHomogeneousShapeStep_compatible_of_raw (n : ℕ) (d : ℂ) (q : DiskJetData A₂)
    (L κ τ : A₂) (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial A₂)
    (h : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hA : homogeneousComponent n (q.rawCovariant L κ τ pitch rhsA 0) = 0)
    (hC : homogeneousComponent n (q.rawCovariant L κ τ pitch rhsC 1) = 0)
    (hS : homogeneousComponent (n+1) (q.rawMetric L κ τ pitch rhsS) = 0)
    (hJ : homogeneousComponent n (q.rawJacobian L κ τ rhsJ) = 0) :
    (modalHomogeneousShapeStep (n+1) q).Compatible (modalShapeTruncate n q)
      (diskAmplitudeAngle d) L κ τ pitch rhsA rhsC rhsS rhsJ := by
  obtain ⟨r, hr, hq⟩ := modalShape_exists_higherRemainder (n+1) q
  obtain ⟨ha, hc, hs, hj⟩ := shapeHigherRawJetEq n (modalShapeTruncate (n+1) q) r hr L κ τ
    pitch rhsA rhsC rhsS rhsJ
  unfold HomogeneousShapeStep.Compatible
  dsimp only []
  rw [modalShapeTruncate_succ_eq_apply n d q h]
  rw [hq] at hA hC hS hJ
  exact ⟨(jetHomogeneous_eq ha).symm.trans hA, (jetHomogeneous_eq hc).symm.trans hC,
    (jetHomogeneous_eq hs).symm.trans hS, (jetHomogeneous_eq hj).symm.trans hJ⟩

/-- A pitch correction of transverse order at least `n` changes the field-line
vector only from order `n+1`. Metric target corrections of order at least
`n+1` also leave these low covariant and metric rows fixed. -/
theorem modalProfileHigher_rawJetEq (n : ℕ) (q : DiskJetData A₂) (L κ τ : A₂)
    (pitch pitchCorrection rhsA rhsS metricCorrection : DiskPolynomial A₂)
    (hPitch : VanishesBelow n pitchCorrection) (hMetric : VanishesBelow (n+1) metricCorrection) :
    (∀ j, JetEq n (q.rawCovariant L κ τ (pitch+pitchCorrection) rhsA j)
      (q.rawCovariant L κ τ pitch rhsA j)) ∧
    JetEq n (q.rawMetric L κ τ (pitch+pitchCorrection) (rhsS+metricCorrection))
      (q.rawMetric L κ τ pitch rhsS) := by
  have hField (i : Fin 3) :
      JetEq n (q.fieldLine L κ τ (pitch+pitchCorrection) i) (q.fieldLine L κ τ pitch i) := by
    let angular := uPoly*q.partial 1 i-vPoly*q.partial 0 i
    have hu : VanishesBelow 1 (uPoly : DiskPolynomial A₂) :=
      vanishesBelow_of_homogeneous (isHomogeneous_X _ _)
    have hv : VanishesBelow 1 (vPoly : DiskPolynomial A₂) :=
      vanishesBelow_of_homogeneous (isHomogeneous_X _ _)
    have hAngular : VanishesBelow 1 angular :=
      (hu.mul (vanishesBelow_zero _)).sub (hv.mul (vanishesBelow_zero _))
    have hDiff : q.fieldLine L κ τ (pitch+pitchCorrection) i =
        q.fieldLine L κ τ pitch i+pitchCorrection*angular := by
      simp only [DiskJetData.fieldLine, DiskJetData.fieldLineChange, Pi.add_apply, add_mul, angular]
      ring
    intro a ha
    rw [hDiff]
    simp [(hPitch.mul hAngular) a (by omega)]
  have hTarget : JetEq n (rhsS+metricCorrection) rhsS := by
    intro a ha
    simp [hMetric a (by omega)]
  exact ⟨fun _ ↦ jetSub (jetDot hField (fun _ _ _ ↦ rfl)) (fun _ _ ↦ rfl),
    jetSub (jetDot hField hField) hTarget⟩


/-- The leading ellipse at the normalized circular second-amplitude data. -/
def circularPressureSecondLeadingShape (d k k₂ σ σ₂ : ℂ) : DiskJetData A₂ :=
  let a := circularModalEllipseFactor k k₂
  let b : A₂ := ⟨0, σ, σ₂+k*σ⟩
  let c := circularModalCurvature k k₂
  let shape (L : A₂ → A₂) : ShapeVector A₂ :=
    ![C (L a)*uPoly, C (L b)*uPoly+C (L c)*vPoly, 0]
  ⟨shape id, shape (AmplitudeTwo.angle d)⟩

private theorem diskAmplitudeAngle_truncate (d : ℂ) (n : ℕ) (p : DiskPolynomial A₂) :
    diskAmplitudeAngle d (truncate n p) = truncate n (diskAmplitudeAngle d p) := by
  ext1 a
  simp only [coeff_diskAmplitudeAngle, coeff_truncate]
  split <;> simp [AmplitudeTwo.angle] <;> rfl

private theorem diskAmplitudeAngle_zero (d : ℂ) :
    diskAmplitudeAngle d (0 : DiskPolynomial A₂) = 0 := by
  ext1 a
  simp [AmplitudeTwo.angle] <;> rfl

/-- The leading ellipse uses the inverse curvature in the normal direction
and the curvature times the tilt in the `u` binormal coefficient. -/
theorem circularPressureSecondLeadingShape_pattern (d k k₂ σ σ₂ : ℂ) :
    (circularPressureSecondLeadingShape d k k₂ σ σ₂).shape =
      ![C (circularModalEllipseFactor k k₂)*uPoly,
        C (circularModalCurvature k k₂ * ⟨0, σ, σ₂⟩)*uPoly + C (circularModalCurvature k k₂)*vPoly, 0] := by
  have hb : (⟨0, σ, σ₂+k*σ⟩ : A₂) = circularModalCurvature k k₂ * (⟨0, σ, σ₂⟩ : A₂) := by
    apply AmplitudeTwo.ext <;> simp [circularModalCurvature] <;> ring
  simp only [circularPressureSecondLeadingShape, hb, id_eq]

theorem circularPressureSecondLeadingShape_toroidal (d k k₂ σ σ₂ : ℂ) (i : Fin 3) :
    (circularPressureSecondLeadingShape d k k₂ σ σ₂).toroidal i =
      diskAmplitudeAngle d ((circularPressureSecondLeadingShape d k k₂ σ σ₂).shape i) := by
  fin_cases i <;>
    simp [circularPressureSecondLeadingShape, diskAmplitudeAngle_add, diskAmplitudeAngle_zero,
      show ∀ a : A₂, diskAmplitudeAngle d (C a*uPoly) = C (AmplitudeTwo.angle d a)*uPoly from
        fun a ↦ by simpa using diskAmplitudeAngle_C_mul_u_pow d a 1,
      show ∀ a : A₂, diskAmplitudeAngle d (C a*vPoly) = C (AmplitudeTwo.angle d a)*vPoly from
        fun a ↦ by simpa using diskAmplitudeAngle_C_mul_v_pow d a 1]

/-- To identify the leading modal data, it suffices to identify the three
spatial shape polynomials. The toroidal coefficients then follow by differentiation. -/
theorem circularPressureSecondLeadingShape_of_polynomials (d k k₂ σ σ₂ : ℂ)
    (q : DiskJetData A₂) (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hX : truncate 1 (q.shape 0) = C (circularModalEllipseFactor k k₂)*uPoly)
    (hY : truncate 1 (q.shape 1) =
      C (circularModalCurvature k k₂ * ⟨0, σ, σ₂⟩)*uPoly + C (circularModalCurvature k k₂)*vPoly)
    (hZ : truncate 1 (q.shape 2) = 0) :
    modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂ := by
  let p := circularPressureSecondLeadingShape d k k₂ σ σ₂
  have hP : (modalShapeTruncate 1 q).shape = p.shape := by
    change _ = (circularPressureSecondLeadingShape d k k₂ σ σ₂).shape
    rw [circularPressureSecondLeadingShape_pattern]
    funext i
    fin_cases i
    · exact hX
    · exact hY
    · exact hZ
  apply congrArg₂ DiskJetData.mk hP
  funext i
  change truncate 1 (q.toroidal i) = p.toroidal i
  rw [hModal i, ← diskAmplitudeAngle_truncate, show truncate 1 (q.shape i) = p.shape i from congrFun hP i]
  exact (circularPressureSecondLeadingShape_toroidal d k k₂ σ σ₂ i).symm

end
end GarrenBoozer.Pressure
