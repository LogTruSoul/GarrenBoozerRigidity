import GarrenBoozer.Pressure.ModalAxisAssembly
import GarrenBoozer.Pressure.RawDoubledObstruction
import GarrenBoozer.Pressure.FirstModalRawRows
import GarrenBoozer.NearAxis.ClosedCovariantRows

/-! One arbitrary normalized raw modal jet suffices for the first and
second pressure obstruction. The ellipse and Riccati relations are
derived from that same jet. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial

noncomputable section

private abbrev A₂ := AmplitudeTwo ℂ

private theorem diskVanishesBelow_one_iff {p : DiskPolynomial A₂} :
    VanishesBelow 1 p ↔ p.coeff 0 = 0 := by
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h j hj
    have hn : j.degree = 0 := by omega
    rwa [(Finsupp.degree_eq_zero_iff j).mp hn]

private theorem firstComponent_product_of_zeroAxis (p q : DiskPolynomial A₂)
    (hq : q.coeff 0 = 0) : homogeneousComponent 1 (p*q) = C (p.coeff 0)*homogeneousComponent 1 q := by
  have hp : VanishesBelow 1 (p-C (p.coeff 0)) :=
    diskVanishesBelow_one_iff.mpr (by simp)
  have hz := (hp.mul (diskVanishesBelow_one_iff.mpr hq)).homogeneousComponent_eq_zero (by decide : 1 < 1+1)
  rw [sub_mul, map_sub, homogeneousComponent_C_mul] at hz
  exact sub_eq_zero.mp hz

private theorem modal_zeroCoeff_of_JetEq {n : ℕ} {p : DiskPolynomial A₂}
    (h : JetEq n p 0) : p.coeff 0 = 0 := by
  simpa using h 0 (by simp)

private theorem modal_firstComponent_of_JetEq {n : ℕ} {p : DiskPolynomial A₂}
    (h : JetEq n p 0) (hn : 1 ≤ n) : homogeneousComponent 1 p = 0 := by
  apply MvPolynomial.ext
  intro a
  by_cases he : a.degree = 1
  · simpa [coeff_homogeneousComponent, he] using h a (he.le.trans hn)
  · simp [coeff_homogeneousComponent, he]

theorem circularPressureModalProfiles_axis (c t : ℂ) :
    (circularPressureModalPitch c).coeff 0 = AmplitudeTwo.scalar (1/3) ∧
    (circularPressureModalJacobian c).coeff 0 = 1 ∧
    (circularPressureModalCovariantU c).coeff 0 = 0 ∧
    (circularPressureModalCovariantV c).coeff 0 = 0 ∧
    homogeneousComponent 1 (circularPressureModalCovariantU c) = -(C (AmplitudeTwo.scalar (1/3))*vPoly) ∧
    homogeneousComponent 1 (circularPressureModalCovariantV c) = C (AmplitudeTwo.scalar (1/3))*uPoly ∧
    homogeneousComponent 1 (circularPressureModalMetric c t) = -(C (2 : A₂)*uPoly) := by
  let a : A₂ := AmplitudeTwo.scalar (1/3)
  let s := AmplitudeTwo.scalar (-(5292*c^2+8127*c+5513)/2646)
  let T : DiskPolynomial A₂ := 1-2*uPoly+C (AmplitudeTwo.scalar (-265/126-2*c))*uPoly^2+
    C (AmplitudeTwo.scalar (-643/126+2*c))*vPoly^2
  let β : DiskPolynomial A₂ := C (AmplitudeTwo.scalar (12/7))*vPoly+
    C (AmplitudeTwo.scalar (3*(4*c-3)/7))*uPoly*vPoly
  let b₃₀ := (7056*c^2+61992*c-1764*t+54373)/5292
  let S₂u : DiskPolynomial A₂ := C (AmplitudeTwo.scalar (-247/126-2*c))*uPoly^2
  let S₂v : DiskPolynomial A₂ := C (AmplitudeTwo.scalar (-625/126+2*c))*vPoly^2
  let S₃u : DiskPolynomial A₂ := C (AmplitudeTwo.scalar (67/6+6*c-2*b₃₀))*uPoly^3
  let S₃v : DiskPolynomial A₂ := C (AmplitudeTwo.scalar (91/6-6*c-2*t))*uPoly*vPoly^2
  change (C a+C s*(uPoly^2+vPoly^2)).coeff 0 = a ∧ T.coeff 0 = 1 ∧
    (T*(β*uPoly-C a*vPoly)).coeff 0 = 0 ∧ (T*(β*vPoly+C a*uPoly)).coeff 0 = 0 ∧
    homogeneousComponent 1 (T*(β*uPoly-C a*vPoly)) = -(C a*vPoly) ∧
    homogeneousComponent 1 (T*(β*vPoly+C a*uPoly)) = C a*uPoly ∧
    homogeneousComponent 1 (1-2*uPoly+S₂u+S₂v+S₃u+S₃v) = -(C 2*uPoly)
  have hp : (C a+C s*(uPoly^2+vPoly^2)).coeff 0 = a := by
    change constantCoeff (C a+C s*(uPoly^2+vPoly^2)) = a
    simp [uPoly, vPoly]
  have hT : T.coeff 0 = 1 := by
    change constantCoeff T = 1
    simp [T, uPoly, vPoly]
  have hqA : (β*uPoly-C a*vPoly).coeff 0 = 0 := by
    change constantCoeff (β*uPoly-C a*vPoly) = 0
    simp [uPoly, vPoly]
  have hqC : (β*vPoly+C a*uPoly).coeff 0 = 0 := by
    change constantCoeff (β*vPoly+C a*uPoly) = 0
    simp [uPoly, vPoly]
  have hu : (uPoly : DiskPolynomial A₂).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial A₂).IsHomogeneous 1 := isHomogeneous_X _ _
  have hβ : VanishesBelow 1 β := by
    dsimp [β]
    apply VanishesBelow.add (vanishesBelow_of_homogeneous (hv.C_mul _))
    apply VanishesBelow.mono (n := 2) _ (by decide)
    exact vanishesBelow_of_homogeneous ((hu.C_mul _).mul hv)
  have hβu := (hβ.mul (vanishesBelow_of_homogeneous hu)).homogeneousComponent_eq_zero (by decide : 1 < 1+1)
  have hβv := (hβ.mul (vanishesBelow_of_homogeneous hv)).homogeneousComponent_eq_zero (by decide : 1 < 1+1)
  have hS₂ : VanishesBelow 2 (S₂u+S₂v) := by
    dsimp [S₂u, S₂v]
    exact vanishesBelow_of_homogeneous (((hu.pow 2).C_mul _).add ((hv.pow 2).C_mul _))
  have hS₃ : VanishesBelow 3 (S₃u+S₃v) := by
    dsimp [S₃u, S₃v]
    exact vanishesBelow_of_homogeneous (((hu.pow 3).C_mul _).add ((hu.C_mul _).mul (hv.pow 2)))
  refine ⟨hp, hT, ?_, ?_, ?_, ?_, ?_⟩
  · change constantCoeff (T*(β*uPoly-C a*vPoly)) = 0
    rw [map_mul, show constantCoeff (β*uPoly-C a*vPoly) = 0 from hqA, mul_zero]
  · change constantCoeff (T*(β*vPoly+C a*uPoly)) = 0
    rw [map_mul, show constantCoeff (β*vPoly+C a*uPoly) = 0 from hqC, mul_zero]
  · rw [firstComponent_product_of_zeroAxis T _ hqA, hT, map_one, one_mul, map_sub, hβu,
      homogeneousComponent_eq_self (hv.C_mul _), zero_sub]
  · rw [firstComponent_product_of_zeroAxis T _ hqC, hT, map_one, one_mul, map_add, hβv,
      homogeneousComponent_eq_self (hu.C_mul _), zero_add]
  · have h₁ : homogeneousComponent 1 (1 : DiskPolynomial A₂) = 0 :=
      homogeneousComponent_eq_zero 1 _ (by simp)
    have hTwo : (2 : DiskPolynomial A₂) = C (2 : A₂) := (map_ofNat C 2).symm
    rw [add_assoc (1-2*uPoly+S₂u+S₂v) S₃u S₃v, add_assoc (1-2*uPoly) S₂u S₂v,
      hTwo, map_add, map_add, map_sub, h₁, zero_sub,
      homogeneousComponent_eq_self (hu.C_mul _),
      hS₂.homogeneousComponent_eq_zero (by decide : 1 < 2),
      hS₃.homogeneousComponent_eq_zero (by decide : 1 < 3), add_zero, add_zero]

theorem circularPressure_rigidity_of_one_raw_modal_jet (c t : ℝ) (m : ℤ)
    (hm : 2 ≤ m.natAbs) (k k₂ σ σ₂ τ₁ τ₂ : ℂ) (q : DiskJetData A₂)
    (hq : q.VanishesBelow 1) :
    let d := (m : ℂ)*Complex.I
    let κ := circularModalCurvature k k₂
    let τ : A₂ := ⟨0, τ₁, τ₂⟩
    let w := circularPressureModalPitch c
    (∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i)) →
    circularModalEllipseFactor k k₂ * (q.partial 0 1).coeff 0 = ⟨0, σ, σ₂⟩ →
    JetEq 3 (q.rawCovariant 1 κ τ w (circularPressureModalCovariantU c) 0) 0 →
    JetEq 3 (q.rawCovariant 1 κ τ w (circularPressureModalCovariantV c) 1) 0 →
    JetEq 3 (q.rawMetric 1 κ τ w (circularPressureModalMetric c t)) 0 →
    JetEq 2 (q.rawJacobian 1 κ τ (circularPressureModalJacobian c)) 0 →
    k = 0 ∧ τ₁ = 0 := by
  intro d κ τ w hAngle hTilt hA hC hS hJ
  obtain ⟨hw, hJ₀, hA₀, hC₀, hA₁, hC₁, hS₁⟩ := circularPressureModalProfiles_axis c t
  have hLeading := circularModalLeadingTruncate_of_rawRows q d k k₂ σ σ₂ τ w
    (circularPressureModalCovariantU c) (circularPressureModalCovariantV c)
    (circularPressureModalMetric c t) (circularPressureModalJacobian c) hq hAngle
    hA₀ hC₀ hJ₀ hS₁ (modal_zeroCoeff_of_JetEq hA) (modal_zeroCoeff_of_JetEq hC)
    (modal_zeroCoeff_of_JetEq hJ) (modal_firstComponent_of_JetEq hS (by decide)) hTilt
  obtain ⟨hRic1, hRic2⟩ := circularModalTorsion_of_rawRows q d k k₂ σ σ₂ τ₁ τ₂ w
    (circularPressureModalCovariantU c) (circularPressureModalCovariantV c) hLeading hw hA₁ hC₁
    (modal_firstComponent_of_JetEq hA (by decide)) (modal_firstComponent_of_JetEq hC (by decide))
  have hτ : τ = circularModalTorsion d k σ σ₂ := by
    apply AmplitudeTwo.ext
    · rfl
    · change τ₁ = -d*σ/2
      linear_combination hRic1/2
    · change τ₂ = -d*σ₂-d*k*σ-(σ^2+4*k^2)/6
      linear_combination hRic2
  have hRetained : circularPressureSecondActualRetainedRows c t d k k₂ σ σ₂ q := by
    rw [hτ] at hA hC hS hJ
    exact ⟨hA, hC, hS, hJ⟩
  obtain ⟨hLinear, h₂, hDiff, hAlg⟩ :=
    circularPressureSecondModalSixRows_of_retainedRows c t d k k₂ σ σ₂ q hAngle hLeading hRetained
  have hd : -(d^2) = ((m : ℝ)^2 : ℝ) := by
    dsimp [d]
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have hCompat : stagedPressureLinearCompatible c ((m : ℝ)^2) t k τ₁ := by
    intro j
    have hh := hLinear j
    rw [circularPressureSecondLinearModalRows_eq_staged c t d k σ τ₁ hRic1 j, hd] at hh
    simpa only [stagedPressureK, stagedPressureS, stagedDoubledColumns_ofReal,
      Complex.ofReal_div, Complex.ofReal_ofNat] using hh
  refine circularPressure_twoAmplitude_rigidity c t m hm k τ₁ k₂ τ₂ σ σ₂ hCompat hRic1 hRic2 ?_
  intro j
  fin_cases j
  · exact h₂
  · exact hDiff
  · exact hAlg

/-- An arbitrary first modal jet already forces the first response
equations and the Riccati relation. The square-zero lift is purely
algebraic, so no second-order support or compatibility is needed. -/
theorem circularPressure_linear_of_one_raw_first_jet (c t : ℝ) (m : ℤ)
    (k σ τ : ℂ) (q : DiskJetData FirstModalJet) (hq : q.VanishesBelow 1)
    (hAngle : ∀ j, q.toroidal j = firstModalDiskAngle ((m : ℂ)*Complex.I) (q.shape j))
    (hTilt : firstModalEllipseFactor k*(q.partial 0 1).coeff 0 = ((0, σ) : FirstModalJet))
    (hRows : circularPressureFirstActualRetainedRows c t τ k q) :
    firstModalShapeTruncate 1 q = firstModalLeadingShape ((m : ℂ)*Complex.I) k σ ∧
      (m : ℂ)*Complex.I*σ+2*τ = 0 ∧ stagedPressureLinearCompatible c ((m : ℝ)^2) t k τ := by
  let d := (m : ℂ)*Complex.I
  let r := q.map firstModalLift
  let τ' : A₂ := ⟨0, 0, τ⟩
  have hr : r.VanishesBelow 1 := by
    intro i
    constructor <;> intro a ha
    · simp only [r, DiskJetData.map, coeff_map, (hq i).1 a ha, map_zero]
    · simp only [r, DiskJetData.map, coeff_map, (hq i).2 a ha, map_zero]
  have hrAngle (i : Fin 3) : r.toroidal i = diskAmplitudeAngle (d/2) (r.shape i) := by
    change MvPolynomial.map firstModalLift (q.toroidal i) =
      diskAmplitudeAngle (d/2) (MvPolynomial.map firstModalLift (q.shape i))
    rw [hAngle i, firstModalLift_diskAngle]
  have ha : firstModalLift (firstModalEllipseFactor k) = circularModalEllipseFactor 0 k := by
    change (⟨1, 0, -k⟩ : A₂) = _
    apply AmplitudeTwo.ext <;> simp [circularModalEllipseFactor]
  have hrTilt : circularModalEllipseFactor 0 k*(r.partial 0 1).coeff 0 = ⟨0, 0, σ⟩ := by
    have ht := congrArg firstModalLift hTilt
    have hσ : firstModalLift ((0, σ) : FirstModalJet) = (⟨0, 0, σ⟩ : A₂) := rfl
    rw [map_mul, ha, hσ] at ht
    simpa only [r, DiskJetData.partial, DiskJetData.map, pderiv_map, coeff_map] using ht
  obtain ⟨hA, hC, hS, hJ⟩ := firstModalLift_actualRows_beforeRiccati c t k τ q hRows
  obtain ⟨hw, hJ₀, hA₀, hC₀, hA₁, hC₁, hS₁⟩ := circularPressureModalProfiles_axis c t
  have hLead := circularModalLeadingTruncate_of_rawRows r (d/2) 0 k 0 σ τ'
    (circularPressureModalPitch c) (circularPressureModalCovariantU c) (circularPressureModalCovariantV c)
    (circularPressureModalMetric c t) (circularPressureModalJacobian c) hr hrAngle
    hA₀ hC₀ hJ₀ hS₁ (modal_zeroCoeff_of_JetEq hA) (modal_zeroCoeff_of_JetEq hC)
    (modal_zeroCoeff_of_JetEq hJ) (modal_firstComponent_of_JetEq hS (by decide)) hrTilt
  have hRic := (circularModalTorsion_of_rawRows r (d/2) 0 k 0 σ 0 τ
    (circularPressureModalPitch c) (circularPressureModalCovariantU c) (circularPressureModalCovariantV c)
    hLead hw hA₁ hC₁ (modal_firstComponent_of_JetEq hA (by decide))
    (modal_firstComponent_of_JetEq hC (by decide))).2
  simp at hRic
  have hRic₁ : d*σ+2*τ = 0 := by linear_combination 2*hRic
  have hLeading : firstModalShapeTruncate 1 q = firstModalLeadingShape d k σ := by
    exact firstModalLeading_of_liftLeading d k σ q hLead
  refine ⟨hLeading, hRic₁, ?_⟩
  have hd : -(d^2) = ((m : ℝ)^2 : ℝ) := by
    dsimp [d]
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  intro j
  have hh := circularPressure_linearRows_of_actualFirstModalJet c t d k σ τ q hAngle hLeading hRic₁ hRows j
  rw [hd] at hh
  simpa only [stagedPressureK, stagedPressureS, stagedDoubledColumns_ofReal,
    Complex.ofReal_div, Complex.ofReal_ofNat] using hh

/-- Complete the cubic covariants inside the modal algebra while
preserving the metric, Jacobian, and axial tilt. -/
theorem circularModalShape_complete_of_curl (q : DiskJetData A₂)
    (hq : q.VanishesBelow 1) (d k k₂ σ σ₂ : ℂ) (τ : A₂)
    (w U V S J : DiskPolynomial A₂)
    (hAngle : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hTilt : circularModalEllipseFactor k k₂*(q.partial 0 1).coeff 0 = ⟨0,σ,σ₂⟩) :
    let κ := circularModalCurvature k k₂
    JetEq 2 (q.rawCovariant 1 κ τ w U 0) 0 →
    JetEq 2 (q.rawCovariant 1 κ τ w V 1) 0 →
    JetEq 3 (q.rawMetric 1 κ τ w S) 0 →
    JetEq 2 (q.rawJacobian 1 κ τ J) 0 →
    q.curlRow 3 1 κ τ w U V = 0 →
    ∃ s : DiskJetData A₂, s.VanishesBelow 1 ∧
      (∀ i, s.toroidal i = diskAmplitudeAngle d (s.shape i)) ∧
      circularModalEllipseFactor k k₂*(s.partial 0 1).coeff 0 = ⟨0,σ,σ₂⟩ ∧
      JetEq 3 (s.rawCovariant 1 κ τ w U 0) 0 ∧
      JetEq 3 (s.rawCovariant 1 κ τ w V 1) 0 ∧
      JetEq 3 (s.rawMetric 1 κ τ w S) 0 ∧ JetEq 2 (s.rawJacobian 1 κ τ J) 0 := by
  intro κ hA hC hS hJ hCurl
  let inv : A₂ := AmplitudeTwo.scalar (1/4)
  have hInv : ((3+1 : ℕ) : A₂)*1*inv = 1 := by
    change (4 : A₂)*1*inv = 1
    rw [mul_one, show (4 : A₂) = AmplitudeTwo.scalar (4 : ℂ) from (map_ofNat AmplitudeTwo.scalar 4).symm]
    rw [show inv = AmplitudeTwo.scalar (1/4) from rfl, ← map_mul]
    norm_num
  obtain ⟨Z, hZ, hr, hA₃, hC₃, hS', hJ'⟩ := q.completeCubicGeometricRows hq 1 κ τ inv w U V
    S J
    (diskAmplitudeAngle d) (fun _ hp => diskAmplitudeAngle_homogeneous d hp) hInv hA hC hS hJ hCurl
  let r := singleShapeTerm (diskAmplitudeAngle d) 2 Z
  let s := q+r
  have hs : s.VanishesBelow 1 := hq.add (hr.mono (by decide))
  have hAngleR (i : Fin 3) : r.toroidal i = diskAmplitudeAngle d (r.shape i) := by
    by_cases hi : i = 2
    · simp [r, singleShapeTerm, hi]
    · simp [r, singleShapeTerm, Pi.single_eq_of_ne hi, diskAmplitudeAngle]
  have hAngleS (i : Fin 3) : s.toroidal i = diskAmplitudeAngle d (s.shape i) := by
    simp only [s, DiskJetData.toroidal_add, DiskJetData.shape_add, Pi.add_apply,
      diskAmplitudeAngle_add, hAngle i, hAngleR i]
  have hTiltS : circularModalEllipseFactor k k₂ * (s.partial 0 1).coeff 0 = ⟨0, σ, σ₂⟩ := by
    rw [show s = q+r from rfl, DiskJetData.partial_axis_add (hr.mono (by decide : 2 ≤ 3+1))]
    exact hTilt
  exact ⟨s,hs,hAngleS,hTiltS,hA₃,hC₃,hS',hJ'⟩

/-- The cubic curl suffices for the doubled obstruction. Its quartic
longitudinal primitive can be built within the modal polynomial ring. -/
theorem circularPressure_rigidity_of_one_modal_curlJet (c t : ℝ) (m : ℤ)
    (hm : 2 ≤ m.natAbs) (k k₂ σ σ₂ τ₁ τ₂ : ℂ) (q : DiskJetData A₂)
    (hq : q.VanishesBelow 1) :
    let d := (m : ℂ)*Complex.I
    let κ := circularModalCurvature k k₂
    let τ : A₂ := ⟨0, τ₁, τ₂⟩
    let w := circularPressureModalPitch c
    let U := circularPressureModalCovariantU c
    let V := circularPressureModalCovariantV c
    (∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i)) →
    circularModalEllipseFactor k k₂ * (q.partial 0 1).coeff 0 = ⟨0, σ, σ₂⟩ →
    JetEq 2 (q.rawCovariant 1 κ τ w U 0) 0 →
    JetEq 2 (q.rawCovariant 1 κ τ w V 1) 0 →
    JetEq 3 (q.rawMetric 1 κ τ w (circularPressureModalMetric c t)) 0 →
    JetEq 2 (q.rawJacobian 1 κ τ (circularPressureModalJacobian c)) 0 →
    q.curlRow 3 1 κ τ w U V = 0 →
    k = 0 ∧ τ₁ = 0 := by
  intro d κ τ w U V hAngle hTilt hA hC hS hJ hCurl
  obtain ⟨s,hs,hAngleS,hTiltS,hA₃,hC₃,hS',hJ'⟩ :=
    circularModalShape_complete_of_curl q hq d k k₂ σ σ₂ τ w U V
      (circularPressureModalMetric c t) (circularPressureModalJacobian c)
      hAngle hTilt hA hC hS hJ hCurl
  exact circularPressure_rigidity_of_one_raw_modal_jet c t m hm k k₂ σ σ₂ τ₁ τ₂ s hs hAngleS hTiltS
    hA₃ hC₃ hS' hJ'

end

end GarrenBoozer.Pressure
