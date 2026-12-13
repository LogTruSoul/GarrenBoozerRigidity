import GarrenBoozer.NearAxis.AmplitudeTruncation
import GarrenBoozer.Pressure.SecondAmplitudeRetainedShape
import GarrenBoozer.NearAxis.ClosureCoefficients
import GarrenBoozer.NearAxis.DiskRay
import GarrenBoozer.NearAxis.EvaluatorNaturality
import GarrenBoozer.NearAxis.QuadraticCovariantCompletion
import GarrenBoozer.NearAxis.RiccatiAmplitude
import GarrenBoozer.Pressure.CostBridge
import GarrenBoozer.Pressure.CubicStrengthCompensation
import GarrenBoozer.Pressure.ModalStrengthResponse
import Mathlib.Basic.Complex.Basic

/-! The normalized pressure branch through degree two in the modal amplitude. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Matrix Coefficients

noncomputable section

abbrev SecondShapeJet := AmplitudeTwo ℂ

private def curvature (k k₂ : ℂ) : SecondShapeJet := ⟨1, k, k₂⟩
private def torsion (d k σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0, -d*σ/2, -d*σ₂-d*k*σ-(σ^2+4*k^2)/6⟩

private def pitch : DiskPolynomial SecondShapeJet := C (AmplitudeTwo.scalar (1/3))

private def firstT (c : ℂ) : DiskPolynomial SecondShapeJet :=
  1 - 2*uPoly + C (AmplitudeTwo.scalar (-265/126-2*c))*uPoly^2 +
    C (AmplitudeTwo.scalar (-643/126+2*c))*vPoly^2

private def firstBeta (c : ℂ) : DiskPolynomial SecondShapeJet :=
  C (AmplitudeTwo.scalar (12/7))*vPoly + C (AmplitudeTwo.scalar (3*(4*c-3)/7))*uPoly*vPoly

private def rhsU (c : ℂ) : DiskPolynomial SecondShapeJet :=
  firstT c * (firstBeta c*uPoly-pitch*vPoly)

private def rhsV (c : ℂ) : DiskPolynomial SecondShapeJet :=
  firstT c * (firstBeta c*vPoly+pitch*uPoly)

private def firstMetric (c : ℂ) : DiskPolynomial SecondShapeJet :=
  1 - 2*uPoly + C (AmplitudeTwo.scalar (-247/126-2*c))*uPoly^2 +
    C (AmplitudeTwo.scalar (-625/126+2*c))*vPoly^2

private def shapeZ20 (c d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    (3*d*k - σ)/6,
    -(9*d*k^2 - 6*d*k₂ + 3*d*σ^2 + 2*k*σ + σ₂)/6⟩

private def shapeZ11 (c d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    -(3*d*σ + 4*k)/6,
    -(12*d*k*σ + 6*d*σ₂ - 2*k^2 + 4*k₂ - σ^2)/6⟩

private def shapeZ02 (c d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    -(3*d*k - σ)/6,
    -(3*d*k^2 + 6*d*k₂ - 2*k*σ - σ₂)/6⟩

private def shapeX20 (c d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨(28*c + 43)/28,
    -(252*c*k - 126*d^2*k + 42*d*σ + 415*k)/252,
    (504*c*k^2 - 504*c*k₂ - 1512*d^2*k^2 + 1008*d^2*k₂ - 441*d^2*σ^2 - 252*d*k*σ - 168*d*σ₂ + 802*k^2 - 830*k₂)/504⟩

private def shapeX11 (c d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    -(9*d^2*σ + 12*d*k - 2*σ)/18,
    -(63*d^2*k*σ + 36*d^2*σ₂ - 24*d*k^2 + 24*d*k₂ - 6*d*σ^2 - 2*k*σ - 2*σ₂)/18⟩

private def shapeX02 (c d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨-(28*c - 71)/28,
    (252*c*k - 126*d^2*k + 42*d*σ - 611*k)/252,
    -(504*c*k^2 - 504*c*k₂ + 1008*d^2*k₂ - 63*d^2*σ^2 - 252*d*k*σ - 168*d*σ₂ - 1138*k^2 + 1222*k₂ + 28*σ^2)/504⟩

private def shapeYpart11 (c d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨-(28*c + 57)/14,
    -(252*c*k + 126*d^2*k - 42*d*σ + 485*k)/126,
    -(504*c*k₂ - 1008*d^2*k^2 + 1008*d^2*k₂ - 315*d^2*σ^2 - 252*d*k*σ - 168*d*σ₂ - 84*k^2 + 970*k₂ - 28*σ^2)/252⟩

private def shapeYpart02 (c d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    -(252*c*σ - 63*d^2*σ - 84*d*k - 625*σ)/252,
    -(252*c*k*σ + 252*c*σ₂ - 441*d^2*k*σ - 252*d^2*σ₂ - 168*d*k₂ - 625*k*σ - 625*σ₂)/252⟩

/-- The quadratic transverse shape, retaining all terms through the doubled harmonic. -/
def circularPressureSecondAmplitudeShape (c d k k₂ σ σ₂ : ℂ) : DiskJetData SecondShapeJet :=
  let shape (L : SecondShapeJet → SecondShapeJet) : ShapeVector SecondShapeJet :=
    ![C (L ⟨1, -k, k^2-k₂⟩)*uPoly +
        C (L (shapeX20 c d k k₂ σ σ₂))*uPoly^2 + C (L (shapeX11 c d k k₂ σ σ₂))*uPoly*vPoly +
        C (L (shapeX02 c d k k₂ σ σ₂))*vPoly^2,
      C (L ⟨0, σ, σ₂+k*σ⟩)*uPoly + C (L (curvature k k₂))*vPoly +
        C (L (shapeYpart11 c d k k₂ σ σ₂))*uPoly*vPoly + C (L (shapeYpart02 c d k k₂ σ σ₂))*vPoly^2,
      C (L (shapeZ20 c d k k₂ σ σ₂))*uPoly^2 + C (L (shapeZ11 c d k k₂ σ σ₂))*uPoly*vPoly +
        C (L (shapeZ02 c d k k₂ σ σ₂))*vPoly^2]
  ⟨shape id, shape (AmplitudeTwo.angle d)⟩

open AmplitudeTwo in
private theorem amplitudeNat_constant (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : SecondShapeJet).constant = OfNat.ofNat n := constant_natCast n

open AmplitudeTwo in
private theorem amplitudeNat_linear (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : SecondShapeJet).linear = 0 := linear_natCast n

open AmplitudeTwo in
private theorem amplitudeNat_quadratic (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : SecondShapeJet).quadratic = 0 := quadratic_natCast n

private def rawCurl (c d k k₂ σ σ₂ : ℂ) : DiskPolynomial SecondShapeJet :=
  (circularPressureSecondAmplitudeShape c d k k₂ σ σ₂).curlRow 2 1
    (curvature k k₂) (torsion d k σ σ₂) pitch (rhsU c) (rhsV c)

private lemma pderiv_natConstant (j : Fin 2) {n : ℕ} [n.AtLeastTwo] :
    pderiv j (ofNat(n) : DiskPolynomial SecondShapeJet) = 0 := (pderiv j).map_natCast n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem pressureSecondRawCurl_rays (c d k k₂ σ σ₂ : ℂ) :
    (eval (![1, 0] : Fin 2 → SecondShapeJet) (rawCurl c d k k₂ σ σ₂)).quadratic =
      -(1512*c*d*k*σ + 1512*c*d*σ₂ - 1512*c*k^2 + 3024*c*k₂ - 252*c*σ^2 - 2646*d^3*k*σ - 1512*d^3*σ₂ + 1764*d^2*k^2 - 1008*d^2*k₂ + 315*d^2*σ^2 + 726*d*k*σ + 1650*d*σ₂ + 490*k^2 + 2844*k₂ + 569*σ^2)/378 ∧
    (eval (![0, 1] : Fin 2 → SecondShapeJet) (rawCurl c d k k₂ σ σ₂)).quadratic =
      -(2520*c*k*σ + 1260*c*σ₂ - 3024*d^3*k^2 - 756*d^3*σ^2 + 504*d^2*k*σ + 252*d^2*σ₂ - 2352*d*k^2 - 1344*d*k₂ - 420*d*σ^2 + 998*k*σ + 499*σ₂)/378 := by
  constructor
  all_goals
    simp only [rawCurl, DiskJetData.curlRow, transverseCurl, ← homogeneousComponent_pderiv,
      ← map_sub, ← diskRayHom_coefficient]
    simp [circularPressureSecondAmplitudeShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly,
      pderiv_X, diskRayHom, pderiv_natConstant]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, Polynomial.mul_coeff_zero, mul_pow, Polynomial.coeff_X_pow,
      pow_two, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_zero]
    norm_num [curvature, torsion, AmplitudeTwo.angle,
      shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
      amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem pressureSecondRawCurl_lower (c d k k₂ σ σ₂ : ℂ) :
    (eval (![0, 1] : Fin 2 → SecondShapeJet) (rawCurl c d k k₂ σ σ₂)).constant = 0 ∧
    (eval (![0, 1] : Fin 2 → SecondShapeJet) (rawCurl c d k k₂ σ σ₂)).linear =
      -(1260*c*σ + 63*d^2*σ - 672*d*k + 499*σ)/378 := by
  constructor
  all_goals
    simp only [rawCurl, DiskJetData.curlRow, transverseCurl, ← homogeneousComponent_pderiv,
      ← map_sub, ← diskRayHom_coefficient]
    simp [circularPressureSecondAmplitudeShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly,
      pderiv_X, diskRayHom, pderiv_natConstant]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, Polynomial.mul_coeff_zero, mul_pow, Polynomial.coeff_X_pow,
      pow_two, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_zero]
    norm_num [curvature, torsion, AmplitudeTwo.angle,
      shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
      amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;> ring

private def rawF (c d k k₂ σ σ₂ : ℂ) (u v : SecondShapeJet) : SecondShapeJet :=
  eval ![u, v] (rawCurl c d k k₂ σ σ₂)

/-- The coefficient of the free `u²` binormal correction prescribed by the
`v` component of the transverse curl equation. -/
def circularPressureSecondAmplitudeBinormal (c d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  let f := rawF c d k k₂ σ σ₂ 0 1
  ⟨0, (3/2)*f.linear, (3/2)*(f.quadratic-k*f.linear)⟩

/-- The doubled harmonic of the differential compatibility row at quadratic
transverse shape order, after eliminating the free binormal coefficient. -/
def circularPressureSecondAmplitudeRow (c d k k₂ σ σ₂ : ℂ) : ℂ :=
  let h := circularPressureSecondAmplitudeBinormal c d k k₂ σ σ₂
  let cv := curvature k k₂
  let b := (⟨0, σ, σ₂+k*σ⟩ : SecondShapeJet)
  let w := AmplitudeTwo.scalar (1/3 : ℂ)
  let angle := AmplitudeTwo.angle d
  (rawF c d k k₂ σ σ₂ 1 0 + 2*(cv*angle h+(2*b*w-angle cv)*h)).quadratic

/-- The homogeneous quadratic forcing in the doubled harmonic of `E₂`. -/
def circularPressureQuadraticForcingFirstRow (c d k σ : ℂ) : ℂ :=
  -(-7560*c*k^2+756*c*σ^2-18144*d^4*k^2-4536*d^4*σ^2-8316*d^2*k^2-
    2079*d^2*σ^2-2268*d*k*σ-2606*k^2+793*σ^2)/378

theorem circularPressureSecondAmplitudeRow_eq (c d k k₂ σ σ₂ τ₂ : ℂ)
    (h : d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0) :
    circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ =
      (-2*(84*c-63*(2*d)^2+79)/21)*k₂+(2*(84*c+43)/7)*τ₂+
      circularPressureQuadraticForcingFirstRow c d k σ := by
  obtain ⟨hU, hV⟩ := pressureSecondRawCurl_rays c d k k₂ σ σ₂
  obtain ⟨_, hV₁⟩ := pressureSecondRawCurl_lower c d k k₂ σ σ₂
  unfold circularPressureSecondAmplitudeRow circularPressureSecondAmplitudeBinormal
  norm_num [curvature, AmplitudeTwo.angle, amplitudeNat_constant, amplitudeNat_linear,
    amplitudeNat_quadratic, rawF, hU, hV, hV₁, circularPressureQuadraticForcingFirstRow]
  linear_combination -(2*(84*c+43)/7)*h

theorem circularPressureSecondAmplitudeBinormal_eq (c d k k₂ σ σ₂ : ℂ) :
    rawF c d k k₂ σ σ₂ 0 1 = AmplitudeTwo.scalar (2/3) * curvature k k₂ *
      circularPressureSecondAmplitudeBinormal c d k k₂ σ σ₂ := by
  obtain ⟨h0, _⟩ := pressureSecondRawCurl_lower c d k k₂ σ σ₂
  apply AmplitudeTwo.ext <;> unfold circularPressureSecondAmplitudeBinormal <;>
    norm_num [curvature, rawF, h0] <;> ring

private def exponent (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

private theorem exponent_eq_iff (i j k l : ℕ) :
    exponent i j = exponent k l ↔ i = k ∧ j = l := by
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · simpa [exponent, Finsupp.add_apply] using congrArg (fun e : Fin 2 →₀ ℕ => e 0) he
    · simpa [exponent, Finsupp.add_apply] using congrArg (fun e : Fin 2 →₀ ℕ => e 1) he
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem exponent_surjective (e : Fin 2 →₀ ℕ) : ∃ i j, e = exponent i j := by
  refine ⟨e 0, e 1, ?_⟩
  ext i
  fin_cases i <;> simp [exponent, Finsupp.add_apply]

private theorem exponent_degree (i j : ℕ) : (exponent i j).degree = i+j := by
  simp [exponent]

private theorem monomial_exponent {R : Type*} [CommRing R] (i j : ℕ) (a : R) :
    monomial (exponent i j) a = C a*uPoly^i*vPoly^j := by
  rw [uPoly, vPoly, C_mul_X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, mul_one]
  rfl

private theorem linear_zero_by_values {p : DiskPolynomial SecondShapeJet} (hp : p.IsHomogeneous 1)
    (hu : eval (![1, 0] : Fin 2 → SecondShapeJet) p = 0)
    (hv : eval (![0, 1] : Fin 2 → SecondShapeJet) p = 0) :
    p = 0 := by
  have he : p = monomial (exponent 1 0) (p.coeff (exponent 1 0)) +
      monomial (exponent 0 1) (p.coeff (exponent 0 1)) := by
    ext1 e
    obtain ⟨i, j, rfl⟩ := exponent_surjective e
    by_cases h : i+j=1
    · have hCases : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
      rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [coeff_monomial, exponent_eq_iff]
    · rw [hp.coeff_eq_zero (by rwa [exponent_degree])]
      simp [coeff_monomial, exponent_eq_iff, show ¬(1 = i ∧ 0 = j) by omega,
        show ¬(0 = i ∧ 1 = j) by omega]
  simp only [monomial_exponent, pow_zero, pow_one, mul_one] at he
  rw [he] at hu hv ⊢
  simp [uPoly, vPoly] at hu hv
  simp [hu, hv]

private theorem quadratic_zero_by_values {R : Type*} [CommRing R] {p : DiskPolynomial R}
    (hp : p.IsHomogeneous 2) (hu : eval ![1,0] p = 0)
    (hv : eval ![0,1] p = 0) (huv : eval ![1,1] p = 0) :
    p = 0 := by
  have he : p = monomial (exponent 2 0) (p.coeff (exponent 2 0)) +
      monomial (exponent 1 1) (p.coeff (exponent 1 1)) +
      monomial (exponent 0 2) (p.coeff (exponent 0 2)) := by
    ext1 e
    obtain ⟨i, j, rfl⟩ := exponent_surjective e
    by_cases h : i+j=2
    · have hCases : (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) := by omega
      rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [coeff_monomial, exponent_eq_iff]
    · rw [hp.coeff_eq_zero (by rwa [exponent_degree])]
      simp [coeff_monomial, exponent_eq_iff, show ¬(2 = i ∧ 0 = j) by omega,
        show ¬(1 = i ∧ 1 = j) by omega, show ¬(0 = i ∧ 2 = j) by omega]
  simp only [monomial_exponent, pow_zero, pow_one, mul_one] at he
  rw [he] at hu hv huv ⊢
  simp [uPoly, vPoly] at hu hv
  simp [uPoly, vPoly, hu, hv] at huv
  simp [hu, hv, huv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
/-- The particular degree-two shape solves the four triangular rows.
The constant, first and doubled amplitude coefficients are checked. -/
theorem circularPressureSecondAmplitudeShape_triangularRows (c d k k₂ σ σ₂ : ℂ) :
    let q := circularPressureSecondAmplitudeShape c d k k₂ σ σ₂
    let κ := curvature k k₂
    let τ := torsion d k σ σ₂
    homogeneousComponent 1 (q.rawCovariant 1 κ τ pitch (rhsU c) 0) = 0 ∧
      homogeneousComponent 1 (q.rawCovariant 1 κ τ pitch (rhsV c) 1) = 0 ∧
      homogeneousComponent 2 (q.rawMetric 1 κ τ pitch (firstMetric c)) = 0 ∧
      homogeneousComponent 1 (q.rawJacobian 1 κ τ (firstT c)) = 0 := by
  dsimp only []
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
    | apply linear_zero_by_values (homogeneousComponent_isHomogeneous _ _)
    | apply quadratic_zero_by_values (homogeneousComponent_isHomogeneous _ _)
  all_goals
    rw [← diskRayHom_coefficient]
    simp [circularPressureSecondAmplitudeShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      DiskJetData.rawMetric, DiskJetData.rawJacobian, DiskJetData.toroidalTangent,
      rhsU, rhsV, firstT, firstBeta, firstMetric, pitch, dotProduct, Fin.sum_univ_three,
      cross_apply, uPoly, vPoly, pderiv_X, diskRayHom]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, coeff_two_product, Polynomial.mul_coeff_zero, mul_pow,
      Polynomial.coeff_X_pow, pow_two, Polynomial.coeff_C, Polynomial.coeff_X,
      Polynomial.coeff_one, Polynomial.coeff_zero]
    apply AmplitudeTwo.ext <;>
      norm_num [curvature, torsion, AmplitudeTwo.angle,
        shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
        amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;>
      ring



/-- After the first Riccati mode fixes the torsion, the second mode expresses
the quadratic relation between tilt and torsion at the doubled frequency. -/
theorem circularPressureSecondRiccati_iff (d k k₂ σ σ₂ τ₂ : ℂ) :
    (riccatiModeResidual d 1 (1/3) (1/3) k k₂ (-d*σ/2) τ₂ σ σ₂).coeff 2 = 0 ↔
      d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0 := by
  rw [riccatiMode_quadratic d 1 (1/3) (1/3) k k₂ (-d*σ/2) τ₂ σ σ₂ (by norm_num)]
  constructor <;> intro h
  · linear_combination h/2
  · linear_combination 2*h

/-- On the canonical polarization, the derived first forcing component is the
first entry of the checked staged doubled-mode forcing column. -/
theorem circularPressureQuadraticForcingFirstRow_eq_staged (c t d : ℂ) :
    circularPressureQuadraticForcingFirstRow c d (d^2*stagedAxisB c)
      (2*d*stagedAxisA c (-(d^2))) = stagedDoubledColumns c (-(d^2)) t 2 0 := by
  norm_num [circularPressureQuadraticForcingFirstRow, stagedAxisA, stagedAxisB,
    stagedDoubledColumns, entryPart, columnScale, columnScales, columnEntries,
    evalBivariate, evalInt, evalCoeffs]
  ring

/-- The derived forcing component scales quadratically with the common
complex amplitude of the polarized curvature and tilt. -/
theorem circularPressureQuadraticForcingFirstRow_smul (c d k σ amp : ℂ) :
    circularPressureQuadraticForcingFirstRow c d (amp*k) (amp*σ) =
      amp^2 * circularPressureQuadraticForcingFirstRow c d k σ := by
  unfold circularPressureQuadraticForcingFirstRow
  ring

private def cubicPitch (c : ℂ) : DiskPolynomial SecondShapeJet :=
  pitch + C (AmplitudeTwo.scalar (-(5292*c^2+8127*c+5513)/2646))*(uPoly^2+vPoly^2)

private def shapeh20 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    -(1260*c*σ + 63*d^2*σ - 672*d*k + 499*σ)/252,
    -(1260*c*k*σ + 1260*c*σ₂ - 3024*d^3*k^2 - 756*d^3*σ^2 + 441*d^2*k*σ + 252*d^2*σ₂ - 1680*d*k^2 - 1344*d*k₂ - 420*d*σ^2 + 499*k*σ + 499*σ₂)/252⟩

private def shapeZ30 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    (2268*c*d*k + 3024*c*σ - 378*d^3*k + 378*d^2*σ + 2769*d*k + 1870*σ)/2268,
    -(13608*c*d*k^2 - 9072*c*d*k₂ - 18144*c*d*σ^2 - 12096*c*k*σ - 6048*c*σ₂ + 756*d^3*k^2 + 6048*d^3*k₂ - 567*d^3*σ^2 + 5292*d^2*k*σ - 3024*d^2*σ₂ + 34254*d*k^2 - 11076*d*k₂ - 3552*d*σ^2 - 7480*k*σ - 3740*σ₂)/4536⟩

private def shapeZ21 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨(28*c + 43)/21,
    (3780*c*d*σ + 378*d^3*σ + 3045*d*σ + 3184*k)/1512,
    (54432*c*d*k*σ + 22680*c*d*σ₂ + 9072*c*k^2 - 9828*c*σ^2 - 36288*d^4*k^2 - 9072*d^4*σ^2 + 18144*d^3*k*σ + 9072*d^3*σ₂ - 51408*d^2*k^2 - 11718*d^2*σ^2 + 47988*d*k*σ + 18270*d*σ₂ + 2516*k^2 + 9552*k₂ - 7765*σ^2)/4536⟩

private def shapeZ12 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    (756*c*d*k - 1008*c*σ + 378*d^3*k - 378*d^2*σ + 4953*d*k - 2122*σ)/756,
    (7560*c*d*k^2 + 3024*c*d*k₂ + 1512*c*d*σ^2 - 4032*c*k*σ - 2016*c*σ₂ + 756*d^3*k^2 + 6048*d^3*k₂ - 567*d^3*σ^2 - 6048*d^2*k*σ - 3024*d^2*σ₂ - 1902*d*k^2 + 19812*d*k₂ - 2952*d*σ^2 - 8488*k*σ - 4244*σ₂)/1512⟩

private def shapeZ03 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨-(28*c - 43)/63,
    (2268*c*d*σ - 378*d^3*σ - 1512*d^2*k - 5331*d*σ - 8992*k)/4536,
    (9072*c*d*k*σ + 4536*c*d*σ₂ - 3024*c*k^2 - 756*c*σ^2 - 6048*d^3*k*σ - 3024*d^3*σ₂ + 504*d^2*k^2 - 6048*d^2*k₂ + 882*d^2*σ^2 - 21324*d*k*σ - 10662*d*σ₂ + 2948*k^2 - 8992*k₂ + 1861*σ^2)/4536⟩

private def shapeX30 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨-(-7056*c^2 - 52584*c + 1764*t - 34171)/5292,
    (-21168*c^2*k + 15876*c*d^2*k - 164808*c*k - 2646*d^4*k + 2646*d^3*σ + 31731*d^2*k + 1666*d*σ + 5292*k*t - 103577*k)/15876,
    -(-254016*c^2*k^2 + 254016*c^2*k₂ + 1143072*c*d^2*k^2 - 762048*c*d^2*k₂ - 1000188*c*d^2*σ^2 - 508032*c*d*k*σ - 2104704*c*k^2 + 1977696*c*k₂ + 127008*c*σ^2 - 889056*d^4*k^2 + 508032*d^4*k₂ - 277830*d^4*σ^2 + 190512*d^3*k*σ - 254016*d^3*σ₂ + 2542176*d^2*k^2 - 1523088*d^2*k₂ - 150381*d^2*σ^2 - 478800*d*k*σ - 39984*d*σ₂ + 63504*k^2*t - 1279324*k^2 - 63504*k₂*t + 1242924*k₂ + 90104*σ^2)/190512⟩

private def shapeX21 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    (3780*c*d^2*σ - 1680*c*σ + 378*d^4*σ + 2793*d^2*σ + 3856*d*k - 1996*σ)/1512,
    (70308*c*d^2*k*σ + 45360*c*d^2*σ₂ + 18144*c*d*k^2 - 19656*c*d*σ^2 - 5040*c*k*σ - 5040*c*σ₂ - 72576*d^5*k^2 - 18144*d^5*σ^2 + 35154*d^4*k*σ + 18144*d^4*σ₂ - 75600*d^3*k^2 - 20034*d^3*σ^2 + 68751*d^2*k*σ + 33516*d^2*σ₂ + 6568*d*k^2 + 23136*d*k₂ - 13892*d*σ^2 - 5988*k*σ - 5988*σ₂)/4536⟩

private def shapeX12 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨(8*c + 6*t - 33)/6,
    -(-756*c*d^2*k + 2016*c*d*σ + 1344*c*k - 378*d^4*k + 378*d^3*σ - 5205*d^2*k + 2554*d*σ + 756*k*t - 2646*k)/756,
    (163296*c*d^2*k^2 + 108864*c*d^2*k₂ + 34020*c*d^2*σ^2 - 145152*c*d*k*σ - 145152*c*d*σ₂ + 18144*c*k^2 - 48384*c*k₂ + 6048*c*σ^2 + 145152*d^4*k^2 + 217728*d^4*k₂ + 12474*d^4*σ^2 - 204120*d^3*k*σ - 108864*d^3*σ₂ - 167616*d^2*k^2 + 749520*d^2*k₂ - 89883*d^2*σ^2 - 252288*d*k*σ - 183888*d*σ₂ + 27216*k^2*t - 99560*k^2 - 27216*k₂*t + 95256*k₂ + 12928*σ^2)/27216⟩

private def shapeX03 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    (2268*c*d^2*σ + 1008*c*σ - 378*d^4*σ - 1512*d^3*k - 5079*d^2*σ - 8656*d*k + 1996*σ)/4536,
    (15876*c*d^2*k*σ + 9072*c*d^2*σ₂ - 6048*c*d*k^2 - 1512*c*d*σ^2 + 1008*c*k*σ + 1008*c*σ₂ - 11718*d^4*k*σ - 6048*d^4*σ₂ + 4032*d^3*k^2 - 12096*d^3*k₂ + 2142*d^3*σ^2 - 36687*d^2*k*σ - 20316*d^2*σ₂ + 13544*d*k^2 - 17312*d*k₂ + 3764*d*σ^2 + 1996*k*σ + 1996*σ₂)/4536⟩

private def shapeYpart21 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨(-9716*c + 588*t - 4959)/588,
    (5292*c*d^2*k - 7056*c*d*σ - 85092*c*k + 2646*d^4*k - 2646*d^3*σ + 6069*d^2*k - 14266*d*σ + 5292*k*t - 52555*k)/5292,
    (-84672*c*d^2*k^2 + 84672*c*d^2*k₂ - 301644*c*d^2*σ^2 - 141120*c*d*k*σ - 56448*c*d*σ₂ - 42336*c*k^2 - 340368*c*k₂ - 9408*c*σ^2 - 254016*d^4*k^2 + 169344*d^4*k₂ - 82026*d^4*σ^2 - 21168*d^3*k*σ - 84672*d^3*σ₂ - 106512*d^2*k^2 + 97104*d^2*k₂ - 202671*d^2*σ^2 - 256032*d*k*σ - 114128*d*σ₂ - 60760*k^2 + 21168*k₂*t - 210220*k₂ - 14448*σ^2)/21168⟩

private def shapeYpart12 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨0,
    (127008*c^2*σ - 26460*c*d^2*σ - 63504*c*d*k - 220584*c*σ - 2646*d^4*σ - 41097*d^2*σ + 105308*d*k + 10584*σ*t - 230564*σ)/10584,
    (381024*c^2*k*σ + 381024*c^2*σ₂ - 762048*c*d^3*k^2 - 190512*c*d^3*σ^2 - 428652*c*d^2*k*σ - 317520*c*d^2*σ₂ - 550368*c*d*k^2 - 381024*c*d*k₂ - 116424*c*d*σ^2 - 647640*c*k*σ - 661752*c*σ₂ + 508032*d^5*k^2 + 127008*d^5*σ^2 - 246078*d^4*k*σ - 127008*d^4*σ₂ + 2366280*d^3*k^2 + 607446*d^3*σ^2 - 816543*d^2*k*σ - 493164*d^2*σ₂ + 886760*d*k^2 + 631848*d*k₂ + 263648*d*σ^2 + 31752*k*σ*t - 664308*k*σ + 31752*σ₂*t - 691692*σ₂)/31752⟩

private def shapeYpart03 (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  ⟨-(-3528*c^2 + 2058*c + 882*t + 15625)/2646,
    -(-21168*c^2*k - 15876*c*d^2*k - 7056*c*d*σ + 14700*c*k + 2646*d^4*k - 2646*d^3*σ + 41727*d^2*k - 19642*d*σ + 5292*k*t + 81402*k)/15876,
    -(-762048*c^2*k₂ + 2286144*c*d^2*k^2 - 2286144*c*d^2*k₂ + 714420*c*d^2*σ^2 - 762048*c*d*k*σ - 508032*c*d*σ₂ - 211680*c*k^2 + 529200*c*k₂ - 127008*c*σ^2 + 1016064*d^4*k^2 + 1524096*d^4*k₂ + 87318*d^4*σ^2 - 1428840*d^3*k*σ - 762048*d^3*σ₂ - 3870720*d^2*k^2 + 6008688*d^2*k₂ - 1462293*d^2*σ^2 - 2280096*d*k*σ - 1414224*d*σ₂ - 818216*k^2 + 190512*k₂*t + 2930472*k₂ - 238952*σ^2)/571536⟩

private def addedCubicShape (c t d k k₂ σ σ₂ : ℂ) : DiskJetData SecondShapeJet :=
  let x (L : SecondShapeJet → SecondShapeJet) :=
    C (L (shapeX30 c t d k k₂ σ σ₂))*uPoly^3 + C (L (shapeX21 c t d k k₂ σ σ₂))*uPoly^2*vPoly +
    C (L (shapeX12 c t d k k₂ σ σ₂))*uPoly*vPoly^2 + C (L (shapeX03 c t d k k₂ σ σ₂))*vPoly^3
  let y (L : SecondShapeJet → SecondShapeJet) :=
    C (L (shapeYpart21 c t d k k₂ σ σ₂))*uPoly^2*vPoly +
    C (L (shapeYpart12 c t d k k₂ σ σ₂))*uPoly*vPoly^2 + C (L (shapeYpart03 c t d k k₂ σ σ₂))*vPoly^3
  let z (L : SecondShapeJet → SecondShapeJet) :=
    C (L (shapeZ30 c t d k k₂ σ σ₂))*uPoly^3 + C (L (shapeZ21 c t d k k₂ σ σ₂))*uPoly^2*vPoly +
    C (L (shapeZ12 c t d k k₂ σ σ₂))*uPoly*vPoly^2 + C (L (shapeZ03 c t d k k₂ σ σ₂))*vPoly^3
  ⟨![x id, y id, z id], ![x (AmplitudeTwo.angle d), y (AmplitudeTwo.angle d), z (AmplitudeTwo.angle d)]⟩

/-- The particular cubic transverse shape retaining the doubled harmonic. -/
def circularPressureSecondAmplitudeCubicShape (c t d k k₂ σ σ₂ : ℂ) : DiskJetData SecondShapeJet :=
  let h := shapeh20 c t d k k₂ σ σ₂
  (circularPressureSecondAmplitudeShape c d k k₂ σ σ₂ + freeBinormalData 0 h (AmplitudeTwo.angle d h)) +
    addedCubicShape c t d k k₂ σ σ₂

private def secondCubicCurl (c t d k k₂ σ σ₂ : ℂ) : DiskPolynomial SecondShapeJet :=
  (circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂).curlRow 3 1 (curvature k k₂) (torsion d k σ σ₂)
    (cubicPitch c) (rhsU c) (rhsV c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem pressureSecondCubicCurl_algebraic (c t d k k₂ σ σ₂ : ℂ) :
    (eval (![0, 1] : Fin 2 → SecondShapeJet) (secondCubicCurl c t d k k₂ σ σ₂)).quadratic =
      (3429216*c^2*d*k*σ + 3429216*c^2*d*σ₂ - 952560*c^2*k^2 + 1905120*c^2*k₂ + 666792*c^2*σ^2 - 6858432*c*d^4*k^2 - 1714608*c*d^4*σ^2 - 2857680*c*d^3*k*σ - 2286144*c*d^3*σ₂ - 6286896*c*d^2*k^2 + 2667168*c*d^2*k₂ - 809676*c*d^2*σ^2 - 7543368*c*d*k*σ - 7956144*c*d*σ₂ - 3791340*c*k^2 + 9409176*c*k₂ - 4109238*c*σ^2 + 4572288*d^6*k^2 + 1143072*d^6*σ^2 + 22185576*d^4*k^2 + 2286144*d^4*k₂ + 5474952*d^4*σ^2 - 843696*d^3*k*σ - 598752*d^3*σ₂ + 5932836*d^2*k^2 + 12315240*d^2*k₂ + 2272473*d^2*σ^2 - 1414800*d*k*σ - 4631202*d*σ₂ + 381024*k^2*t - 2545936*k^2 - 762048*k₂*t + 4383360*k₂ + 190512*σ^2*t - 2771104*σ^2)/142884 := by
  simp only [secondCubicCurl, DiskJetData.curlRow, transverseCurl, ← homogeneousComponent_pderiv,
    ← map_sub, ← diskRayHom_coefficient]
  simp [circularPressureSecondAmplitudeCubicShape, addedCubicShape, cubicPitch, freeBinormalData,
    circularPressureSecondAmplitudeShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
    DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
    rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly,
    pderiv_X, diskRayHom, pderiv_natConstant]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    coeff_one_product, coeff_two_product, Polynomial.mul_coeff_zero, mul_pow, Polynomial.coeff_X_pow,
    pow_two, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
    Polynomial.coeff_zero]
  norm_num [curvature, torsion, AmplitudeTwo.angle,
    shapeZ30, shapeZ21, shapeZ12, shapeZ03, shapeX30, shapeX21, shapeX12, shapeX03,
    shapeYpart21, shapeYpart12, shapeYpart03, shapeh20, shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
    amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;> ring



private theorem shapeH20_eq_binormal (c t d k k₂ σ σ₂ : ℂ) :
    shapeh20 c t d k k₂ σ σ₂ = circularPressureSecondAmplitudeBinormal c d k k₂ σ σ₂ := by
  obtain ⟨_, hV₂⟩ := pressureSecondRawCurl_rays c d k k₂ σ σ₂
  obtain ⟨_, hV₁⟩ := pressureSecondRawCurl_lower c d k k₂ σ σ₂
  apply AmplitudeTwo.ext <;>
    norm_num [shapeh20, circularPressureSecondAmplitudeBinormal, rawF, hV₁, hV₂] <;> ring

/-- The quadratic forcing term of the algebraic cubic row `Eₐ`. -/
def circularPressureQuadraticForcingAlgebraicRow (c t d k σ : ℂ) : ℂ :=
  ((-809676*c^2-1714608*c*d^4-1190700*c*d^2+378189*c+1143072*d^6+
    5546394*d^4+1583001*d^2+95256*t+135383)/35721)*k^2 -
  (d*(1512*c*d^2-1092*c+648*d^2-8509)/378)*k*σ +
  ((95256*c^2-1714608*c*d^4-428652*c*d^2-2783214*c+1143072*d^6+
    5474952*d^4+2372265*d^2+190512*t-1999237)/142884)*σ^2

/-- Doubled amplitude coefficient of the algebraic row, evaluated on the particular cubic shape. -/
def circularPressureSecondAmplitudeAlgebraicRow (c t d k k₂ σ σ₂ : ℂ) : ℂ :=
  (eval (![0, 1] : Fin 2 → SecondShapeJet) (secondCubicCurl c t d k k₂ σ σ₂)).quadratic

theorem circularPressureSecondAmplitudeAlgebraicRow_eq (c t d k k₂ σ σ₂ τ₂ : ℂ)
    (h : d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0) :
    circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ =
      stagedDoubledColumns c (-(d^2)) t 0 2*k₂+stagedDoubledColumns c (-(d^2)) t 1 2*τ₂+
      circularPressureQuadraticForcingAlgebraicRow c t d k σ := by
  unfold circularPressureSecondAmplitudeAlgebraicRow
  rw [pressureSecondCubicCurl_algebraic]
  norm_num [stagedDoubledColumns, entryPart, columnScale, columnScales, columnEntries,
    evalBivariate, evalInt, evalCoeffs, circularPressureQuadraticForcingAlgebraicRow]
  linear_combination ((63504*c^2-42336*c*d^2-147336*c-11088*d^2-85763)/2646)*h

theorem circularPressureQuadraticForcingAlgebraicRow_eq_staged (c t d : ℂ) :
    circularPressureQuadraticForcingAlgebraicRow c t d (d^2*stagedAxisB c)
      (2*d*stagedAxisA c (-(d^2))) = stagedDoubledColumns c (-(d^2)) t 2 2 := by
  norm_num [circularPressureQuadraticForcingAlgebraicRow, stagedAxisA, stagedAxisB,
    stagedDoubledColumns, entryPart, columnScale, columnScales, columnEntries,
    evalBivariate, evalInt, evalCoeffs]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem pressureSecondCubicCurl_differential_rays (c t d k k₂ σ σ₂ : ℂ) :
    let F := secondCubicCurl c t d k k₂ σ σ₂
    let fU := eval (![1, 0] : Fin 2 → SecondShapeJet) F
    let fV := eval (![0, 1] : Fin 2 → SecondShapeJet) F
    let fUV := eval (![1, 1] : Fin 2 → SecondShapeJet) F
    fU.quadratic = (816480*c^2*d*k*σ + 816480*c^2*d*σ₂ + 136080*c^2*k^2 - 272160*c^2*k₂ + 340200*c^2*σ^2 - 1959552*c*d^4*k^2 - 489888*c*d^4*σ^2 - 61236*c*d^3*k*σ - 81648*c*d^3*σ₂ - 2258928*c*d^2*k^2 - 108864*c*d^2*k₂ - 326592*c*d^2*σ^2 + 353808*c*d*k*σ + 1192968*c*d*σ₂ + 663876*c*k^2 - 1564488*c*k₂ + 1078218*c*σ^2 + 653184*d^6*k^2 + 163296*d^6*σ^2 - 316386*d^5*k*σ - 163296*d^5*σ₂ - 3136320*d^4*k^2 - 777276*d^4*σ^2 + 184113*d^3*k*σ + 199908*d^3*σ₂ - 2761812*d^2*k^2 - 1181520*d^2*k₂ - 590202*d^2*σ^2 + 40824*d*k*σ*t - 734382*d*k*σ + 40824*d*σ₂*t + 239976*d*σ₂ - 54432*k^2*t + 409636*k^2 + 108864*k₂*t - 820872*k₂ - 13608*σ^2*t + 499768*σ^2)/20412 ∧
      fUV.quadratic - fU.quadratic - fV.quadratic = (2159136*c^2*k*σ + 1079568*c^2*σ₂ - 2286144*c*d^3*k^2 - 1809864*c*d^3*σ^2 - 222264*c*d^2*k*σ + 158760*c*d^2*σ₂ - 1651104*c*d*k^2 - 1058400*c*d*k₂ - 672084*c*d*σ^2 - 1151136*c*k*σ - 642600*c*σ₂ - 1651104*d^5*k^2 - 412776*d^5*σ^2 + 746172*d^4*k*σ + 63504*d^4*σ₂ - 338688*d^3*k^2 - 889056*d^3*k₂ - 762237*d^3*σ^2 - 912051*d^2*k*σ - 371070*d^2*σ₂ - 250796*d*k^2 - 86352*d*k₂ - 296534*d*σ^2 + 222264*k*σ*t - 1835838*k*σ + 111132*σ₂*t - 955509*σ₂)/23814 ∧
      fUV.linear - fU.linear - fV.linear = (719712*c^2*σ + 26460*c*d^2*σ - 352800*c*d*k - 428400*c*σ + 2646*d^4*σ - 74088*d^3*k - 61845*d^2*σ - 28784*d*k + 74088*σ*t - 637006*σ)/15876 := by
  dsimp only []
  refine ⟨?_, ?_, ?_⟩
  all_goals
    try rw [pressureSecondCubicCurl_algebraic]
    simp only [secondCubicCurl, DiskJetData.curlRow, transverseCurl, ← homogeneousComponent_pderiv,
      ← map_sub, ← diskRayHom_coefficient]
    simp [circularPressureSecondAmplitudeCubicShape, addedCubicShape, cubicPitch, freeBinormalData,
      circularPressureSecondAmplitudeShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly,
      pderiv_X, diskRayHom, pderiv_natConstant]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, coeff_two_product, Polynomial.mul_coeff_zero, mul_pow, Polynomial.coeff_X_pow,
      pow_two, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_zero]
    norm_num [curvature, torsion, AmplitudeTwo.angle,
      shapeZ30, shapeZ21, shapeZ12, shapeZ03, shapeX30, shapeX21, shapeX12, shapeX03,
      shapeYpart21, shapeYpart12, shapeYpart03, shapeh20, shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
      amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;> ring


/-- The quadratic forcing term of the differential cubic row `E_d`. -/
def circularPressureQuadraticForcingDifferentialRow (c t d k σ : ℂ) : ℂ :=
  (-(3953124*c^2+13716864*c*d^4+9382716*c*d^2-1697787*c+6286896*d^6+
    6512562*d^4+4887477*d^2+476280*t-3303418)/35721)*k^2 -
  (d*(19656*c*d^2+17556*c-29484*d^4+23400*d^2+15149)/378)*k*σ +
  ((4667544*c^2-36006768*c*d^4-14526540*c*d^2+4227930*c-6286896*d^6-
    19137384*d^4-9145647*d^2+190512*t+351877)/142884)*σ^2

/-- The doubled amplitude coefficient in `E_d` on the explicit particular cubic
shape, after solving the `uv` component of the transverse curl for the free coefficient. -/
def circularPressureSecondAmplitudeDifferentialRow (c t d k k₂ σ σ₂ : ℂ) : ℂ :=
  let F := secondCubicCurl c t d k k₂ σ σ₂
  let fU := eval (![1, 0] : Fin 2 → SecondShapeJet) F
  let fV := eval (![0, 1] : Fin 2 → SecondShapeJet) F
  let fUV := eval (![1, 1] : Fin 2 → SecondShapeJet) F
  fU.quadratic + 3*d*(fUV.quadratic-fU.quadratic-fV.quadratic) +
    (σ-3*d*k)*(fUV.linear-fU.linear-fV.linear)

theorem circularPressureSecondAmplitudeDifferentialRow_eq (c t d k k₂ σ σ₂ τ₂ : ℂ)
    (h : d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0) :
    circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ =
      stagedDoubledColumns c (-(d^2)) t 0 1*k₂+stagedDoubledColumns c (-(d^2)) t 1 1*τ₂+
      circularPressureQuadraticForcingDifferentialRow c t d k σ := by
  obtain ⟨hU, hUV₂, hUV₁⟩ := pressureSecondCubicCurl_differential_rays c t d k k₂ σ σ₂
  unfold circularPressureSecondAmplitudeDifferentialRow
  dsimp only []
  rw [hUV₂, hUV₁, hU]
  norm_num [stagedDoubledColumns, entryPart, columnScale, columnScales, columnEntries,
    evalBivariate, evalInt, evalCoeffs, circularPressureQuadraticForcingDifferentialRow]
  linear_combination ((465696*c^2+42336*c*d^2-59556*c-97776*d^2+42336*t-287395)/2646)*h

theorem circularPressureQuadraticForcingDifferentialRow_eq_staged (c t d : ℂ) :
    circularPressureQuadraticForcingDifferentialRow c t d (d^2*stagedAxisB c)
      (2*d*stagedAxisA c (-(d^2))) = stagedDoubledColumns c (-(d^2)) t 2 1 := by
  norm_num [circularPressureQuadraticForcingDifferentialRow, stagedAxisA, stagedAxisB,
    stagedDoubledColumns, entryPart, columnScale, columnScales, columnEntries,
    evalBivariate, evalInt, evalCoeffs]
  ring

private theorem cubic_zero_by_values {p : DiskPolynomial SecondShapeJet} (hp : p.IsHomogeneous 3)
    (hu : eval (![1, 0] : Fin 2 → SecondShapeJet) p = 0)
    (hv : eval (![0, 1] : Fin 2 → SecondShapeJet) p = 0)
    (huv : eval (![1, 1] : Fin 2 → SecondShapeJet) p = 0)
    (humv : eval (![1, -1] : Fin 2 → SecondShapeJet) p = 0) :
    p = 0 := by
  have he : p = monomial (exponent 3 0) (p.coeff (exponent 3 0)) +
      monomial (exponent 2 1) (p.coeff (exponent 2 1)) +
      monomial (exponent 1 2) (p.coeff (exponent 1 2)) +
      monomial (exponent 0 3) (p.coeff (exponent 0 3)) := by
    ext1 e
    obtain ⟨i, j, rfl⟩ := exponent_surjective e
    by_cases h : i+j=3
    · have hCases : (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
          (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3) := by omega
      rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [coeff_monomial, exponent_eq_iff]
    · rw [hp.coeff_eq_zero (by rwa [exponent_degree])]
      simp [coeff_monomial, exponent_eq_iff, show ¬(3 = i ∧ 0 = j) by omega,
        show ¬(2 = i ∧ 1 = j) by omega, show ¬(1 = i ∧ 2 = j) by omega,
        show ¬(0 = i ∧ 3 = j) by omega]
  simp only [monomial_exponent, pow_zero, pow_one, mul_one] at he
  rw [he] at hu hv huv humv ⊢
  simp [uPoly, vPoly] at hu hv
  simp [uPoly, vPoly, hu, hv] at huv humv
  have h21 : p.coeff (exponent 2 1) = 0 := by
    apply AmplitudeTwo.ext
    · have h := congrArg AmplitudeTwo.constant huv
      have h' := congrArg AmplitudeTwo.constant humv
      simp at h h' ⊢
      linear_combination (h-h')/2
    · have h := congrArg AmplitudeTwo.linear huv
      have h' := congrArg AmplitudeTwo.linear humv
      simp at h h' ⊢
      linear_combination (h-h')/2
    · have h := congrArg AmplitudeTwo.quadratic huv
      have h' := congrArg AmplitudeTwo.quadratic humv
      simp at h h' ⊢
      linear_combination (h-h')/2
  have h12 : p.coeff (exponent 1 2) = 0 := by simpa [h21] using huv
  simp [hu, hv, h21, h12]


private def cubicMetric (c t : ℂ) : DiskPolynomial SecondShapeJet :=
  let b30 := (7056*c^2+61992*c-1764*t+54373)/5292
  firstMetric c + C (AmplitudeTwo.scalar (67/6 + 6*c - 2*b30))*uPoly^3 +
    C (AmplitudeTwo.scalar (91/6 - 6*c - 2*t))*uPoly*vPoly^2

private theorem coeff_three_product {R : Type*} [CommSemiring R] (p q : Polynomial R) :
    (p*q).coeff 3 = p.coeff 0*q.coeff 3 + p.coeff 1*q.coeff 2 +
      p.coeff 2*q.coeff 1 + p.coeff 3*q.coeff 0 := by
  have h : Finset.antidiagonal 3 = {(0,3),(1,2),(2,1),(3,0)} := by decide
  rw [Polynomial.coeff_mul,h]
  simp
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
/-- The metric and flux-Jacobian equations of the particular cubic shape,
through the quadratic amplitude at frequency `2m`. -/
theorem circularPressureSecondAmplitudeCubicShape_metricJacobian (c t d k k₂ σ σ₂ : ℂ) :
    let q := circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂
    let κ := curvature k k₂
    let τ := torsion d k σ σ₂
    let w := cubicPitch c
    homogeneousComponent 3 (q.rawMetric 1 κ τ w (cubicMetric c t)) = 0 ∧
      homogeneousComponent 2 (q.rawJacobian 1 κ τ (firstT c)) = 0 := by
  dsimp only []
  refine ⟨?_, ?_⟩ <;>
    first
    | apply quadratic_zero_by_values (homogeneousComponent_isHomogeneous _ _)
    | apply cubic_zero_by_values (homogeneousComponent_isHomogeneous _ _)
  all_goals
    rw [← diskRayHom_coefficient]
    simp [circularPressureSecondAmplitudeCubicShape, addedCubicShape, freeBinormalData,
      circularPressureSecondAmplitudeShape, cubicPitch, cubicMetric, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      DiskJetData.rawMetric, DiskJetData.rawJacobian, DiskJetData.toroidalTangent,
      firstT, firstMetric, pitch, dotProduct, Fin.sum_univ_three,
      cross_apply, uPoly, vPoly, pderiv_X, diskRayHom]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, coeff_two_product, coeff_three_product, Polynomial.mul_coeff_zero, mul_pow,
      Polynomial.coeff_X_pow, pow_two, pow_succ, Polynomial.coeff_C, Polynomial.coeff_X,
      Polynomial.coeff_one, Polynomial.coeff_zero]
    apply AmplitudeTwo.ext <;>
      norm_num [curvature, torsion, AmplitudeTwo.angle, shapeh20,
        shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
        shapeX30, shapeX21, shapeX12, shapeX03, shapeYpart21, shapeYpart12, shapeYpart03,
        shapeZ30, shapeZ21, shapeZ12, shapeZ03,
        amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;> ring


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
/-- On the linear and doubled quadratic-compatibility loci, the particular cubic
shape solves the degree-two transverse covariant equations. -/
theorem circularPressureSecondAmplitudeCubicShape_covariant (c t d k k₂ σ σ₂ : ℂ)
    (hE₁ : -(252*c*d*σ+168*c*k-126*d^2*k+129*d*σ+158*k)/21 = 0)
    (hE₂ : circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0) :
    let q := circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂
    let κ := curvature k k₂
    let τ := torsion d k σ σ₂
    let w := cubicPitch c
    homogeneousComponent 2 (q.rawCovariant 1 κ τ w (rhsU c) 0) = 0 ∧
      homogeneousComponent 2 (q.rawCovariant 1 κ τ w (rhsV c) 1) = 0 := by
  rw [circularPressureSecondAmplitudeRow_eq c d k k₂ σ σ₂ (torsion d k σ σ₂).quadratic
    (by dsimp [torsion]; ring)] at hE₂
  norm_num [torsion, circularPressureQuadraticForcingFirstRow] at hE₂
  dsimp only []
  constructor <;> apply quadratic_zero_by_values (homogeneousComponent_isHomogeneous _ _)
  all_goals
    rw [← diskRayHom_coefficient]
    simp [circularPressureSecondAmplitudeCubicShape, addedCubicShape, freeBinormalData,
      circularPressureSecondAmplitudeShape, cubicPitch, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly,
      pderiv_X, diskRayHom, pderiv_natConstant]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, coeff_two_product, Polynomial.mul_coeff_zero, mul_pow,
      Polynomial.coeff_X_pow, pow_two, pow_succ, Polynomial.coeff_C, Polynomial.coeff_X,
      Polynomial.coeff_one, Polynomial.coeff_zero]
    apply AmplitudeTwo.ext <;>
      norm_num [curvature, torsion, AmplitudeTwo.angle, shapeh20,
        shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
        shapeX30, shapeX21, shapeX12, shapeX03, shapeYpart21, shapeYpart12, shapeYpart03,
        shapeZ30, shapeZ21, shapeZ12, shapeZ03,
        amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;>
      first | (ring; done) | linear_combination hE₁/3 | linear_combination -hE₁/3 |
        linear_combination hE₂/3 | linear_combination -hE₂/3

private def ellipseA (k k₂ : ℂ) : SecondShapeJet := ⟨1, -k, k^2-k₂⟩
private def ellipseB (k σ σ₂ : ℂ) : SecondShapeJet := ⟨0, σ, σ₂+k*σ⟩

private theorem secondAmplitudeShape_order (c d k k₂ σ σ₂ : ℂ) :
    (circularPressureSecondAmplitudeShape c d k k₂ σ σ₂).VanishesBelow 1 := by
  intro i
  constructor <;> intro e he <;>
    have he₀ : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by omega) <;> subst e <;>
    fin_cases i <;> simp [← constantCoeff_eq, circularPressureSecondAmplitudeShape, uPoly, vPoly]

private theorem ellipseLineBinormal (c d k k₂ σ σ₂ : ℂ) :
    let a := ellipseA k k₂
    let b := ellipseB k σ σ₂
    let cv := curvature k k₂
    let w := AmplitudeTwo.scalar (1/3 : ℂ)
    let τ := torsion d k σ σ₂
    homogeneousComponent 1 ((circularPressureSecondAmplitudeShape c d k k₂ σ σ₂).fieldLine 1
      (curvature k k₂) τ pitch 1) =
      C (AmplitudeTwo.angle d b + τ*a + w*cv)*uPoly +
      C (AmplitudeTwo.angle d cv - w*b)*vPoly := by
  dsimp only []
  have hu : (uPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  apply sub_eq_zero.mp
  apply linear_zero_by_values ((homogeneousComponent_isHomogeneous _ _).sub
    ((hu.C_mul _).add (hv.C_mul _)))
  all_goals
    rw [map_sub, ← diskRayHom_coefficient]
    simp [circularPressureSecondAmplitudeShape, DiskJetData.fieldLine, DiskJetData.fieldLineChange,
      DiskJetData.toroidalChange, DiskJetData.partial, pitch, uPoly, vPoly, pderiv_X, diskRayHom]
    try simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, Polynomial.mul_coeff_zero, mul_pow, Polynomial.coeff_X_pow,
      pow_two, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_zero]
    apply AmplitudeTwo.ext <;>
      norm_num [ellipseA, ellipseB, curvature, torsion, AmplitudeTwo.angle,
        amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;> ring

private theorem equal_of_amplitude_product {p q : SecondShapeJet} (k k₂ : ℂ)
    (h : AmplitudeTwo.scalar (2/3) * curvature k k₂ * p =
      AmplitudeTwo.scalar (2/3) * curvature k k₂ * q) : p = q := by
  have h₀ := congrArg AmplitudeTwo.constant h
  have h₁ := congrArg AmplitudeTwo.linear h
  have h₂ := congrArg AmplitudeTwo.quadratic h
  norm_num [curvature] at h₀ h₁ h₂
  apply AmplitudeTwo.ext
  · exact h₀
  · linear_combination (3/2 : ℂ)*h₁-k*h₀
  · linear_combination (3/2 : ℂ)*h₂-(3/2 : ℂ)*k*h₁+(k^2-k₂)*h₀

/-- The retained covariant equations through quadratic amplitude, with an
arbitrary quadratic transverse binormal coefficient and higher extension. -/
def circularPressureSecondRawQuadraticRows (c d k k₂ σ σ₂ : ℂ) (h : SecondShapeJet)
    (r : DiskJetData SecondShapeJet) : Prop :=
  let q := (circularPressureSecondAmplitudeShape c d k k₂ σ σ₂ +
    freeBinormalData 0 h (AmplitudeTwo.angle d h)) + r
  homogeneousComponent 2 (q.rawCovariant 1 (curvature k k₂) (torsion d k σ σ₂) pitch (rhsU c) 0) = 0 ∧
  homogeneousComponent 2 (q.rawCovariant 1 (curvature k k₂) (torsion d k σ σ₂) pitch (rhsV c) 1) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
private theorem pressureSecondRawCurl_linearAtU (c d k k₂ σ σ₂ : ℂ) :
    (eval (![1, 0] : Fin 2 → SecondShapeJet) (rawCurl c d k k₂ σ σ₂)).linear =
      -(252*c*d*σ + 1008*c*k - 63*d^3*σ - 84*d^2*k + 275*d*σ + 948*k)/126 := by
  simp only [rawCurl, DiskJetData.curlRow, transverseCurl, ← homogeneousComponent_pderiv,
    ← map_sub, ← diskRayHom_coefficient]
  simp [circularPressureSecondAmplitudeShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
    DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
    rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly,
    pderiv_X, diskRayHom, pderiv_natConstant]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    coeff_one_product, Polynomial.mul_coeff_zero, mul_pow, Polynomial.coeff_X_pow,
    pow_two, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
    Polynomial.coeff_zero]
  norm_num [curvature, torsion, AmplitudeTwo.angle,
    shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
    amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;> ring

/-- The raw quadratic covariant equations force the compensated doubled row, allowing
any higher transverse shape terms and any free quadratic binormal coefficient. -/
theorem circularPressureSecondQuadraticClosure_of_raw (c d k k₂ σ σ₂ : ℂ) (h : SecondShapeJet)
    (r : DiskJetData SecondShapeJet) (hr : r.VanishesBelow 3)
    (hRows : circularPressureSecondRawQuadraticRows c d k k₂ σ σ₂ h r) :
    h = circularPressureSecondAmplitudeBinormal c d k k₂ σ σ₂ ∧
      (-(252*c*d*σ+168*c*k-126*d^2*k+129*d*σ+158*k)/21 = 0) ∧
      circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 := by
  let q := circularPressureSecondAmplitudeShape c d k k₂ σ σ₂
  let a := ellipseA k k₂
  let b := ellipseB k σ σ₂
  let cv := curvature k k₂
  let cv' := AmplitudeTwo.angle d cv
  let w := AmplitudeTwo.scalar (1/3 : ℂ)
  let τ := torsion d k σ σ₂
  let h' := AmplitudeTwo.angle d h
  let p := AmplitudeTwo.angle d b + τ*a + w*cv
  have hw : pitch.coeff 0 = w := by change constantCoeff pitch = w; simp [pitch, w]
  have hu₀ : (q.partial 0 0).coeff 0 = a := by
    change constantCoeff (q.partial 0 0) = a
    simp [q, a, ellipseA, DiskJetData.partial, circularPressureSecondAmplitudeShape, pderiv_X, uPoly, vPoly]
  have hu₁ : (q.partial 0 1).coeff 0 = b := by
    change constantCoeff (q.partial 0 1) = b
    simp [q, b, ellipseB, DiskJetData.partial, circularPressureSecondAmplitudeShape, pderiv_X, uPoly, vPoly]
  have hv₀ : (q.partial 1 0).coeff 0 = 0 := by
    change constantCoeff (q.partial 1 0) = 0
    simp [q, DiskJetData.partial, circularPressureSecondAmplitudeShape, pderiv_X, uPoly, vPoly]
  have hv₁ : (q.partial 1 1).coeff 0 = cv := by
    change constantCoeff (q.partial 1 1) = cv
    simp [q, cv, DiskJetData.partial, circularPressureSecondAmplitudeShape, pderiv_X, uPoly, vPoly]
  have hD₁ : homogeneousComponent 1 (q.fieldLine 1 (curvature k k₂) τ pitch 1) =
      C p*uPoly + C (cv'-w*b)*vPoly := ellipseLineBinormal c d k k₂ σ σ₂
  have hc := curlRow_freeBinormal_of_rawRows q r 0 a b cv cv' w h h' p 1
    (curvature k k₂) τ pitch (rhsU c) (rhsV c) (secondAmplitudeShape_order c d k k₂ σ σ₂)
    hr hw hu₀ hu₁ hv₀ hv₁ hD₁ hRows.1 hRows.2
  have hV := congrArg (eval (![0, 1] : Fin 2 → SecondShapeJet)) hc
  have hU := congrArg (eval (![1, 0] : Fin 2 → SecondShapeJet)) hc
  simp [uPoly, vPoly] at hU hV
  have hV' : rawF c d k k₂ σ σ₂ 0 1 = AmplitudeTwo.scalar (2/3) * cv * h := by
    change rawF c d k k₂ σ σ₂ 0 1 - 2*cv*w*h = 0 at hV
    have hs : AmplitudeTwo.scalar (2/3 : ℂ) = 2*w := by
      apply AmplitudeTwo.ext <;> norm_num [w, amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic]
    rw [hs]
    linear_combination hV
  have hElim : h = circularPressureSecondAmplitudeBinormal c d k k₂ σ σ₂ :=
    equal_of_amplitude_product k k₂ (hV'.symm.trans (circularPressureSecondAmplitudeBinormal_eq c d k k₂ σ σ₂))
  change rawF c d k k₂ σ σ₂ 1 0 + 2*(cv*h'+(2*b*w-cv')*h) = 0 at hU
  have hq := congrArg AmplitudeTwo.quadratic hU
  change (rawF c d k k₂ σ σ₂ 1 0 +
    2*(cv*AmplitudeTwo.angle d h+(2*b*w-cv')*h)).quadratic = 0 at hq
  rw [hElim] at hq


  have hLinear : -(252*c*d*σ+168*c*k-126*d^2*k+129*d*σ+158*k)/21 = 0 := by
    have hl := congrArg AmplitudeTwo.linear hU
    change (rawF c d k k₂ σ σ₂ 1 0 +
      2*(cv*AmplitudeTwo.angle d h+(2*b*w-cv')*h)).linear = 0 at hl
    rw [hElim] at hl
    obtain ⟨_, hV₁⟩ := pressureSecondRawCurl_lower c d k k₂ σ σ₂
    have hU₁ := pressureSecondRawCurl_linearAtU c d k k₂ σ σ₂
    norm_num [cv, cv', b, w, curvature, ellipseB, circularPressureSecondAmplitudeBinormal, rawF,
      AmplitudeTwo.angle, amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic,
      hV₁, hU₁] at hl
    linear_combination hl
  exact ⟨hElim, hLinear, hq⟩

/-- The raw quadratic covariant equations force the compensated doubled row, allowing
any higher transverse shape terms and any free quadratic binormal coefficient. -/
theorem circularPressureSecondAmplitudeRow_necessary (c d k k₂ σ σ₂ : ℂ) (h : SecondShapeJet)
    (r : DiskJetData SecondShapeJet) (hr : r.VanishesBelow 3)
    (hRows : circularPressureSecondRawQuadraticRows c d k k₂ σ σ₂ h r) :
    circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 :=
  (circularPressureSecondQuadraticClosure_of_raw c d k k₂ σ σ₂ h r hr hRows).2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem pressureSecondCubicCurl_mixed_constant (c t d k k₂ σ σ₂ : ℂ) :
    let F := secondCubicCurl c t d k k₂ σ σ₂
    (eval (![1, 1] : Fin 2 → SecondShapeJet) F).constant -
      (eval (![1, 0] : Fin 2 → SecondShapeJet) F).constant -
      (eval (![0, 1] : Fin 2 → SecondShapeJet) F).constant = 0 := by
  dsimp only []
  simp only [secondCubicCurl, DiskJetData.curlRow, transverseCurl, ← homogeneousComponent_pderiv,
    ← map_sub, ← diskRayHom_coefficient]
  simp [circularPressureSecondAmplitudeCubicShape, addedCubicShape, cubicPitch, freeBinormalData,
    circularPressureSecondAmplitudeShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
    DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
    rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly,
    pderiv_X, diskRayHom, pderiv_natConstant]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    coeff_one_product, coeff_two_product, Polynomial.mul_coeff_zero, mul_pow, Polynomial.coeff_X_pow,
    pow_two, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
    Polynomial.coeff_zero]
  norm_num [curvature, torsion, AmplitudeTwo.angle,
    shapeZ30, shapeZ21, shapeZ12, shapeZ03, shapeX30, shapeX21, shapeX12, shapeX03,
    shapeYpart21, shapeYpart12, shapeYpart03, shapeh20, shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
    amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;> ring

set_option maxHeartbeats 400000 in
private theorem addedCubicShape_order (c t d k k₂ σ σ₂ : ℂ) :
    (addedCubicShape c t d k k₂ σ σ₂).VanishesBelow 3 := by
  have hu : (uPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have h30 (a : SecondShapeJet) : VanishesBelow 3 (C a*uPoly^3) :=
    vanishesBelow_of_homogeneous ((hu.pow 3).C_mul a)
  have h21 (a : SecondShapeJet) : VanishesBelow 3 (C a*uPoly^2*vPoly) :=
    vanishesBelow_of_homogeneous (((hu.pow 2).C_mul a).mul hv)
  have h12 (a : SecondShapeJet) : VanishesBelow 3 (C a*uPoly*vPoly^2) :=
    vanishesBelow_of_homogeneous ((hu.C_mul a).mul (hv.pow 2))
  have h03 (a : SecondShapeJet) : VanishesBelow 3 (C a*vPoly^3) :=
    vanishesBelow_of_homogeneous ((hv.pow 3).C_mul a)
  have hx (a b c e : SecondShapeJet) :
      VanishesBelow 3 (C a*uPoly^3+C b*uPoly^2*vPoly+C c*uPoly*vPoly^2+C e*vPoly^3) :=
    (((h30 a).add (h21 b)).add (h12 c)).add (h03 e)
  have hy (b c e : SecondShapeJet) : VanishesBelow 3 (C b*uPoly^2*vPoly+C c*uPoly*vPoly^2+C e*vPoly^3) :=
    ((h21 b).add (h12 c)).add (h03 e)
  intro i
  fin_cases i
  · exact ⟨hx _ _ _ _, hx _ _ _ _⟩
  · exact ⟨hy _ _ _, hy _ _ _⟩
  · exact ⟨hx _ _ _ _, hx _ _ _ _⟩

private theorem ellipseCubicPitchLineBinormal (c d k k₂ σ σ₂ : ℂ) :
    let a := ellipseA k k₂
    let b := ellipseB k σ σ₂
    let cv := curvature k k₂
    let w := AmplitudeTwo.scalar (1/3 : ℂ)
    let τ := torsion d k σ σ₂
    homogeneousComponent 1 ((circularPressureSecondAmplitudeShape c d k k₂ σ σ₂).fieldLine 1
      (curvature k k₂) τ (cubicPitch c) 1) =
      C (AmplitudeTwo.angle d b + τ*a + w*cv)*uPoly + C (AmplitudeTwo.angle d cv - w*b)*vPoly := by
  dsimp only []
  rw [← ellipseLineBinormal c d k k₂ σ σ₂]
  let q := circularPressureSecondAmplitudeShape c d k k₂ σ σ₂
  let R := C (AmplitudeTwo.scalar (-(5292*c^2+8127*c+5513)/2646))*(uPoly^2+vPoly^2)
  let p := uPoly*q.partial 1 1-vPoly*q.partial 0 1
  have hR : VanishesBelow 2 R := by
    have hu : (uPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
    have hv : (vPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
    exact vanishesBelow_of_homogeneous (((hu.pow 2).add (hv.pow 2)).C_mul _)
  have hRP := (hR.mul (vanishesBelow_zero p)).homogeneousComponent_eq_zero (show 1 < 2+0 by decide)
  simp only [DiskJetData.fieldLine, DiskJetData.fieldLineChange, Pi.add_apply,
    show cubicPitch c = pitch+R from rfl, add_mul]
  change homogeneousComponent 1 (((![0, 0, C 1] : ShapeVector SecondShapeJet) 1) +
    (q.toroidalChange 1 (curvature k k₂) (torsion d k σ σ₂) 1 + (pitch*p+R*p))) = _
  simp [map_add, hRP] <;> rfl

private theorem secondAmplitudeCubicShape_onlyHigher (c t d k k₂ σ σ₂ : ℂ) :
    ∃ rest : DiskJetData SecondShapeJet, rest.VanishesBelow 2 ∧
      circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ = circularPressureSecondAmplitudeShape c d k k₂ σ σ₂ + rest := by
  let h := shapeh20 c t d k k₂ σ σ₂
  refine ⟨freeBinormalData 0 h (AmplitudeTwo.angle d h) + addedCubicShape c t d k k₂ σ σ₂,
    (freeBinormalData_order 0 h (AmplitudeTwo.angle d h)).add
      ((addedCubicShape_order c t d k k₂ σ σ₂).mono (by decide)), ?_⟩
  unfold circularPressureSecondAmplitudeCubicShape
  apply DiskJetData.add_assoc

/-- The retained degree-three covariant rows for the explicit doubled-amplitude
shape with a free pure-`u³` binormal term and a higher extension. -/
def circularPressureSecondRawCubicRows (c t d k k₂ σ σ₂ : ℂ) (h : SecondShapeJet)
    (r : DiskJetData SecondShapeJet) : Prop :=
  let q := (circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ +
    freeBinormalData 1 h (AmplitudeTwo.angle d h)) + r
  homogeneousComponent 3 (q.rawCovariant 1 (curvature k k₂) (torsion d k σ σ₂) (cubicPitch c) (rhsU c) 0) = 0 ∧
  homogeneousComponent 3 (q.rawCovariant 1 (curvature k k₂) (torsion d k σ σ₂) (cubicPitch c) (rhsV c) 1) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
private theorem pressureSecondCubicCurl_linear_rays (c t d k k₂ σ σ₂ : ℂ) :
    (eval (![1, 0] : Fin 2 → SecondShapeJet) (secondCubicCurl c t d k k₂ σ σ₂)).linear =
      (90720*c^2*d*σ - 60480*c^2*k - 2268*c*d^3*σ - 6048*c*d^2*k + 132552*c*d*σ - 347664*c*k - 1134*d^5*σ + 5553*d^3*σ - 65640*d^2*k + 4536*d*σ*t + 26664*d*σ + 24192*k*t - 182416*k)/4536 ∧
    (eval (![0, 1] : Fin 2 → SecondShapeJet) (secondCubicCurl c t d k k₂ σ σ₂)).linear =
      -(-190512*c^2*d*σ - 211680*c^2*k + 31752*c*d^3*σ - 74088*c*d^2*k + 442008*c*d*σ - 1045464*c*k - 15876*d^4*k + 8316*d^3*σ - 342090*d^2*k + 257289*d*σ + 84672*k*t - 487040*k)/15876 := by
  constructor
  all_goals
    simp only [secondCubicCurl, DiskJetData.curlRow, transverseCurl, ← homogeneousComponent_pderiv,
      ← map_sub, ← diskRayHom_coefficient]
    simp [circularPressureSecondAmplitudeCubicShape, addedCubicShape, cubicPitch, freeBinormalData,
      circularPressureSecondAmplitudeShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly,
      pderiv_X, diskRayHom, pderiv_natConstant]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, coeff_two_product, Polynomial.mul_coeff_zero, mul_pow, Polynomial.coeff_X_pow,
      pow_two, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_zero]
    norm_num [curvature, torsion, AmplitudeTwo.angle,
      shapeZ30, shapeZ21, shapeZ12, shapeZ03, shapeX30, shapeX21, shapeX12, shapeX03,
      shapeYpart21, shapeYpart12, shapeYpart03, shapeh20, shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
      amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] <;> ring


/-- The first-amplitude compatibility rows with the tilt kept as an independent
coordinate and the first Riccati equation solved for torsion. -/
def circularPressureSecondLinearModalRows (c t d k σ : ℂ) : Fin 3 → ℂ :=
  ![-(252*c*d*σ+168*c*k-126*d^2*k+129*d*σ+158*k)/21,
    (-7560*c^2-19656*c*d^2-43458*c-3969*d^4-9747*d^2+3024*t-22802)/567*k +
      d*(465696*c^2+10584*c*d^2-59556*c-24444*d^2+42336*t-287395)/5292*σ,
    (105840*c^2+37044*c*d^2+522732*c+7938*d^4+171045*d^2-42336*t+243520)/7938*k +
      d*(63504*c^2-10584*c*d^2-147336*c-2772*d^2-85763)/5292*σ]

theorem circularPressureSecondLinearModalRows_eq_staged (c t d k σ τ : ℂ) (h : d*σ+2*τ = 0)
    (j : Fin 3) :
    circularPressureSecondLinearModalRows c t d k σ j =
      stagedDoubledColumns c (-(d^2)/4) t 0 j*k+stagedDoubledColumns c (-(d^2)/4) t 1 j*τ := by
  fin_cases j <;>
    norm_num [circularPressureSecondLinearModalRows, stagedDoubledColumns, entryPart,
      columnScale, columnScales, columnEntries, evalBivariate, evalInt, evalCoeffs]
  · linear_combination (-(84*c+43)/7)*h
  · linear_combination ((465696*c^2+10584*c*d^2-59556*c-24444*d^2+42336*t-287395)/5292)*h
  · linear_combination ((63504*c^2-10584*c*d^2-147336*c-2772*d^2-85763)/5292)*h

/-- The pure `u³` binormal coefficient fixed by the mixed transverse curl. -/
def circularPressureSecondCubicBinormal (c t d k k₂ σ σ₂ : ℂ) : SecondShapeJet :=
  let F := secondCubicCurl c t d k k₂ σ σ₂
  let m := eval (![1, 1] : Fin 2 → SecondShapeJet) F -
    eval (![1, 0] : Fin 2 → SecondShapeJet) F - eval (![0, 1] : Fin 2 → SecondShapeJet) F
  ⟨0, m.linear/2, (m.quadratic-k*m.linear)/2⟩

set_option maxHeartbeats 650000 in
/-- The free binormal shift in the retained cubic curl with a higher extension. -/
private theorem circularPressureSecondCubicFreeCurl (c t d k k₂ σ σ₂ : ℂ) (h : SecondShapeJet)
    (r : DiskJetData SecondShapeJet) (hr : r.VanishesBelow 4) :
    let q := (circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ +
      freeBinormalData 1 h (AmplitudeTwo.angle d h)) + r
    let cv := curvature k k₂
    let b := ellipseB k σ σ₂
    let w := AmplitudeTwo.scalar (1/3 : ℂ)
    let U := 3*(cv*AmplitudeTwo.angle d h+(2*b*w-AmplitudeTwo.angle d cv)*h)
    q.curlRow 3 1 cv (torsion d k σ σ₂) (cubicPitch c) (rhsU c) (rhsV c) =
      secondCubicCurl c t d k k₂ σ σ₂ + (C U*uPoly^2-C (6*cv*w*h)*uPoly*vPoly) := by
  let q := circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂
  let q₂ := circularPressureSecondAmplitudeShape c d k k₂ σ σ₂
  let a := ellipseA k k₂
  let b := ellipseB k σ σ₂
  let cv := curvature k k₂
  let cv' := AmplitudeTwo.angle d cv
  let w := AmplitudeTwo.scalar (1/3 : ℂ)
  let τ := torsion d k σ σ₂
  let wpoly := cubicPitch c
  let h' := AmplitudeTwo.angle d h
  let p := AmplitudeTwo.angle d b + τ*a + w*cv
  obtain ⟨rest, hrest, hq⟩ := secondAmplitudeCubicShape_onlyHigher c t d k k₂ σ σ₂
  change q = q₂+rest at hq
  have hq₁ : q.VanishesBelow 1 := by
    rw [hq]
    exact (secondAmplitudeShape_order c d k k₂ σ σ₂).add (hrest.mono (by decide))
  have hw : wpoly.coeff 0 = w := by change constantCoeff wpoly = w; simp [wpoly, cubicPitch, pitch, w, uPoly, vPoly]
  have hu₀ : (q.partial 0 0).coeff 0 = a := by
    rw [hq, DiskJetData.partial_axis_add hrest]
    change constantCoeff (q₂.partial 0 0) = a
    simp [q₂, a, ellipseA, DiskJetData.partial, circularPressureSecondAmplitudeShape, pderiv_X, uPoly, vPoly]
  have hu₁ : (q.partial 0 1).coeff 0 = b := by
    rw [hq, DiskJetData.partial_axis_add hrest]
    change constantCoeff (q₂.partial 0 1) = b
    simp [q₂, b, ellipseB, DiskJetData.partial, circularPressureSecondAmplitudeShape, pderiv_X, uPoly, vPoly]
  have hv₀ : (q.partial 1 0).coeff 0 = 0 := by
    rw [hq, DiskJetData.partial_axis_add hrest]
    change constantCoeff (q₂.partial 1 0) = 0
    simp [q₂, DiskJetData.partial, circularPressureSecondAmplitudeShape, pderiv_X, uPoly, vPoly]
  have hv₁ : (q.partial 1 1).coeff 0 = cv := by
    rw [hq, DiskJetData.partial_axis_add hrest]
    change constantCoeff (q₂.partial 1 1) = cv
    simp [q₂, cv, DiskJetData.partial, circularPressureSecondAmplitudeShape, pderiv_X, uPoly, vPoly] <;> rfl
  have hD₁ : homogeneousComponent 1 (q.fieldLine 1 (curvature k k₂) τ wpoly 1) =
      C p*uPoly + C (cv'-w*b)*vPoly := by
    rw [hq, DiskJetData.fieldLine_add]
    simp only [Pi.add_apply, map_add,
      (hrest.fieldLineChange 1 (curvature k k₂) τ wpoly 1).homogeneousComponent_eq_zero (show 1 < 2 by decide), add_zero]
    exact ellipseCubicPitchLineBinormal c d k k₂ σ σ₂
  have hqf := hq₁.add ((freeBinormalData_order 1 h h').mono (by decide : 1 ≤ 1+2))
  have hHigh := DiskJetData.rawCurl_ignoreHigher (n := 3) hqf hr 1 cv τ wpoly (rhsU c) (rhsV c)
  have hFree := rawCurl_freeBinormal q 1 a b cv cv' w h h' p 1 cv τ wpoly (rhsU c) (rhsV c)
    hw hu₀ hu₁ hv₀ hv₁ hD₁
  dsimp only [] at hFree
  rw [transverseCurl_freeBinormalShift] at hFree
  simp only [Nat.reduceAdd,Nat.cast_ofNat,pow_one,show (3 : SecondShapeJet)*2 = 6 by norm_num] at hFree
  exact hHigh.trans hFree

private theorem circularPressureSecondCubicClosure_of_raw (c t d k k₂ σ σ₂ : ℂ) (h : SecondShapeJet)
    (r : DiskJetData SecondShapeJet) (hr : r.VanishesBelow 4)
    (hRows : circularPressureSecondRawCubicRows c t d k k₂ σ σ₂ h r) :
    circularPressureSecondLinearModalRows c t d k σ 1 = 0 ∧
      circularPressureSecondLinearModalRows c t d k σ 2 = 0 ∧
      circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ = 0 ∧
      h = circularPressureSecondCubicBinormal c t d k k₂ σ σ₂ := by
  let b := ellipseB k σ σ₂
  let cv := curvature k k₂
  let cv' := AmplitudeTwo.angle d cv
  let w := AmplitudeTwo.scalar (1/3 : ℂ)
  let h' := AmplitudeTwo.angle d h
  have hc := (circularPressureSecondCubicFreeCurl c t d k k₂ σ σ₂ h r hr).symm
  rw [DiskJetData.curlRow,hRows.1,hRows.2] at hc
  simp only [transverseCurl,map_zero,sub_zero] at hc
  let F := secondCubicCurl c t d k k₂ σ σ₂
  let fU := eval (![1, 0] : Fin 2 → SecondShapeJet) F
  let fV := eval (![0, 1] : Fin 2 → SecondShapeJet) F
  let fUV := eval (![1, 1] : Fin 2 → SecondShapeJet) F
  have hV := congrArg (eval (![0, 1] : Fin 2 → SecondShapeJet)) hc
  have hU := congrArg (eval (![1, 0] : Fin 2 → SecondShapeJet)) hc
  have hUV := congrArg (eval (![1, 1] : Fin 2 → SecondShapeJet)) hc
  simp only [uPoly,vPoly,map_add,map_sub,map_mul,map_pow,eval_C,eval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,mul_zero,one_mul,mul_one,
    one_pow,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero,map_zero] at hU hV hUV
  change fV = 0 at hV
  change fU+3*(cv*h'+(2*b*w-cv')*h) = 0 at hU
  change fUV+(3*(cv*h'+(2*b*w-cv')*h)-6*cv*w*h) = 0 at hUV
  have hEa₂ : circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ = 0 :=
    congrArg AmplitudeTwo.quadratic hV
  have hF11 : fUV-fU-fV = AmplitudeTwo.scalar (2/3) * cv * h * 3 := by
    have hw₆ : AmplitudeTwo.scalar (2/3 : ℂ) * 3 = 6*w := by
      apply AmplitudeTwo.ext <;> norm_num [w, amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic]
    rw [show AmplitudeTwo.scalar (2/3)*cv*h*3 = AmplitudeTwo.scalar (2/3)*3*cv*h by ring, hw₆]
    linear_combination hUV-hU-hV
  have h₀ := congrArg AmplitudeTwo.constant hF11
  have h₁ := congrArg AmplitudeTwo.linear hF11
  have h₂ := congrArg AmplitudeTwo.quadratic hF11
  have hU₂ := congrArg AmplitudeTwo.quadratic hU
  have hF₀ := pressureSecondCubicCurl_mixed_constant c t d k k₂ σ σ₂
  change fUV.constant-fU.constant-fV.constant = 0 at hF₀
  norm_num [cv, curvature, amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] at h₀
  have hh₀ : h.constant = 0 := by linear_combination (hF₀-h₀)/2
  norm_num [b, ellipseB, cv, cv', curvature, w, h', AmplitudeTwo.angle, hh₀,
    amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] at h₁ h₂ hU₂

  have hEd₂ : circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ = 0 := by
    change fU.quadratic + 3*d*(fUV.quadratic-fU.quadratic-fV.quadratic) +
      (σ-3*d*k)*(fUV.linear-fU.linear-fV.linear) = 0
    linear_combination hU₂+3*d*h₂+(σ-3*d*k)*h₁
  obtain ⟨h20₁, h02₁⟩ := pressureSecondCubicCurl_linear_rays c t d k k₂ σ σ₂
  obtain ⟨_, _, h11₁⟩ := pressureSecondCubicCurl_differential_rays c t d k k₂ σ σ₂
  have hU₁ := congrArg AmplitudeTwo.linear hU
  norm_num [b, ellipseB, cv, cv', curvature, w, h', AmplitudeTwo.angle, hh₀,
    amplitudeNat_constant, amplitudeNat_linear, amplitudeNat_quadratic] at hU₁
  have hEd₁ : fU.linear+(3*d/2)*(fUV.linear-fU.linear-fV.linear) = 0 := by
    linear_combination hU₁+(3*d/2)*h₁
  change (eval (![1, 0] : Fin 2 → SecondShapeJet) (secondCubicCurl c t d k k₂ σ σ₂)).linear + _ = 0 at hEd₁
  rw [h11₁, h20₁] at hEd₁
  have hEa₁ := congrArg AmplitudeTwo.linear hV
  change (eval (![0, 1] : Fin 2 → SecondShapeJet) (secondCubicCurl c t d k k₂ σ σ₂)).linear = 0 at hEa₁
  rw [h02₁] at hEa₁
  refine ⟨?_, ?_, hEd₂, hEa₂, ?_⟩
  · norm_num [circularPressureSecondLinearModalRows]
    linear_combination hEd₁
  · norm_num [circularPressureSecondLinearModalRows]
    linear_combination hEa₁
  · apply AmplitudeTwo.ext
    · exact hh₀
    · change h.linear = (fUV-fU-fV).linear/2
      simp only [AmplitudeTwo.linear_sub]
      linear_combination -h₁/2
    · change h.quadratic = ((fUV-fU-fV).quadratic-k*(fUV-fU-fV).linear)/2
      simp only [AmplitudeTwo.linear_sub, AmplitudeTwo.quadratic_sub]
      linear_combination -h₂/2+k*h₁/2

/-- The raw cubic covariant equations force both compensated doubled rows for
every cubic free binormal term and every extension of transverse degree at least four. -/
theorem circularPressureSecondAmplitudeCubicRows_necessary (c t d k k₂ σ σ₂ : ℂ) (h : SecondShapeJet)
    (r : DiskJetData SecondShapeJet) (hr : r.VanishesBelow 4)
    (hRows : circularPressureSecondRawCubicRows c t d k k₂ σ σ₂ h r) :
    circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ = 0 := by
  obtain ⟨_, _, hd, ha, _⟩ := circularPressureSecondCubicClosure_of_raw c t d k k₂ σ σ₂ h r hr hRows
  exact ⟨hd, ha⟩

private def modalQuadraticPolynomial (a b c : SecondShapeJet) : DiskPolynomial SecondShapeJet :=
  C a*uPoly^2+C b*uPoly*vPoly+C c*vPoly^2

private theorem modalQuadraticPolynomial_homogeneous (a b c : SecondShapeJet) :
    (modalQuadraticPolynomial a b c).IsHomogeneous 2 := by
  have hu : (uPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  exact (((hu.pow 2).C_mul a).add ((hu.C_mul b).mul hv)).add ((hv.pow 2).C_mul c)

/-- The exact particular quadratic transverse step in the paper's triangular recurrence. -/
def circularPressureSecondParticularQuadraticStep (c d k k₂ σ σ₂ : ℂ) :
    HomogeneousShapeStep SecondShapeJet 2 := by
  let z := modalQuadraticPolynomial (shapeZ20 c d k k₂ σ σ₂)
    (shapeZ11 c d k k₂ σ σ₂) (shapeZ02 c d k k₂ σ σ₂)
  let x := modalQuadraticPolynomial (shapeX20 c d k k₂ σ σ₂)
    (shapeX11 c d k k₂ σ σ₂) (shapeX02 c d k k₂ σ σ₂)
  let y := modalQuadraticPolynomial 0 (shapeYpart11 c d k k₂ σ σ₂) (shapeYpart02 c d k k₂ σ σ₂)
  exact ⟨z, x, y, modalQuadraticPolynomial_homogeneous .., modalQuadraticPolynomial_homogeneous ..,
    modalQuadraticPolynomial_homogeneous ..⟩

theorem circularPressureSecondParticularQuadraticStep_apply (c d k k₂ σ σ₂ : ℂ) :
    (circularPressureSecondParticularQuadraticStep c d k k₂ σ σ₂).apply
      (circularPressureSecondLeadingShape d k k₂ σ σ₂) (diskAmplitudeAngle d) =
      circularPressureSecondAmplitudeShape c d k k₂ σ σ₂ := by
  apply congrArg₂ DiskJetData.mk
  · funext i
    fin_cases i <;>
      simp [HomogeneousShapeStep.apply, singleShapeTerm, circularPressureSecondParticularQuadraticStep,
        modalQuadraticPolynomial, circularPressureSecondLeadingShape, circularModalEllipseFactor, circularModalCurvature, curvature,
        circularPressureSecondAmplitudeShape, Matrix.vecHead, Matrix.vecTail, add_assoc]
  · funext i
    fin_cases i <;>
      simp [HomogeneousShapeStep.apply, singleShapeTerm, circularPressureSecondParticularQuadraticStep,
        modalQuadraticPolynomial, circularPressureSecondLeadingShape, circularModalEllipseFactor, circularModalCurvature, curvature,
        circularPressureSecondAmplitudeShape, diskAmplitudeAngle_add, diskAmplitudeAngle_C_mul_u_pow,
        diskAmplitudeAngle_C_mul_v_pow, diskAmplitudeAngle_C_mul_uv, Matrix.vecHead, Matrix.vecTail, add_assoc]

/-- The normalized quadratic step equations on the leading modal ellipse. -/
def circularPressureSecondQuadraticStepCompatible (c d k k₂ σ σ₂ : ℂ)
    (s : HomogeneousShapeStep SecondShapeJet 2) : Prop :=
  s.Compatible (circularPressureSecondLeadingShape d k k₂ σ σ₂) (diskAmplitudeAngle d)
    1 (circularModalCurvature k k₂) (circularModalTorsion d k σ σ₂)
    pitch (rhsU c) (rhsV c) (firstMetric c) (firstT c)

theorem circularPressureSecondParticularQuadraticStep_compatible (c d k k₂ σ σ₂ : ℂ) :
    circularPressureSecondQuadraticStepCompatible c d k k₂ σ σ₂
      (circularPressureSecondParticularQuadraticStep c d k k₂ σ σ₂) := by
  unfold circularPressureSecondQuadraticStepCompatible HomogeneousShapeStep.Compatible
  dsimp only []
  rw [circularPressureSecondParticularQuadraticStep_apply]
  exact circularPressureSecondAmplitudeShape_triangularRows c d k k₂ σ σ₂

/-- Any compatible quadratic step agrees with the explicit particular shape
up to the quadratic free binormal monomial. -/
theorem circularPressureSecondQuadraticStep_identification (c d k k₂ σ σ₂ : ℂ)
    (s : HomogeneousShapeStep SecondShapeJet 2)
    (h : circularPressureSecondQuadraticStepCompatible c d k k₂ σ σ₂ s) :
    ∃ b : SecondShapeJet,
      s.apply (circularPressureSecondLeadingShape d k k₂ σ σ₂) (diskAmplitudeAngle d) =
        circularPressureSecondAmplitudeShape c d k k₂ σ σ₂ + freeBinormalData 0 b (AmplitudeTwo.angle d b) := by
  let q := circularPressureSecondLeadingShape d k k₂ σ σ₂
  have hq : q.VanishesBelow 1 := by
    intro i
    constructor <;> intro e he <;>
      have he₀ : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by omega) <;> subst e <;>
      fin_cases i <;> simp [← constantCoeff_eq, q, circularPressureSecondLeadingShape, uPoly, vPoly]
  have hu : (q.partial 0 0).coeff 0 = circularModalEllipseFactor k k₂ := by
    change constantCoeff (q.partial 0 0) = circularModalEllipseFactor k k₂
    simp [q, circularPressureSecondLeadingShape, ellipseA, circularModalEllipseFactor,
      DiskJetData.partial, pderiv_X, uPoly, vPoly]
  have hv : (q.partial 1 0).coeff 0 = 0 := by
    change constantCoeff (q.partial 1 0) = 0
    simp [q, circularPressureSecondLeadingShape, DiskJetData.partial, pderiv_X, uPoly, vPoly]
  obtain ⟨hZ, hX, b, hY⟩ := circularSecondAmplitudeShapeStep_unique_mod_binormal (n := 1) (by decide)
    q s (circularPressureSecondParticularQuadraticStep c d k k₂ σ σ₂) d k k₂ σ σ₂
    pitch (rhsU c) (rhsV c) (firstMetric c) (firstT c) hq hu hv h
    (circularPressureSecondParticularQuadraticStep_compatible c d k k₂ σ σ₂)
  refine ⟨b, ?_⟩
  rw [circularSecondAmplitudeShapeStep_apply_eq_add_free (j := 0) q s
    (circularPressureSecondParticularQuadraticStep c d k k₂ σ σ₂) d b hZ hX hY]
  rw [show q = circularPressureSecondLeadingShape d k k₂ σ σ₂ from rfl,
    circularPressureSecondParticularQuadraticStep_apply]

private def modalCubicPolynomial (a b c z : SecondShapeJet) : DiskPolynomial SecondShapeJet :=
  C a*uPoly^3+C b*uPoly^2*vPoly+C c*uPoly*vPoly^2+C z*vPoly^3

private theorem modalCubicPolynomial_homogeneous (a b c z : SecondShapeJet) :
    (modalCubicPolynomial a b c z).IsHomogeneous 3 := by
  have hu : (uPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  exact ((((hu.pow 3).C_mul a).add (((hu.pow 2).C_mul b).mul hv)).add
    ((hu.C_mul c).mul (hv.pow 2))).add ((hv.pow 3).C_mul z)

/-- The quadratic modal base with the free coefficient determined by the `v` curl. -/
def circularPressureSecondSolvedQuadraticShape (c d k k₂ σ σ₂ : ℂ) : DiskJetData SecondShapeJet :=
  let h := circularPressureSecondAmplitudeBinormal c d k k₂ σ σ₂
  circularPressureSecondAmplitudeShape c d k k₂ σ σ₂ + freeBinormalData 0 h (AmplitudeTwo.angle d h)

/-- The exact particular cubic transverse step after the quadratic binormal elimination. -/
def circularPressureSecondParticularCubicStep (c t d k k₂ σ σ₂ : ℂ) :
    HomogeneousShapeStep SecondShapeJet 3 := by
  let z := modalCubicPolynomial (shapeZ30 c t d k k₂ σ σ₂) (shapeZ21 c t d k k₂ σ σ₂)
    (shapeZ12 c t d k k₂ σ σ₂) (shapeZ03 c t d k k₂ σ σ₂)
  let x := modalCubicPolynomial (shapeX30 c t d k k₂ σ σ₂) (shapeX21 c t d k k₂ σ σ₂)
    (shapeX12 c t d k k₂ σ σ₂) (shapeX03 c t d k k₂ σ σ₂)
  let y := modalCubicPolynomial 0 (shapeYpart21 c t d k k₂ σ σ₂) (shapeYpart12 c t d k k₂ σ σ₂)
    (shapeYpart03 c t d k k₂ σ σ₂)
  exact ⟨z, x, y, modalCubicPolynomial_homogeneous .., modalCubicPolynomial_homogeneous ..,
    modalCubicPolynomial_homogeneous ..⟩

private theorem diskAmplitudeAngle_C_mul_u2v (d : ℂ) (a : SecondShapeJet) :
    diskAmplitudeAngle d (C a*uPoly^2*vPoly) = C (AmplitudeTwo.angle d a)*uPoly^2*vPoly := by
  simpa using diskAmplitudeAngle_C_mul_powers d a 2 1

private theorem diskAmplitudeAngle_C_mul_uv2 (d : ℂ) (a : SecondShapeJet) :
    diskAmplitudeAngle d (C a*uPoly*vPoly^2) = C (AmplitudeTwo.angle d a)*uPoly*vPoly^2 := by
  simpa using diskAmplitudeAngle_C_mul_powers d a 1 2

theorem circularPressureSecondParticularCubicStep_apply (c t d k k₂ σ σ₂ : ℂ) :
    (circularPressureSecondParticularCubicStep c t d k k₂ σ σ₂).apply
      (circularPressureSecondSolvedQuadraticShape c d k k₂ σ σ₂) (diskAmplitudeAngle d) =
      circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ := by
  unfold circularPressureSecondAmplitudeCubicShape
  rw [shapeH20_eq_binormal]
  apply congrArg₂ DiskJetData.mk
  · funext i
    fin_cases i <;>
      simp [HomogeneousShapeStep.apply, singleShapeTerm, circularPressureSecondParticularCubicStep,
        modalCubicPolynomial, circularPressureSecondSolvedQuadraticShape, addedCubicShape, add_assoc]
  · funext i
    fin_cases i <;>
      simp [HomogeneousShapeStep.apply, singleShapeTerm, circularPressureSecondParticularCubicStep,
        modalCubicPolynomial, circularPressureSecondSolvedQuadraticShape, addedCubicShape,
        diskAmplitudeAngle_add, diskAmplitudeAngle_C_mul_u2v, diskAmplitudeAngle_C_mul_uv2, diskAmplitudeAngle_C_mul_u_pow,
        diskAmplitudeAngle_C_mul_v_pow, add_assoc]

/-- The normalized cubic step equations on the shape with its quadratic binormal
coefficient already determined. -/
def circularPressureSecondCubicStepCompatible (c t d k k₂ σ σ₂ : ℂ)
    (s : HomogeneousShapeStep SecondShapeJet 3) : Prop :=
  s.Compatible (circularPressureSecondSolvedQuadraticShape c d k k₂ σ σ₂) (diskAmplitudeAngle d)
    1 (circularModalCurvature k k₂) (circularModalTorsion d k σ σ₂)
    (cubicPitch c) (rhsU c) (rhsV c) (cubicMetric c t) (firstT c)

theorem circularPressureSecondParticularCubicStep_compatible (c t d k k₂ σ σ₂ : ℂ)
    (hE₁ : -(252*c*d*σ+168*c*k-126*d^2*k+129*d*σ+158*k)/21 = 0)
    (hE₂ : circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0) :
    circularPressureSecondCubicStepCompatible c t d k k₂ σ σ₂
      (circularPressureSecondParticularCubicStep c t d k k₂ σ σ₂) := by
  unfold circularPressureSecondCubicStepCompatible HomogeneousShapeStep.Compatible
  dsimp only []
  rw [circularPressureSecondParticularCubicStep_apply]
  exact ⟨(circularPressureSecondAmplitudeCubicShape_covariant c t d k k₂ σ σ₂ hE₁ hE₂).1,
    (circularPressureSecondAmplitudeCubicShape_covariant c t d k k₂ σ σ₂ hE₁ hE₂).2,
    (circularPressureSecondAmplitudeCubicShape_metricJacobian c t d k k₂ σ σ₂).1,
    (circularPressureSecondAmplitudeCubicShape_metricJacobian c t d k k₂ σ σ₂).2⟩

/-- Any compatible cubic step on the solved quadratic shape agrees with the
particular cubic shape up to the free pure cubic binormal term. -/
theorem circularPressureSecondCubicStep_identification (c t d k k₂ σ σ₂ : ℂ)
    (hE₁ : -(252*c*d*σ+168*c*k-126*d^2*k+129*d*σ+158*k)/21 = 0)
    (hE₂ : circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0)
    (s : HomogeneousShapeStep SecondShapeJet 3)
    (h : circularPressureSecondCubicStepCompatible c t d k k₂ σ σ₂ s) :
    ∃ b : SecondShapeJet,
      s.apply (circularPressureSecondSolvedQuadraticShape c d k k₂ σ σ₂) (diskAmplitudeAngle d) =
        circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ + freeBinormalData 1 b (AmplitudeTwo.angle d b) := by
  let b₂ := circularPressureSecondAmplitudeBinormal c d k k₂ σ σ₂
  let q₂ := circularPressureSecondAmplitudeShape c d k k₂ σ σ₂
  let q := circularPressureSecondSolvedQuadraticShape c d k k₂ σ σ₂
  have hq' : q = q₂ + freeBinormalData 0 b₂ (AmplitudeTwo.angle d b₂) := rfl
  have hfree := freeBinormalData_order 0 b₂ (AmplitudeTwo.angle d b₂)
  have hq : q.VanishesBelow 1 := by
    rw [hq']
    exact (secondAmplitudeShape_order c d k k₂ σ σ₂).add (hfree.mono (by decide))
  have hu : (q.partial 0 0).coeff 0 = circularModalEllipseFactor k k₂ := by
    rw [hq', DiskJetData.partial_axis_add hfree]
    change constantCoeff (q₂.partial 0 0) = circularModalEllipseFactor k k₂
    simp [q₂, circularPressureSecondAmplitudeShape, circularModalEllipseFactor, DiskJetData.partial,
      pderiv_X, uPoly, vPoly]
  have hv : (q.partial 1 0).coeff 0 = 0 := by
    rw [hq', DiskJetData.partial_axis_add hfree]
    change constantCoeff (q₂.partial 1 0) = 0
    simp [q₂, circularPressureSecondAmplitudeShape, DiskJetData.partial, pderiv_X, uPoly, vPoly]
  obtain ⟨hZ, hX, b, hY⟩ := circularSecondAmplitudeShapeStep_unique_mod_binormal (n := 2) (by decide)
    q s (circularPressureSecondParticularCubicStep c t d k k₂ σ σ₂) d k k₂ σ σ₂
    (cubicPitch c) (rhsU c) (rhsV c) (cubicMetric c t) (firstT c) hq hu hv h
    (circularPressureSecondParticularCubicStep_compatible c t d k k₂ σ σ₂ hE₁ hE₂)
  refine ⟨b, ?_⟩
  rw [circularSecondAmplitudeShapeStep_apply_eq_add_free (j := 1) q s
    (circularPressureSecondParticularCubicStep c t d k k₂ σ σ₂) d b hZ hX hY]
  rw [show q = circularPressureSecondSolvedQuadraticShape c d k k₂ σ σ₂ from rfl,
    circularPressureSecondParticularCubicStep_apply]


/-- The retained raw equations needed for the quadratic shape and its curl,
with the metric, flux and covariant targets at their corresponding transverse orders. -/
def circularPressureSecondActualQuadraticRows (c d k k₂ σ σ₂ : ℂ) (q : DiskJetData SecondShapeJet) : Prop :=
  let κ := curvature k k₂
  let τ := torsion d k σ σ₂
  homogeneousComponent 1 (q.rawCovariant 1 κ τ pitch (rhsU c) 0) = 0 ∧
    homogeneousComponent 1 (q.rawCovariant 1 κ τ pitch (rhsV c) 1) = 0 ∧
    homogeneousComponent 2 (q.rawMetric 1 κ τ pitch (firstMetric c)) = 0 ∧
    homogeneousComponent 1 (q.rawJacobian 1 κ τ (firstT c)) = 0 ∧
    homogeneousComponent 2 (q.rawCovariant 1 κ τ pitch (rhsU c) 0) = 0 ∧
    homogeneousComponent 2 (q.rawCovariant 1 κ τ pitch (rhsV c) 1) = 0

/-- The retained raw equations needed for the cubic step and its compensated curl. -/
def circularPressureSecondActualCubicRowsWithMetric (c d k k₂ σ σ₂ : ℂ)
    (metric : DiskPolynomial SecondShapeJet) (q : DiskJetData SecondShapeJet) : Prop :=
  let κ := curvature k k₂
  let τ := torsion d k σ σ₂
  let w := cubicPitch c
  homogeneousComponent 2 (q.rawCovariant 1 κ τ w (rhsU c) 0) = 0 ∧
    homogeneousComponent 2 (q.rawCovariant 1 κ τ w (rhsV c) 1) = 0 ∧
    homogeneousComponent 3 (q.rawMetric 1 κ τ w metric) = 0 ∧
    homogeneousComponent 2 (q.rawJacobian 1 κ τ (firstT c)) = 0 ∧
    homogeneousComponent 3 (q.rawCovariant 1 κ τ w (rhsU c) 0) = 0 ∧
    homogeneousComponent 3 (q.rawCovariant 1 κ τ w (rhsV c) 1) = 0

abbrev circularPressureSecondActualCubicRows (c t d k k₂ σ σ₂ : ℂ) (q : DiskJetData SecondShapeJet) :=
  circularPressureSecondActualCubicRowsWithMetric c d k k₂ σ σ₂ (cubicMetric c t) q

abbrev circularPressureSecondActualCubicStrengthRows (c t d k k₂ σ σ₂ : ℂ)
    (z : Fin 4 → ℂ) (q : DiskJetData SecondShapeJet) :=
  circularPressureSecondActualCubicRowsWithMetric c d k k₂ σ σ₂
    (cubicMetric c t - 2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z)) q

private theorem circularPressureSecondShape_of_rawTriangle (c t d k k₂ σ σ₂ : ℂ)
    (q : DiskJetData SecondShapeJet)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂)
    (hQuad : circularPressureSecondActualQuadraticRows c d k k₂ σ σ₂ q)
    (hA₂' : homogeneousComponent 2 (q.rawCovariant 1 (curvature k k₂)
      (torsion d k σ σ₂) (cubicPitch c) (rhsU c) 0) = 0)
    (hC₂' : homogeneousComponent 2 (q.rawCovariant 1 (curvature k k₂)
      (torsion d k σ σ₂) (cubicPitch c) (rhsV c) 1) = 0)
    (hS₃ : homogeneousComponent 3 (q.rawMetric 1 (curvature k k₂)
      (torsion d k σ σ₂) (cubicPitch c) (cubicMetric c t)) = 0)
    (hJ₂ : homogeneousComponent 2 (q.rawJacobian 1 (curvature k k₂)
      (torsion d k σ σ₂) (firstT c)) = 0) :
    circularPressureSecondLinearModalRows c t d k σ 0 = 0 ∧
      circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 ∧
      ∃ (b : SecondShapeJet) (r : DiskJetData SecondShapeJet), r.VanishesBelow 4 ∧
        q = (circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ +
          freeBinormalData 1 b (AmplitudeTwo.angle d b)) + r := by
  unfold circularPressureSecondActualQuadraticRows at hQuad
  dsimp only [] at hQuad
  obtain ⟨hA₁, hC₁, hS₂, hJ₁, hA₂, hC₂⟩ := hQuad
  let s₂ := modalHomogeneousShapeStep 2 q
  let a₂ := circularPressureSecondLeadingShape d k k₂ σ σ₂
  let p₂ := circularPressureSecondAmplitudeShape c d k k₂ σ σ₂
  obtain ⟨r₂, hr₂, hq₂⟩ := modalShape_exists_step_and_higher 1 d q hModal
  have hCompat₂ := modalHomogeneousShapeStep_compatible_of_raw 1 d q 1 (curvature k k₂)
    (torsion d k σ σ₂) pitch (rhsU c) (rhsV c) (firstMetric c) (firstT c)
    hModal hA₁ hC₁ hS₂ hJ₁
  rw [hLeading] at hCompat₂ hq₂
  obtain ⟨b₂, hStep₂⟩ := circularPressureSecondQuadraticStep_identification c d k k₂ σ σ₂ s₂ hCompat₂
  change s₂.apply a₂ (diskAmplitudeAngle d) = p₂ + freeBinormalData 0 b₂ (AmplitudeTwo.angle d b₂) at hStep₂
  have hq₂' : q = (p₂+freeBinormalData 0 b₂ (AmplitudeTwo.angle d b₂))+r₂ :=
    hq₂.trans (congrArg (·+r₂) hStep₂)
  have hRaw₂ : circularPressureSecondRawQuadraticRows c d k k₂ σ σ₂ b₂ r₂ := by
    unfold circularPressureSecondRawQuadraticRows
    dsimp only []
    rw [← hq₂']
    exact ⟨hA₂, hC₂⟩
  obtain ⟨hBinormal, hE₁, hE₂⟩ := circularPressureSecondQuadraticClosure_of_raw c d k k₂ σ σ₂ b₂ r₂ hr₂ hRaw₂
  have hSolved : modalShapeTruncate 2 q = circularPressureSecondSolvedQuadraticShape c d k k₂ σ σ₂ := by
    rw [← modalShapeTruncate_succ_eq_apply 1 d q hModal, hLeading, hStep₂, hBinormal] <;> rfl
  let s₃ := modalHomogeneousShapeStep 3 q
  let a₃ := circularPressureSecondSolvedQuadraticShape c d k k₂ σ σ₂
  let p₃ := circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂
  obtain ⟨r₃, hr₃, hq₃⟩ := modalShape_exists_step_and_higher 2 d q hModal
  have hCompat₃ := modalHomogeneousShapeStep_compatible_of_raw 2 d q 1 (curvature k k₂)
    (torsion d k σ σ₂) (cubicPitch c) (rhsU c) (rhsV c) (cubicMetric c t) (firstT c)
    hModal hA₂' hC₂' hS₃ hJ₂
  rw [hSolved] at hCompat₃ hq₃
  obtain ⟨b₃, hStep₃⟩ := circularPressureSecondCubicStep_identification c t d k k₂ σ σ₂ hE₁ hE₂ s₃ hCompat₃
  change s₃.apply a₃ (diskAmplitudeAngle d) = p₃ + freeBinormalData 1 b₃ (AmplitudeTwo.angle d b₃) at hStep₃
  have hq₃' : q = (p₃+freeBinormalData 1 b₃ (AmplitudeTwo.angle d b₃))+r₃ :=
    hq₃.trans (congrArg (·+r₃) hStep₃)
  exact ⟨hE₁,hE₂,b₃,r₃,hr₃,hq₃'⟩

/-- Actual normalized modal polynomial data with the retained raw rows force
all three compensated doubled rows. -/
theorem circularPressureSecondModalClosure_of_actualRawRows (c t d k k₂ σ σ₂ : ℂ)
    (q : DiskJetData SecondShapeJet)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂)
    (hQuad : circularPressureSecondActualQuadraticRows c d k k₂ σ σ₂ q)
    (hCubic : circularPressureSecondActualCubicRows c t d k k₂ σ σ₂ q) :
    (∀ j, circularPressureSecondLinearModalRows c t d k σ j = 0) ∧
      circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ = 0 ∧
      ∃ r : DiskJetData SecondShapeJet, r.VanishesBelow 4 ∧
        q = (circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ +
          freeBinormalData 1 (circularPressureSecondCubicBinormal c t d k k₂ σ σ₂)
            (AmplitudeTwo.angle d (circularPressureSecondCubicBinormal c t d k k₂ σ σ₂))) + r := by
  obtain ⟨hA₂, hC₂, hS₃, hJ₂, hA₃, hC₃⟩ := hCubic
  obtain ⟨hE₁,hE₂,b₃,r₃,hr₃,hq₃'⟩ :=
    circularPressureSecondShape_of_rawTriangle c t d k k₂ σ σ₂ q hModal hLeading hQuad hA₂ hC₂ hS₃ hJ₂
  have hRaw₃ : circularPressureSecondRawCubicRows c t d k k₂ σ σ₂ b₃ r₃ := by
    unfold circularPressureSecondRawCubicRows
    dsimp only []
    rw [← hq₃']
    exact ⟨hA₃, hC₃⟩
  obtain ⟨hEd₁, hEa₁, hEd₂, hEa₂, hB₃⟩ := circularPressureSecondCubicClosure_of_raw c t d k k₂ σ σ₂ b₃ r₃ hr₃ hRaw₃
  have hShape : q = (circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂+
    freeBinormalData 1 (circularPressureSecondCubicBinormal c t d k k₂ σ σ₂)
      (AmplitudeTwo.angle d (circularPressureSecondCubicBinormal c t d k k₂ σ σ₂)))+r₃ := by
    rw [← hB₃]
    exact hq₃'
  refine ⟨?_, hE₂, hEd₂, hEa₂, r₃, hr₃, hShape⟩
  intro j
  fin_cases j
  · exact hE₁
  · exact hEd₁
  · exact hEa₁

private theorem circularPressureSecondLeading_map (d k k₂ σ σ₂ : ℂ) :
    (circularPressureSecondLeadingShape d k k₂ σ σ₂).map AmplitudeTwo.constantHom =
      (⟨![uPoly,vPoly,0],0⟩ : DiskJetData ℂ) := by
  apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
    simp [circularPressureSecondLeadingShape,circularModalEllipseFactor,
      circularModalCurvature,AmplitudeTwo.angle,uPoly,vPoly]

set_option maxHeartbeats 650000 in
private theorem circularPressureSecondModalStrengthFreeShape (c t d k k₂ σ σ₂ : ℂ) (z : Fin 4 → ℂ)
    (q : DiskJetData SecondShapeJet)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂)
    (hQuad : circularPressureSecondActualQuadraticRows c d k k₂ σ σ₂ q)
    (hCubic : circularPressureSecondActualCubicStrengthRows c t d k k₂ σ σ₂ z q) :
    circularPressureSecondLinearModalRows c t d k σ 0 = 0 ∧
      circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 ∧
      ∃ b : SecondShapeJet,
        let cv := curvature k k₂
        let w := AmplitudeTwo.scalar (1/3 : ℂ)
        let U := 3*(cv*AmplitudeTwo.angle d b+(2*ellipseB k σ σ₂*w-AmplitudeTwo.angle d cv)*b)
        secondCubicCurl c t d k k₂ σ σ₂ + (C U*uPoly^2-C (6*cv*w*b)*uPoly*vPoly) +
          AmplitudeTwo.insertQuadraticDisk (strengthResponseCurl (2*d) z) = 0 := by
  let r := modalStrengthCorrection d z
  let q₀ : DiskJetData SecondShapeJet :=
    ⟨fun i => q.shape i-r.shape i,fun i => q.toroidal i-r.toroidal i⟩
  have hq : q = q₀+r := by
    apply congrArg₂ DiskJetData.mk <;> funext i <;> exact (sub_add_cancel _ _).symm
  have hr := modalStrengthCorrection_order d z
  change r.VanishesBelow 3 at hr
  have hLead₀ : modalShapeTruncate 1 q₀ = circularPressureSecondLeadingShape d k k₂ σ σ₂ := by
    rw [← hLeading,hq]
    apply congrArg₂ DiskJetData.mk <;> funext i <;> apply MvPolynomial.ext <;> intro j
    · if hj : j.degree ≤ 1 then
        simp [coeff_truncate,hj,(hr i).1 j (by omega : j.degree < 3)]
      else simp [coeff_truncate,hj]
    · if hj : j.degree ≤ 1 then
        simp [coeff_truncate,hj,(hr i).2 j (by omega : j.degree < 3)]
      else simp [coeff_truncate,hj]
  have hModal₀ (i : Fin 3) : q₀.toroidal i = diskAmplitudeAngle d (q₀.shape i) := by
    have h := hModal i
    rw [hq] at h
    change q₀.toroidal i+r.toroidal i = diskAmplitudeAngle d (q₀.shape i+r.shape i) at h
    rw [diskAmplitudeAngle_add,← modalStrengthCorrection_toroidal d z i] at h
    exact add_right_cancel h
  obtain ⟨high,hHigh,hq₀⟩ := modalShape_exists_higherRemainder 1 q₀
  rw [hLead₀] at hq₀
  have hOrder : q₀.VanishesBelow 1 := by
    rw [hq₀]
    apply DiskJetData.VanishesBelow.add _ (hHigh.mono (by decide))
    intro i
    constructor <;> intro j hj <;>
      have hz : j = 0 := (Finsupp.degree_eq_zero_iff j).mp (by omega) <;> subst j <;>
      fin_cases i <;> simp [circularPressureSecondLeadingShape,← constantCoeff_eq,uPoly,vPoly]
  have hBase : ∃ high' : DiskJetData ℂ, high'.VanishesBelow 2 ∧
      q₀.map AmplitudeTwo.constantHom = ⟨![uPoly,vPoly,0],0⟩+high' := by
    refine ⟨high.map AmplitudeTwo.constantHom,?_,?_⟩
    · intro i
      constructor <;> intro j hj <;> simp [DiskJetData.map,coeff_map,(hHigh i).1 j hj,(hHigh i).2 j hj]
    · rw [hq₀,DiskJetData.map_add,circularPressureSecondLeading_map]
  let κ := curvature k k₂
  let τ := torsion d k σ σ₂
  have hCov (p rhs : DiskPolynomial SecondShapeJet) (i : Fin 2) (n : ℕ) (hn : n ≤ 2) :
      homogeneousComponent n (q.rawCovariant 1 κ τ p rhs i) =
        homogeneousComponent n (q₀.rawCovariant 1 κ τ p rhs i) := by
    rw [hq]
    exact modalStrengthCorrection_covariant q₀ hOrder κ τ p rhs d z i hn
  have hJac (n : ℕ) (hn : 0 < n) (hn₂ : n ≤ 2) :
      homogeneousComponent n (q.rawJacobian 1 κ τ (firstT c)) =
        homogeneousComponent n (q₀.rawJacobian 1 κ τ (firstT c)) := by
    rw [hq]
    exact modalStrengthCorrection_jacobian q₀ hOrder κ τ (firstT c) d z hBase hn hn₂
  have hMetric₃ := modalStrengthCorrection_metric q₀ hOrder κ τ rfl (cubicPitch c)
    (cubicMetric c t) d z (n := 3) (by decide) (by decide)
  have hMetric₂ : homogeneousComponent 2 (q.rawMetric 1 κ τ pitch (firstMetric c)) =
      homogeneousComponent 2 (q₀.rawMetric 1 κ τ pitch (firstMetric c)) := by
    obtain ⟨hrZ,hrZφ⟩ := modalStrengthCorrection_tangent_zero d z
    change r.shape 2 = 0 at hrZ
    change r.toroidal 2 = 0 at hrZφ
    rw [hq, DiskJetData.rawMetric_update (by decide) hOrder (hr.mono (by decide : 2 ≤ 3))
      hrZ hrZφ]
    rw [(hr 0).1.homogeneousComponent_eq_zero (by decide : 2 < 3),mul_zero,sub_zero]
  obtain ⟨hA₁,hC₁,hS₂,hJ₁,hA₂,hC₂⟩ := hQuad
  have hQuad₀ : circularPressureSecondActualQuadraticRows c d k k₂ σ σ₂ q₀ :=
    ⟨(hCov pitch (rhsU c) 0 1 (by decide)).symm.trans hA₁,
     (hCov pitch (rhsV c) 1 1 (by decide)).symm.trans hC₁,hMetric₂.symm.trans hS₂,
     (hJac 1 (by decide) (by decide)).symm.trans hJ₁,
     (hCov pitch (rhsU c) 0 2 (by decide)).symm.trans hA₂,
     (hCov pitch (rhsV c) 1 2 (by decide)).symm.trans hC₂⟩
  obtain ⟨hA₂',hC₂',hS₃,hJ₂,hA₃,hC₃⟩ := hCubic
  rw [hq] at hS₃
  obtain ⟨hE₁,hE₂,b,rest,hRest,hShape⟩ :=
    circularPressureSecondShape_of_rawTriangle c t d k k₂ σ σ₂ q₀ hModal₀ hLead₀ hQuad₀
      ((hCov (cubicPitch c) (rhsU c) 0 2 (by decide)).symm.trans hA₂')
      ((hCov (cubicPitch c) (rhsV c) 1 2 (by decide)).symm.trans hC₂')
      (hMetric₃.symm.trans hS₃) ((hJac 2 (by decide) (by decide)).symm.trans hJ₂)
  have hp : ((cubicPitch c).coeff 0).constant = 1/3 := by
    change (constantCoeff (cubicPitch c)).constant = _
    simp [cubicPitch,pitch,uPoly,vPoly]
  have hc : q.curlRow 3 1 κ τ (cubicPitch c) (rhsU c) (rhsV c) = 0 := by
    unfold DiskJetData.curlRow
    rw [hA₃,hC₃]
    simp [transverseCurl]
  have hCurl := modalStrengthCorrection_curl q₀ κ τ (cubicPitch c) (rhsU c) (rhsV c) d z rfl rfl hp hBase
  have hc₀ := hCurl.symm.trans ((congrArg (fun s : DiskJetData SecondShapeJet =>
    s.curlRow 3 1 κ τ (cubicPitch c) (rhsU c) (rhsV c)) hq).symm.trans hc)
  have hFree := (congrArg (fun s : DiskJetData SecondShapeJet =>
    s.curlRow 3 1 κ τ (cubicPitch c) (rhsU c) (rhsV c)) hShape).trans
      (circularPressureSecondCubicFreeCurl c t d k k₂ σ σ₂ b rest hRest)
  exact ⟨hE₁,hE₂,b,
    (congrArg (·+AmplitudeTwo.insertQuadraticDisk (strengthResponseCurl (2*d) z)) hFree).symm.trans hc₀⟩

/-- The cubic-strength perturbation enters precisely the doubled differential
and algebraic compatibility rows of an actual normalized modal jet. -/
theorem circularPressureSecondModalStrengthRows (c t d k k₂ σ σ₂ : ℂ) (z : Fin 4 → ℂ)
    (q : DiskJetData SecondShapeJet)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂)
    (hQuad : circularPressureSecondActualQuadraticRows c d k k₂ σ σ₂ q)
    (hCubic : circularPressureSecondActualCubicStrengthRows c t d k k₂ σ σ₂ z q) :
    circularPressureSecondLinearModalRows c t d k σ 0 = 0 ∧
      circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ +
        stagedCubicStrengthResponse (2*d) z 1 = 0 ∧
      circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ +
        stagedCubicStrengthResponse (2*d) z 2 = 0 := by
  obtain ⟨hE₁,hE₂,b,hSum⟩ :=
    circularPressureSecondModalStrengthFreeShape c t d k k₂ σ σ₂ z q hModal hLeading hQuad hCubic
  exact ⟨hE₁,hE₂,cubicStrength_compensatedCurl_of_polynomial d k k₂ σ (σ₂+k*σ) b
    (secondCubicCurl c t d k k₂ σ σ₂) z (pressureSecondCubicCurl_mixed_constant c t d k k₂ σ σ₂) hSum⟩

/-- Recover the free binormal term and the entire doubled-amplitude
quadratic curl from the two compensated conditions. -/
theorem circularPressureSecondCubicStrength_curl_suffices (c t d k k₂ σ σ₂ : ℂ) (z : Fin 4 → ℂ)
    (hEd : circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ +
      stagedCubicStrengthResponse (2*d) z 1 = 0)
    (hEa : circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ +
      stagedCubicStrengthResponse (2*d) z 2 = 0) :
    ∃ h : SecondShapeJet,
      let cv := curvature k k₂
      let w := AmplitudeTwo.scalar (1/3 : ℂ)
      let b := ellipseB k σ σ₂
      let U := 3*(cv*AmplitudeTwo.angle d h+(2*b*w-AmplitudeTwo.angle d cv)*h)
      let F := secondCubicCurl c t d k k₂ σ σ₂
      h.constant = 0 ∧
        h.linear = ((eval ![1,1] F).linear-(eval ![1,0] F).linear-(eval ![0,1] F).linear)/2 ∧
        AmplitudeTwo.projectQuadraticDisk
          (F+(C U*uPoly^2-C (6*cv*w*h)*uPoly*vPoly)+
            AmplitudeTwo.insertQuadraticDisk (strengthResponseCurl (2*d) z)) = 0 := by
  let F := secondCubicCurl c t d k k₂ σ σ₂
  obtain ⟨h,h₀,h₁,hU,hV,hUV⟩ :=
    cubicStrength_curlQuadratic_suffices d k k₂ σ (σ₂+k*σ) (eval ![1,0] F)
      (eval ![0,1] F) (eval ![1,1] F) z hEd hEa
  let cv := curvature k k₂
  let w := AmplitudeTwo.scalar (1/3 : ℂ)
  let b := ellipseB k σ σ₂
  let U := 3*(cv*AmplitudeTwo.angle d h+(2*b*w-AmplitudeTwo.angle d cv)*h)
  let G := strengthResponseCurl (2*d) z
  let X := F+(C U*uPoly^2-C (6*cv*w*h)*uPoly*vPoly)+AmplitudeTwo.insertQuadraticDisk G
  have hF : F.IsHomogeneous 2 := by
    simp only [F,secondCubicCurl,DiskJetData.curlRow,transverseCurl,← homogeneousComponent_pderiv,← map_sub]
    apply homogeneousComponent_isHomogeneous
  have hG : G.IsHomogeneous 2 := homogeneousComponent_isHomogeneous _ _
  have hI : (AmplitudeTwo.insertQuadraticDisk G).IsHomogeneous 2 := by
    have hi := homogeneousComponent_isHomogeneous 2 (AmplitudeTwo.insertQuadraticDisk G)
    rwa [AmplitudeTwo.homogeneousComponent_insertQuadraticDisk,homogeneousComponent_eq_self hG] at hi
  have hu : (uPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hX : X.IsHomogeneous 2 := (hF.add (((hu.pow 2).C_mul _).sub ((hu.C_mul _).mul hv))).add hI
  have hVec (a b : ℂ) : AmplitudeTwo.scalar ∘ (![a,b] : Fin 2 → ℂ) =
      ![AmplitudeTwo.scalar a,AmplitudeTwo.scalar b] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨h,h₀,h₁,quadratic_zero_by_values (AmplitudeTwo.projectQuadraticDisk_homogeneous hX)
    ?_ ?_ ?_⟩
  all_goals
    rw [AmplitudeTwo.eval_projectQuadraticDisk]
    simp only [map_add,map_sub,map_mul,map_pow,eval_C,AmplitudeTwo.eval_insertQuadraticDisk,
      uPoly,vPoly,eval_X,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    simp only [hVec,map_zero,map_one,one_pow,zero_pow (by decide : 2 ≠ 0),
      mul_zero,mul_one,add_zero,sub_zero]
  · exact hU
  · exact hV
  · exact hUV


theorem circularPressureSecondModalSixRows_of_actualRawRows (c t d k k₂ σ σ₂ : ℂ)
    (q : DiskJetData SecondShapeJet)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂)
    (hQuad : circularPressureSecondActualQuadraticRows c d k k₂ σ σ₂ q)
    (hCubic : circularPressureSecondActualCubicRows c t d k k₂ σ σ₂ q) :
    (∀ j, circularPressureSecondLinearModalRows c t d k σ j = 0) ∧
      circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ = 0 := by
  obtain ⟨h₁, h₂, hd, ha, _⟩ := circularPressureSecondModalClosure_of_actualRawRows c t d k k₂ σ σ₂ q hModal hLeading hQuad hCubic
  exact ⟨h₁, h₂, hd, ha⟩

theorem circularPressureSecondModalObstructions_of_actualRawRows (c t d k k₂ σ σ₂ : ℂ)
    (q : DiskJetData SecondShapeJet)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂)
    (hQuad : circularPressureSecondActualQuadraticRows c d k k₂ σ σ₂ q)
    (hCubic : circularPressureSecondActualCubicRows c t d k k₂ σ σ₂ q) :
    circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ = 0 :=
  (circularPressureSecondModalSixRows_of_actualRawRows c t d k k₂ σ σ₂ q hModal hLeading hQuad hCubic).2


/-- The normalized pitch profile through quadratic transverse order. -/
abbrev circularPressureModalPitch (c : ℂ) : DiskPolynomial SecondShapeJet := cubicPitch c

/-- The normalized flux-Jacobian right-hand side through quadratic transverse order. -/
abbrev circularPressureModalJacobian (c : ℂ) : DiskPolynomial SecondShapeJet := firstT c

/-- The normalized `u` covariant right-hand side for the retained modal rows. -/
abbrev circularPressureModalCovariantU (c : ℂ) : DiskPolynomial SecondShapeJet := rhsU c

/-- The normalized `v` covariant right-hand side for the retained modal rows. -/
abbrev circularPressureModalCovariantV (c : ℂ) : DiskPolynomial SecondShapeJet := rhsV c

/-- The normalized metric right-hand side through cubic transverse order. -/
abbrev circularPressureModalMetric (c t : ℂ) : DiskPolynomial SecondShapeJet := cubicMetric c t

/-- The full normalized circular covariant, metric and flux-Jacobian jets
needed for the two successive transverse steps of the doubled-amplitude model. -/
def circularPressureSecondActualRetainedRows (c t d k k₂ σ σ₂ : ℂ) (q : DiskJetData SecondShapeJet) : Prop :=
  let κ := circularModalCurvature k k₂
  let τ := circularModalTorsion d k σ σ₂
  let w := circularPressureModalPitch c
  JetEq 3 (q.rawCovariant 1 κ τ w (circularPressureModalCovariantU c) 0) 0 ∧
    JetEq 3 (q.rawCovariant 1 κ τ w (circularPressureModalCovariantV c) 1) 0 ∧
    JetEq 3 (q.rawMetric 1 κ τ w (circularPressureModalMetric c t)) 0 ∧
    JetEq 2 (q.rawJacobian 1 κ τ (circularPressureModalJacobian c)) 0

private theorem modalHomogeneous_zero {m n : ℕ} {p : DiskPolynomial SecondShapeJet}
    (h : JetEq m p 0) (hn : n ≤ m) : homogeneousComponent n p = 0 := by
  simpa using modalJetEq_homogeneous_eq_of_le h hn

private theorem circularPressureSecondRawRows_of_retainedMetric (c t d k k₂ σ σ₂ : ℂ)
    (q : DiskJetData SecondShapeJet)
    (Δ : DiskPolynomial SecondShapeJet) (hΔ : VanishesBelow 3 Δ)
    (hRawA : JetEq 3 (q.rawCovariant 1 (curvature k k₂) (torsion d k σ σ₂)
      (cubicPitch c) (rhsU c) 0) 0)
    (hRawC : JetEq 3 (q.rawCovariant 1 (curvature k k₂) (torsion d k σ σ₂)
      (cubicPitch c) (rhsV c) 1) 0)
    (hRawS : JetEq 3 (q.rawMetric 1 (curvature k k₂) (torsion d k σ σ₂)
      (cubicPitch c) (cubicMetric c t+Δ)) 0)
    (hRawJ : JetEq 2 (q.rawJacobian 1 (curvature k k₂) (torsion d k σ σ₂) (firstT c)) 0) :
    circularPressureSecondActualQuadraticRows c d k k₂ σ σ₂ q ∧
      circularPressureSecondActualCubicRowsWithMetric c d k k₂ σ σ₂ (cubicMetric c t+Δ) q := by
  let P : DiskPolynomial SecondShapeJet :=
    C (AmplitudeTwo.scalar (-(5292*c^2+8127*c+5513)/2646))*(uPoly^2+vPoly^2)
  let b30 := (7056*c^2+61992*c-1764*t+54373)/5292
  let S : DiskPolynomial SecondShapeJet := C (AmplitudeTwo.scalar (67/6+6*c-2*b30))*uPoly^3 +
    C (AmplitudeTwo.scalar (91/6-6*c-2*t))*uPoly*vPoly^2
  let κ := curvature k k₂
  let τ := torsion d k σ σ₂
  have hu : (uPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hP : VanishesBelow 2 P := vanishesBelow_of_homogeneous (((hu.pow 2).add (hv.pow 2)).C_mul _)
  have hS : VanishesBelow 3 S :=
    vanishesBelow_of_homogeneous (((hu.pow 3).C_mul _).add ((hu.C_mul _).mul (hv.pow 2)))
  have hP_eq : pitch+P = cubicPitch c := rfl
  have hS_eq : firstMetric c+(S+Δ) = cubicMetric c t+Δ := by
    simp [S, b30, cubicMetric, add_assoc]
  obtain ⟨hLowA, hLowS⟩ := modalProfileHigher_rawJetEq 2 q 1 κ τ pitch P
    (rhsU c) (firstMetric c) (S+Δ) hP (hS.add hΔ)
  obtain ⟨hLowC, _⟩ := modalProfileHigher_rawJetEq 2 q 1 κ τ pitch P
    (rhsV c) (firstMetric c) (S+Δ) hP (hS.add hΔ)
  rw [hP_eq, hS_eq] at hLowS
  rw [hP_eq] at hLowA hLowC
  have hA₂ : JetEq 2 (q.rawCovariant 1 κ τ pitch (rhsU c) 0) 0 :=
    fun a ha ↦ ((hLowA 0) a ha).symm.trans (hRawA a (by omega))
  have hC₂ : JetEq 2 (q.rawCovariant 1 κ τ pitch (rhsV c) 1) 0 :=
    fun a ha ↦ ((hLowC 1) a ha).symm.trans (hRawC a (by omega))
  have hS₂ : JetEq 2 (q.rawMetric 1 κ τ pitch (firstMetric c)) 0 :=
    fun a ha ↦ (hLowS a ha).symm.trans (hRawS a (by omega))
  constructor
  · exact ⟨modalHomogeneous_zero hA₂ (by decide), modalHomogeneous_zero hC₂ (by decide),
      modalHomogeneous_zero hS₂ (by decide), modalHomogeneous_zero hRawJ (by decide),
      modalHomogeneous_zero hA₂ (by decide), modalHomogeneous_zero hC₂ (by decide)⟩
  · exact ⟨modalHomogeneous_zero hRawA (by decide), modalHomogeneous_zero hRawC (by decide),
      modalHomogeneous_zero hRawS (by decide), modalHomogeneous_zero hRawJ (by decide),
      modalHomogeneous_zero hRawA (by decide), modalHomogeneous_zero hRawC (by decide)⟩

/-- The full raw jets with the cubic-strength target supply both transverse
steps. The correction has transverse order three. -/
theorem circularPressureSecondRawStrengthRows_of_retained (c t d k k₂ σ σ₂ : ℂ)
    (z : Fin 4 → ℂ) (q : DiskJetData SecondShapeJet)
    (hRawA : JetEq 3 (q.rawCovariant 1 (circularModalCurvature k k₂) (circularModalTorsion d k σ σ₂)
      (circularPressureModalPitch c) (circularPressureModalCovariantU c) 0) 0)
    (hRawC : JetEq 3 (q.rawCovariant 1 (circularModalCurvature k k₂) (circularModalTorsion d k σ σ₂)
      (circularPressureModalPitch c) (circularPressureModalCovariantV c) 1) 0)
    (hRawS : JetEq 3 (q.rawMetric 1 (circularModalCurvature k k₂) (circularModalTorsion d k σ σ₂)
      (circularPressureModalPitch c)
      (circularPressureModalMetric c t-2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z))) 0)
    (hRawJ : JetEq 2 (q.rawJacobian 1 (circularModalCurvature k k₂) (circularModalTorsion d k σ σ₂)
      (circularPressureModalJacobian c)) 0) :
    circularPressureSecondActualQuadraticRows c d k k₂ σ σ₂ q ∧
      circularPressureSecondActualCubicStrengthRows c t d k k₂ σ σ₂ z q := by
  let Δ := -(2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z))
  have hz : VanishesBelow 3 (AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z)) :=
    (modalStrengthCorrection_order d z 0).1
  have hΔ : VanishesBelow 3 Δ := by
    simpa only [Δ,zero_sub] using (VanishesBelow.zero 3).sub (hz.mul_left 2)
  change JetEq 3 (q.rawMetric 1 (curvature k k₂) (torsion d k σ σ₂)
    (cubicPitch c) (cubicMetric c t-2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z))) 0 at hRawS
  have hS : JetEq 3 (q.rawMetric 1 (curvature k k₂) (torsion d k σ σ₂)
      (cubicPitch c) (cubicMetric c t+Δ)) 0 := by
    simpa only [Δ,sub_eq_add_neg] using hRawS
  change _ ∧ circularPressureSecondActualCubicRowsWithMetric c d k k₂ σ σ₂
    (cubicMetric c t-2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z)) q
  simpa only [Δ,sub_eq_add_neg] using
    circularPressureSecondRawRows_of_retainedMetric c t d k k₂ σ σ₂ q Δ hΔ hRawA hRawC hS hRawJ

/-- Low-order targets follow from the full retained equations by
discarding profile terms above the required transverse order. -/
theorem circularPressureSecondModalClosure_of_retainedRows (c t d k k₂ σ σ₂ : ℂ)
    (q : DiskJetData SecondShapeJet)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂)
    (hRows : circularPressureSecondActualRetainedRows c t d k k₂ σ σ₂ q) :
    (∀ j, circularPressureSecondLinearModalRows c t d k σ j = 0) ∧
      circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ = 0 ∧
      ∃ r : DiskJetData SecondShapeJet, r.VanishesBelow 4 ∧
        q = (circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ +
          freeBinormalData 1 (circularPressureSecondCubicBinormal c t d k k₂ σ σ₂)
            (AmplitudeTwo.angle d (circularPressureSecondCubicBinormal c t d k k₂ σ σ₂))) + r := by
  obtain ⟨hRawA,hRawC,hRawS,hRawJ⟩ := hRows
  change JetEq 3 (q.rawMetric 1 (curvature k k₂) (torsion d k σ σ₂)
    (cubicPitch c) (cubicMetric c t)) 0 at hRawS
  obtain ⟨hQuad,hCubic⟩ := circularPressureSecondRawRows_of_retainedMetric c t d k k₂ σ σ₂ q 0
    (VanishesBelow.zero 3) hRawA hRawC (by simpa only [add_zero] using hRawS) hRawJ
  have hc : circularPressureSecondActualCubicRowsWithMetric c d k k₂ σ σ₂ (cubicMetric c t) q := by
    simpa only [add_zero] using hCubic
  exact circularPressureSecondModalClosure_of_actualRawRows c t d k k₂ σ σ₂ q hModal hLeading hQuad
    hc

theorem circularPressureSecondModalSixRows_of_retainedRows (c t d k k₂ σ σ₂ : ℂ)
    (q : DiskJetData SecondShapeJet)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂)
    (hRows : circularPressureSecondActualRetainedRows c t d k k₂ σ σ₂ q) :
    (∀ j, circularPressureSecondLinearModalRows c t d k σ j = 0) ∧
      circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ = 0 := by
  obtain ⟨h₁, h₂, hd, ha, _⟩ := circularPressureSecondModalClosure_of_retainedRows c t d k k₂ σ σ₂ q hModal hLeading hRows
  exact ⟨h₁, h₂, hd, ha⟩

theorem circularPressureSecondModalObstructions_of_retainedRows (c t d k k₂ σ σ₂ : ℂ)
    (q : DiskJetData SecondShapeJet)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d k k₂ σ σ₂)
    (hRows : circularPressureSecondActualRetainedRows c t d k k₂ σ σ₂ q) :
    circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ = 0 :=
  (circularPressureSecondModalSixRows_of_retainedRows c t d k k₂ σ σ₂ q hModal hLeading hRows).2

private theorem circularPressureSecondCubicShape_split (c t d k k₂ σ σ₂ : ℂ) :
    ∃ r : DiskJetData SecondShapeJet, r.VanishesBelow 2 ∧
      circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ =
        circularPressureSecondLeadingShape d k k₂ σ σ₂+r := by
  obtain ⟨r₃,hr₃,hq₃⟩ := secondAmplitudeCubicShape_onlyHigher c t d k k₂ σ σ₂
  obtain ⟨r₂,hr₂,hq₂⟩ := (circularPressureSecondParticularQuadraticStep c d k k₂ σ σ₂).exists_higher
    (circularPressureSecondLeadingShape d k k₂ σ σ₂) (diskAmplitudeAngle d)
      (fun _ hp => diskAmplitudeAngle_homogeneous d hp)
  rw [circularPressureSecondParticularQuadraticStep_apply] at hq₂
  exact ⟨r₂+r₃,hr₂.add hr₃,by rw [hq₃,hq₂,DiskJetData.add_assoc]⟩

set_option maxHeartbeats 750000 in
/-- Complete the cubic step with the prescribed strength response.
The upper covariant rows are projected at the doubled amplitude. -/
theorem circularPressureSecondCubicStrength_completeJet (c t d k k₂ σ σ₂ : ℂ)
    (z : Fin 4 → ℂ)
    (hE₁ : circularPressureSecondLinearModalRows c t d k σ 0 = 0)
    (hE₂ : circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0)
    (hEd : circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ +
      stagedCubicStrengthResponse (2*d) z 1 = 0)
    (hEa : circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ +
      stagedCubicStrengthResponse (2*d) z 2 = 0) :
    ∃ (h : SecondShapeJet) (Z : DiskPolynomial ℂ), Z.IsHomogeneous 4 ∧
      let q := (circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ +
        freeBinormalData 1 h (AmplitudeTwo.angle d h)) + modalStrengthCorrection d z
      let r := singleShapeTerm (diskAmplitudeAngle d) 2 (AmplitudeTwo.insertQuadraticDisk Z)
      let κ := circularModalCurvature k k₂
      let τ := circularModalTorsion d k σ σ₂
      let w := circularPressureModalPitch c
      h.constant = 0 ∧ r.VanishesBelow 4 ∧
        homogeneousComponent 2 ((q+r).rawCovariant 1 κ τ w (circularPressureModalCovariantU c) 0) = 0 ∧
        homogeneousComponent 2 ((q+r).rawCovariant 1 κ τ w (circularPressureModalCovariantV c) 1) = 0 ∧
        homogeneousComponent 3 ((q+r).rawMetric 1 κ τ w
          (circularPressureModalMetric c t-2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z))) = 0 ∧
        homogeneousComponent 2 ((q+r).rawJacobian 1 κ τ (circularPressureModalJacobian c)) = 0 ∧
        AmplitudeTwo.projectQuadraticDisk (homogeneousComponent 3
          ((q+r).rawCovariant 1 κ τ w (circularPressureModalCovariantU c) 0)) = 0 ∧
        AmplitudeTwo.projectQuadraticDisk (homogeneousComponent 3
          ((q+r).rawCovariant 1 κ τ w (circularPressureModalCovariantV c) 1)) = 0 := by
  obtain ⟨h,h₀,_,hCurl⟩ := circularPressureSecondCubicStrength_curl_suffices c t d k k₂ σ σ₂ z hEd hEa
  obtain ⟨rest,hRest,hSplit⟩ := circularPressureSecondCubicShape_split c t d k k₂ σ σ₂
  let bin := freeBinormalData 1 h (AmplitudeTwo.angle d h)
  let base := circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂
  let p := base+bin
  let q := p+modalStrengthCorrection d z
  let κ := curvature k k₂
  let τ := torsion d k σ σ₂
  let w := cubicPitch c
  have hb₃ : bin.VanishesBelow 3 := freeBinormalData_order 1 h (AmplitudeTwo.angle d h)
  have hb : bin.VanishesBelow 2 := hb₃.mono (by decide)
  have hBase : ∃ high : DiskJetData ℂ, high.VanishesBelow 2 ∧
      p.map AmplitudeTwo.constantHom = ⟨![uPoly,vPoly,0],0⟩+high := by
    refine ⟨(rest+bin).map AmplitudeTwo.constantHom,?_,?_⟩
    · have hs := hRest.add hb
      intro i
      constructor <;> intro j hj <;> simp only [DiskJetData.map,coeff_map,
        (hs i).1 j hj,(hs i).2 j hj,map_zero]
    · rw [show p = circularPressureSecondLeadingShape d k k₂ σ σ₂+(rest+bin) by
        simp only [p,base,hSplit,DiskJetData.add_assoc],DiskJetData.map_add,circularPressureSecondLeading_map]
  have hBaseOrder : base.VanishesBelow 1 := by
    obtain ⟨r,hr,hq⟩ := secondAmplitudeCubicShape_onlyHigher c t d k k₂ σ σ₂
    change base = _ at hq
    rw [hq]
    exact (secondAmplitudeShape_order c d k k₂ σ σ₂).add (hr.mono (by decide))
  have hPOrder : p.VanishesBelow 1 := hBaseOrder.add (hb.mono (by decide))
  have hOrder : q.VanishesBelow 1 := hPOrder.add ((modalStrengthCorrection_order d z).mono (by decide))
  have hp : (w.coeff 0).constant = 1/3 := by
    change (constantCoeff w).constant = _
    simp [w,cubicPitch,pitch,uPoly,vPoly]
  let nil : DiskJetData SecondShapeJet := ⟨0,0⟩
  have hn : nil.VanishesBelow 4 := fun i => ⟨.zero _,.zero _⟩
  have hp₀ : p+nil = p := by
    apply congrArg₂ DiskJetData.mk <;> funext i <;> simp [nil,p,base]
  have hc := circularPressureSecondCubicFreeCurl c t d k k₂ σ σ₂ h nil hn
  change (p+nil).curlRow 3 1 κ τ w (rhsU c) (rhsV c) = _ at hc
  rw [hp₀] at hc
  have hqCurl : AmplitudeTwo.projectQuadraticDisk (q.curlRow 3 1 κ τ w (rhsU c) (rhsV c)) = 0 := by
    rw [show q = p+modalStrengthCorrection d z from rfl,
      modalStrengthCorrection_curl p κ τ w (rhsU c) (rhsV c) d z rfl rfl hp hBase,hc]
    exact hCurl
  obtain ⟨Z,hZ,hr,hA,hC⟩ := q.completeQuadraticCovariantRows hOrder κ τ w (rhsU c) (rhsV c)
    (diskAmplitudeAngle d) (fun _ hp => diskAmplitudeAngle_homogeneous d hp) hqCurl
  let extShape := singleShapeTerm (diskAmplitudeAngle d) 2 (AmplitudeTwo.insertQuadraticDisk Z)
  have hbinX : bin.shape 0 = 0 := rfl
  have hbinZ : bin.shape 2 = 0 := rfl
  have hbinZφ : bin.toroidal 2 = 0 := rfl
  obtain ⟨hA₂,hC₂⟩ := circularPressureSecondAmplitudeCubicShape_covariant c t d k k₂ σ σ₂ hE₁ hE₂
  obtain ⟨hS₃,hJ₂⟩ := circularPressureSecondAmplitudeCubicShape_metricJacobian c t d k k₂ σ σ₂
  have hCov (rhs : DiskPolynomial SecondShapeJet) (i : Fin 2) :
      homogeneousComponent 2 ((q+extShape).rawCovariant 1 κ τ w rhs i) =
        homogeneousComponent 2 (base.rawCovariant 1 κ τ w rhs i) := by
    rw [DiskJetData.rawCovariant_update hOrder (hr.mono (by decide : 3 ≤ 4)),
      (hr 2).1.homogeneousComponent_eq_zero (by decide : 3 < 4),map_zero,mul_zero,add_zero,
      show q = p+modalStrengthCorrection d z from rfl,
      modalStrengthCorrection_covariant p hPOrder κ τ w rhs d z i (by decide : 2 ≤ 2),
      show p = base+bin from rfl,DiskJetData.rawCovariant_update hBaseOrder hb₃,hbinZ]
    simp
  have hSₚ : homogeneousComponent 3 (p.rawMetric 1 κ τ w (cubicMetric c t)) = 0 := by
    rw [show p = base+bin from rfl,
      DiskJetData.rawMetric_update (by decide) hBaseOrder hb₃ hbinZ hbinZφ,
      hbinX,map_zero,mul_zero,sub_zero]
    exact hS₃
  have hY : (base.partial 1 0).coeff 0 = 0 := by
    rw [show base = _ from hSplit,DiskJetData.partial_axis_add hRest]
    simp [circularPressureSecondLeadingShape,DiskJetData.partial,pderiv_X,uPoly]
  have hJₚ : homogeneousComponent 2 (p.rawJacobian 1 κ τ (firstT c)) = 0 := by
    rw [show p = base+bin from rfl,
      DiskJetData.rawJacobian_update hBaseOrder hb₃ hbinX hbinZ _ 1 κ τ (firstT c) rfl hY]
    have hbForm : (bin.shape 1).IsHomogeneous 3 := (isHomogeneous_X _ _).pow 3 |>.C_mul _
    rw [homogeneousComponent_eq_self hbForm]
    have hJbase : homogeneousComponent 2 (base.rawJacobian 1 κ τ (firstT c)) = 0 := hJ₂
    simpa [bin,freeBinormalData,pderiv_X,uPoly] using hJbase
  let target := cubicMetric c t-2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z)
  have hS_q : homogeneousComponent 3 (q.rawMetric 1 κ τ w target) = 0 :=
    (modalStrengthCorrection_metric p hPOrder κ τ rfl w (cubicMetric c t) d z
      (by decide : 0 < 3) (by decide : 3 ≤ 3)).trans hSₚ
  have hJ_q : homogeneousComponent 2 (q.rawJacobian 1 κ τ (firstT c)) = 0 :=
    (modalStrengthCorrection_jacobian p hPOrder κ τ (firstT c) d z hBase
      (by decide : 0 < 2) (by decide : 2 ≤ 2)).trans hJₚ
  have hS := modalJetEq_homogeneous_eq_of_le (q.rawMetric_ignoreHigher extShape hr 1 κ τ w target)
    (by decide : 3 ≤ 3)
  have hJ := modalJetEq_homogeneous_eq_of_le (q.rawJacobian_ignoreHigher extShape hr 1 κ τ (firstT c))
    (by decide : 2 ≤ 2)
  exact ⟨h,Z,hZ,h₀,hr,(hCov (rhsU c) 0).trans hA₂,(hCov (rhsV c) 1).trans hC₂,
    hS.trans hS_q,hJ.trans hJ_q,hA,hC⟩


/-- The raw curl of the particular quadratic transverse shape before its free binormal correction. -/
abbrev circularPressureSecondParticularQuadraticCurl (c d k k₂ σ σ₂ : ℂ) :
    DiskPolynomial SecondShapeJet := rawCurl c d k k₂ σ σ₂

/-- The raw curl of the particular cubic transverse shape before its cubic binormal correction. -/
abbrev circularPressureSecondParticularCubicCurl (c t d k k₂ σ σ₂ : ℂ) :
    DiskPolynomial SecondShapeJet := secondCubicCurl c t d k k₂ σ σ₂

theorem circularPressureSecondParticularQuadraticCurl_v_constant (c d k k₂ σ σ₂ : ℂ) :
    (eval (![0, 1] : Fin 2 → SecondShapeJet) (circularPressureSecondParticularQuadraticCurl c d k k₂ σ σ₂)).constant = 0 :=
  (pressureSecondRawCurl_lower c d k k₂ σ σ₂).1

theorem circularPressureSecondParticularCubicCurl_uv_constant (c t d k k₂ σ σ₂ : ℂ) :
    let F := circularPressureSecondParticularCubicCurl c t d k k₂ σ σ₂
    (eval (![1, 1] : Fin 2 → SecondShapeJet) F).constant -
      (eval (![1, 0] : Fin 2 → SecondShapeJet) F).constant -
      (eval (![0, 1] : Fin 2 → SecondShapeJet) F).constant = 0 :=
  pressureSecondCubicCurl_mixed_constant c t d k k₂ σ σ₂

/-- The first-mode compensated quadratic curl, independent of every doubled-amplitude variable. -/
theorem circularPressureSecondParticularQuadraticCurl_linear (c t d k k₂ σ σ₂ : ℂ) :
    let F := circularPressureSecondParticularQuadraticCurl c d k k₂ σ σ₂
    (eval (![1, 0] : Fin 2 → SecondShapeJet) F).linear +
      3*d*(eval (![0, 1] : Fin 2 → SecondShapeJet) F).linear =
      circularPressureSecondLinearModalRows c t d k σ 0 := by
  dsimp only [circularPressureSecondParticularQuadraticCurl]
  rw [pressureSecondRawCurl_linearAtU, (pressureSecondRawCurl_lower c d k k₂ σ σ₂).2]
  norm_num [circularPressureSecondLinearModalRows]
  ring

/-- The first-mode compensated cubic curls, independent of every doubled-amplitude variable. -/
theorem circularPressureSecondParticularCubicCurl_linear (c t d k k₂ σ σ₂ : ℂ) :
    let F := circularPressureSecondParticularCubicCurl c t d k k₂ σ σ₂
    let fU := (eval (![1, 0] : Fin 2 → SecondShapeJet) F).linear
    let fV := (eval (![0, 1] : Fin 2 → SecondShapeJet) F).linear
    let fUV := (eval (![1, 1] : Fin 2 → SecondShapeJet) F).linear
    fU + (3*d/2)*(fUV-fU-fV) = circularPressureSecondLinearModalRows c t d k σ 1 ∧
      fV = circularPressureSecondLinearModalRows c t d k σ 2 := by
  obtain ⟨h20₁, h02₁⟩ := pressureSecondCubicCurl_linear_rays c t d k k₂ σ σ₂
  obtain ⟨_, _, h11₁⟩ := pressureSecondCubicCurl_differential_rays c t d k k₂ σ σ₂
  dsimp only [circularPressureSecondParticularCubicCurl]
  constructor
  · rw [h11₁, h20₁]
    norm_num [circularPressureSecondLinearModalRows]
    ring
  · rw [h02₁]
    norm_num [circularPressureSecondLinearModalRows]
    ring


private theorem circularPressureSecondCubicBinormal_zeroAxis (c t d : ℂ) :
    circularPressureSecondCubicBinormal c t d 0 0 0 0 = 0 := by
  obtain ⟨_, h₂, h₁⟩ := pressureSecondCubicCurl_differential_rays c t d 0 0 0 0
  norm_num at h₂ h₁
  apply AmplitudeTwo.ext
  · rfl
  · change ((eval (![1,1] : Fin 2 → SecondShapeJet) (secondCubicCurl c t d 0 0 0 0)).linear -
      (eval (![1,0] : Fin 2 → SecondShapeJet) (secondCubicCurl c t d 0 0 0 0)).linear -
      (eval (![0,1] : Fin 2 → SecondShapeJet) (secondCubicCurl c t d 0 0 0 0)).linear)/2 = 0
    rw [h₁]
    norm_num
  · unfold circularPressureSecondCubicBinormal
    dsimp only []
    simp only [AmplitudeTwo.quadratic_sub, zero_mul, sub_zero, AmplitudeTwo.quadratic_zero]
    rw [h₂]
    norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem circularPressureSecondCubicShape_zeroAxis_toroidal (c t d : ℂ) (i : Fin 3) :
    (circularPressureSecondAmplitudeCubicShape c t d 0 0 0 0).toroidal i = 0 := by
  have hZero : (⟨0, 0, 0⟩ : SecondShapeJet) = 0 := rfl
  fin_cases i <;>
    norm_num [circularPressureSecondAmplitudeCubicShape, addedCubicShape, freeBinormalData,
      circularPressureSecondAmplitudeShape, shapeh20, curvature, AmplitudeTwo.angle, hZero,
      shapeX20, shapeX11, shapeX02, shapeYpart11, shapeYpart02, shapeZ20, shapeZ11, shapeZ02,
      shapeX30, shapeX21, shapeX12, shapeX03, shapeYpart21, shapeYpart12, shapeYpart03,
      shapeZ30, shapeZ21, shapeZ12, shapeZ03]

/-- With vanishing first and second axis responses, no toroidal coefficient
of the actual normalized shape through transverse order three remains. -/
theorem circularPressureSecondZeroAxis_toroidal_coeff (c t d : ℂ) (q : DiskJetData SecondShapeJet)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i))
    (hLeading : modalShapeTruncate 1 q = circularPressureSecondLeadingShape d 0 0 0 0)
    (hRows : circularPressureSecondActualRetainedRows c t d 0 0 0 0 q)
    (i : Fin 3) (a : Fin 2 →₀ ℕ) (ha : a.degree ≤ 3) : (q.toroidal i).coeff a = 0 := by
  obtain ⟨_, _, _, _, r, hR, hShape⟩ :=
    circularPressureSecondModalClosure_of_retainedRows c t d 0 0 0 0 q hModal hLeading hRows
  have hFree : (freeBinormalData 1 (0 : SecondShapeJet) (AmplitudeTwo.angle d 0)).toroidal i = 0 := by
    have hAngle : AmplitudeTwo.angle d (0 : SecondShapeJet) = 0 := by
      apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle]
    fin_cases i <;> simp [freeBinormalData, hAngle]
  rw [hShape, circularPressureSecondCubicBinormal_zeroAxis]
  simp [circularPressureSecondCubicShape_zeroAxis_toroidal, hFree, (hR i).2 a (by omega)]

end
end GarrenBoozer.Pressure
