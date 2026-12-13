import GarrenBoozer.NearAxis.ClosureCoefficients
import GarrenBoozer.NearAxis.DiskRay
import GarrenBoozer.NearAxis.RiccatiAmplitude
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Basic.Complex.Basic

/-! The pressure obstruction at quadratic transverse order, linearized over
complex first-order amplitude jets. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Matrix

noncomputable section

abbrev FirstShapeJet := TrivSqZeroExt ℂ ℂ

private def jet (a b : ℂ) : FirstShapeJet := (a,b)
private def zeroJet (a : ℂ) : FirstShapeJet := jet a 0
private def angleJet (d : ℂ) (p : FirstShapeJet) : FirstShapeJet := jet 0 (d*p.snd)

private theorem jet_fst (a b : ℂ) : (jet a b).fst = a := rfl
private theorem jet_snd (a b : ℂ) : (jet a b).snd = b := rfl
private theorem jet_fst_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : FirstShapeJet).fst = OfNat.ofNat n :=
  TrivSqZeroExt.fst_natCast n
private theorem jet_snd_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : FirstShapeJet).snd = 0 :=
  TrivSqZeroExt.snd_natCast n

private theorem angleJet_modeDerivative (d a b : ℂ) :
    angleJet d (jet a b) =
      jet ((modeDerivative d (Polynomial.C a+Polynomial.monomial 1 b)).coeff 0)
        ((modeDerivative d (Polynomial.C a+Polynomial.monomial 1 b)).coeff 1) := by
  simp [angleJet, jet, coeff_modeDerivative]
  rfl

private def x20 (c d k σ : ℂ) : FirstShapeJet :=
  jet (c+43/28) ((d^2/2-c-415/252)*k-d*σ/6)
private def x11 (d k σ : ℂ) : FirstShapeJet :=
  jet 0 (-(2*d/3)*k+(1/9-d^2/2)*σ)
private def x02 (c d k σ : ℂ) : FirstShapeJet :=
  jet (71/28-c) ((c-d^2/2-611/252)*k+d*σ/6)
private def y11 (c d k σ : ℂ) : FirstShapeJet :=
  jet (-2*c-57/14) ((-2*c-d^2-485/126)*k+d*σ/3)
private def y02 (c d k σ : ℂ) : FirstShapeJet :=
  jet 0 (d*k/3+(-c+d^2/4+625/252)*σ)
private def z20 (d k σ : ℂ) : FirstShapeJet := jet 0 (d*k/2-σ/6)
private def z11 (d k σ : ℂ) : FirstShapeJet := jet 0 (-(2/3)*k-d*σ/2)
private def z02 (d k σ : ℂ) : FirstShapeJet := jet 0 (-d*k/2+σ/6)

/-- The first-order expansion of the particular order-two shape. The
Riccati constraint is implemented by taking the torsion amplitude to
be minus d times the sigma amplitude divided by two. -/
def circularPressureFirstShape (c d k σ : ℂ) : DiskJetData FirstShapeJet :=
  let shape (L : FirstShapeJet → FirstShapeJet) : ShapeVector FirstShapeJet :=
    ![C (L (jet 1 (-k))) * uPoly +
        C (L (x20 c d k σ))*uPoly^2 + C (L (x11 d k σ))*uPoly*vPoly +
        C (L (x02 c d k σ))*vPoly^2,
      C (L (jet 0 σ)) * uPoly + C (L (jet 1 k)) * vPoly +
        C (L (y11 c d k σ))*uPoly*vPoly + C (L (y02 c d k σ))*vPoly^2,
      C (L (z20 d k σ))*uPoly^2 + C (L (z11 d k σ))*uPoly*vPoly +
        C (L (z02 d k σ))*vPoly^2]
  ⟨shape id, shape (angleJet d)⟩

private def curvature (k : ℂ) : FirstShapeJet := jet 1 k
private def torsion (d σ : ℂ) : FirstShapeJet := jet 0 (-d*σ/2)
private def pitch : DiskPolynomial FirstShapeJet := C (zeroJet (1/3))

private def firstT (c : ℂ) : DiskPolynomial FirstShapeJet :=
  1 - 2 * uPoly + C (zeroJet (-265/126-2*c))*uPoly^2 +
    C (zeroJet (-643/126+2*c))*vPoly^2

private def firstBeta (c : ℂ) : DiskPolynomial FirstShapeJet :=
  C (zeroJet (12/7)) * vPoly + C (zeroJet (3*(4*c-3)/7)) * uPoly*vPoly

private def rhsU (c : ℂ) : DiskPolynomial FirstShapeJet :=
  firstT c * (firstBeta c * uPoly - pitch * vPoly)

private def rhsV (c : ℂ) : DiskPolynomial FirstShapeJet :=
  firstT c * (firstBeta c * vPoly + pitch * uPoly)

private def firstMetric (c : ℂ) : DiskPolynomial FirstShapeJet :=
  1 - 2*uPoly + C (zeroJet (-247/126-2*c))*uPoly^2 +
    C (zeroJet (-625/126+2*c))*vPoly^2

private def firstCurl (c d k σ : ℂ) : DiskPolynomial FirstShapeJet :=
  (circularPressureFirstShape c d k σ).curlRow 2 1 (curvature k) (torsion d σ) pitch (rhsU c) (rhsV c)

private def F10 (c d k σ : ℂ) : ℂ :=
  (eval (![1, 0] : Fin 2 → FirstShapeJet) (firstCurl c d k σ)).snd

private def F01 (c d k σ : ℂ) : ℂ :=
  (eval (![0, 1] : Fin 2 → FirstShapeJet) (firstCurl c d k σ)).snd

/-- The first linearized closure row, after solving for the free binormal
coefficient. Since the constant free coefficient vanishes, only its
toroidal derivative contributes, with multiplier three times d. -/
def circularPressureDerivedFirstRow (c d k σ : ℂ) : ℂ :=
  F10 c d k σ + 3*d*F01 c d k σ

private class DiskDegree (p : DiskPolynomial FirstShapeJet) (n : outParam ℕ) where
  homogeneous : p.IsHomogeneous n

local instance (a : FirstShapeJet) : DiskDegree (C a) 0 := ⟨isHomogeneous_C _ _⟩
local instance (i : Fin 2) : DiskDegree (X i) 1 := ⟨isHomogeneous_X _ _⟩
local instance (a : ℕ) : DiskDegree ((a : ℕ) : DiskPolynomial FirstShapeJet) 0 := by
  rw [← map_natCast C a]
  infer_instance
local instance {a : ℕ} [a.AtLeastTwo] :
    DiskDegree (ofNat(a) : DiskPolynomial FirstShapeJet) 0 := by
  change DiskDegree ((a : ℕ) : DiskPolynomial FirstShapeJet) 0
  infer_instance
local instance (p q : DiskPolynomial FirstShapeJet) {a b : ℕ} [DiskDegree p a] [DiskDegree q b] :
    DiskDegree (p * q) (a + b) :=
  ⟨(DiskDegree.homogeneous (p := p)).mul (DiskDegree.homogeneous (p := q))⟩
local instance (p : DiskPolynomial FirstShapeJet) {a : ℕ} [DiskDegree p a] (k : ℕ) :
    DiskDegree (p^k) (a*k) :=
  ⟨(DiskDegree.homogeneous (p := p)).pow _⟩

private theorem project (m : ℕ) (p : DiskPolynomial FirstShapeJet) {n : ℕ} [DiskDegree p n] :
    homogeneousComponent m p = if m = n then p else 0 :=
  homogeneousComponent_of_mem (DiskDegree.homogeneous (p := p))

private theorem pderiv_natConstant (j : Fin 2) {n : ℕ} [n.AtLeastTwo] :
    pderiv j (ofNat(n) : DiskPolynomial FirstShapeJet) = 0 :=
  (pderiv j).map_natCast n

set_option maxRecDepth 3072 in
private theorem firstCurl_atU (c d k σ : ℂ) :
    F10 c d k σ =
      -2*(84*c-7*d^2+79)/21*k+d*(63*d^2-252*c-275)/126*σ := by
  unfold F10 firstCurl DiskJetData.curlRow
  conv in (homogeneousComponent 2 (DiskJetData.rawCovariant _ _ _ _ _ _ 0)) =>
    arg 2
    simp [circularPressureFirstShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly, pderiv_X]
    ring_nf
  conv in (homogeneousComponent 2 (DiskJetData.rawCovariant _ _ _ _ _ _ 1)) =>
    arg 2
    simp [circularPressureFirstShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly, pderiv_X]
    ring_nf
  simp only [map_add, map_sub, map_neg, project, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte]
  norm_num [transverseCurl, uPoly, vPoly, pderiv_X, pderiv_natConstant, curvature, torsion,
    zeroJet, jet_fst, jet_snd, x20, x11, x02, y11, y02, z20, z11, z02, angleJet,
    jet_fst_ofNat, jet_snd_ofNat, op_smul_eq_smul, smul_eq_mul, nsmul_eq_mul]
  ring

set_option maxRecDepth 3072 in
private theorem firstCurl_atV (c d k σ : ℂ) :
    F01 c d k σ = 16*d/9*k-(1260*c+63*d^2+499)/378*σ := by
  unfold F01 firstCurl DiskJetData.curlRow
  conv in (homogeneousComponent 2 (DiskJetData.rawCovariant _ _ _ _ _ _ 0)) =>
    arg 2
    simp [circularPressureFirstShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly, pderiv_X]
    ring_nf
  conv in (homogeneousComponent 2 (DiskJetData.rawCovariant _ _ _ _ _ _ 1)) =>
    arg 2
    simp [circularPressureFirstShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly, pderiv_X]
    ring_nf
  simp only [map_add, map_sub, map_neg, project, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte]
  norm_num [transverseCurl, uPoly, vPoly, pderiv_X, pderiv_natConstant, curvature, torsion,
    zeroJet, jet_fst, jet_snd, x20, x11, x02, y11, y02, z20, z11, z02, angleJet,
    jet_fst_ofNat, jet_snd_ofNat, op_smul_eq_smul, smul_eq_mul, nsmul_eq_mul]
  ring

/-- The first row of the normalized decreasing-pressure Fourier response,
with torsion amplitude related to sigma by the linear Riccati equation. -/
theorem circularPressureDerivedFirstRow_eq (c d k τ σ : ℂ)
    (hRiccati : d*σ + 2*τ = 0) :
    circularPressureDerivedFirstRow c d k σ =
      (-2*(84*c-63*d^2+79)/21)*k+(2*(84*c+43)/7)*τ := by
  rw [circularPressureDerivedFirstRow, firstCurl_atU, firstCurl_atV]
  linear_combination -(84*c+43)/7 * hRiccati

/-- Eq. (pressure-linear-row) from the Riccati variation directly. -/
theorem circularPressureDerivedFirstRow_of_riccati (c d k τ σ : ℂ)
    (hRiccati : (riccatiModeResidual d 1 (1/3) (1/3) k 0 τ 0 σ 0).coeff 1 = 0) :
    circularPressureDerivedFirstRow c d k σ =
      (-2*(84*c-63*d^2+79)/21)*k+(2*(84*c+43)/7)*τ := by
  apply circularPressureDerivedFirstRow_eq
  rw [riccatiMode_linear _ _ _ _ _ _ _ _ _ _ (by ring)] at hRiccati
  linear_combination hRiccati

private theorem firstShape_order (c d k σ : ℂ) :
    (circularPressureFirstShape c d k σ).VanishesBelow 1 := by
  intro i
  constructor <;> intro e he <;>
    have he₀ : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by omega) <;> subst e <;>
    fin_cases i <;> simp [← constantCoeff_eq, circularPressureFirstShape, uPoly, vPoly]

private theorem leadingBinormalLine (c d k σ : ℂ) :
    let w := zeroJet (1/3)
    let a := jet 1 (-k)
    let b := jet 0 σ
    let cv := jet 1 k
    homogeneousComponent 1
        ((circularPressureFirstShape c d k σ).fieldLine 1 (curvature k) (torsion d σ) pitch 1) =
      C (angleJet d b + torsion d σ*a + w*cv) * uPoly +
        C (angleJet d cv - w*b) * vPoly := by
  dsimp only []
  conv_lhs =>
    arg 2
    simp [circularPressureFirstShape, DiskJetData.fieldLine, DiskJetData.fieldLineChange,
      DiskJetData.toroidalChange, DiskJetData.partial, pitch, uPoly, vPoly, pderiv_X]
    ring_nf
  simp only [map_add, map_sub, project, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte]
  norm_num [uPoly, vPoly, map_add, map_sub, map_mul]
  ring

/-- The two retained degree-two covariant equations of the particular modal shape
with a free quadratic binormal coefficient and a higher transverse extension. -/
def circularPressureRawQuadraticRows (c d k σ h : ℂ) (r : DiskJetData FirstShapeJet) : Prop :=
  let q := (circularPressureFirstShape c d k σ +
      freeBinormalData 0 (jet 0 h) (angleJet d (jet 0 h))) + r
  homogeneousComponent 2 (q.rawCovariant 1 (curvature k) (torsion d σ) pitch (rhsU c) 0) = 0 ∧
  homogeneousComponent 2 (q.rawCovariant 1 (curvature k) (torsion d σ) pitch (rhsV c) 1) = 0

/-- The first pressure row is forced by the actual retained covariant rows
of any polynomial extension of the order-two shape. The higher terms have
transverse degree at least three, so their longitudinal gradient cancels. -/
theorem circularPressureFirstRow_necessary (c d k τ σ h : ℂ) (r : DiskJetData FirstShapeJet)
    (hRiccati : (riccatiModeResidual d 1 (1/3) (1/3) k 0 τ 0 σ 0).coeff 1 = 0)
    (hHigh : r.VanishesBelow 3)
    (hRows : circularPressureRawQuadraticRows c d k σ h r) :
    (-2*(84*c-63*d^2+79)/21)*k+(2*(84*c+43)/7)*τ = 0 := by
  let q := circularPressureFirstShape c d k σ
  let a := jet 1 (-k)
  let b := jet 0 σ
  let cv := jet 1 k
  let cv' := angleJet d cv
  let w := zeroJet (1/3)
  let vfree := jet 0 h
  let vfree' := angleJet d vfree
  let p := angleJet d b + torsion d σ*a + w*cv
  have hw : pitch.coeff 0 = w := by change constantCoeff pitch = w; simp [pitch, w]
  have hu₀ : (q.partial 0 0).coeff 0 = a := by
    change constantCoeff (q.partial 0 0) = a
    simp [q, a, DiskJetData.partial, circularPressureFirstShape, pderiv_X, uPoly, vPoly]
  have hu₁ : (q.partial 0 1).coeff 0 = b := by
    change constantCoeff (q.partial 0 1) = b
    simp [q, b, DiskJetData.partial, circularPressureFirstShape, pderiv_X, uPoly, vPoly]
  have hv₀ : (q.partial 1 0).coeff 0 = 0 := by
    change constantCoeff (q.partial 1 0) = 0
    simp [q, DiskJetData.partial, circularPressureFirstShape, pderiv_X, uPoly, vPoly]
  have hv₁ : (q.partial 1 1).coeff 0 = cv := by
    change constantCoeff (q.partial 1 1) = cv
    simp [q, cv, DiskJetData.partial, circularPressureFirstShape, pderiv_X, uPoly, vPoly]
  have hD₁ : homogeneousComponent 1 (q.fieldLine 1 (curvature k) (torsion d σ) pitch 1) =
      C p * uPoly + C (cv' - w*b) * vPoly := leadingBinormalLine c d k σ
  have hc := curlRow_freeBinormal_of_rawRows q r 0 a b cv cv' w vfree vfree' p 1
    (curvature k) (torsion d σ) pitch (rhsU c) (rhsV c) (firstShape_order c d k σ)
    hHigh hw hu₀ hu₁ hv₀ hv₁ hD₁ hRows.1 hRows.2
  simp only [Nat.zero_add, Nat.cast_one, pow_zero, pow_one, mul_one] at hc
  have hp : q.curlRow 2 1 (curvature k) (torsion d σ) pitch (rhsU c) (rhsV c) =
      firstCurl c d k σ := rfl
  rw [hp] at hc
  have hU := congrArg (fun P : DiskPolynomial FirstShapeJet =>
    (eval (![1, 0] : Fin 2 → FirstShapeJet) P).snd) hc
  have hV := congrArg (fun P : DiskPolynomial FirstShapeJet =>
    (eval (![0, 1] : Fin 2 → FirstShapeJet) P).snd) hc
  simp [uPoly, vPoly, cv, cv', w, b, vfree', vfree, angleJet, zeroJet,
    jet_fst, jet_snd, jet_fst_ofNat, jet_snd_ofNat, op_smul_eq_smul, smul_eq_mul] at hU hV
  have hV' : F01 c d k σ - (2/3)*h = 0 := by
    dsimp only [F01]
    linear_combination hV
  have hHs : h = (3/2)*F01 c d k σ := by
    linear_combination -(3/2 : ℂ) * hV'
  have hU' : F10 c d k σ + 2*d*h = 0 := by
    dsimp only [F10]
    linear_combination hU
  rw [← circularPressureDerivedFirstRow_of_riccati c d k τ σ hRiccati]
  unfold circularPressureDerivedFirstRow
  linear_combination hU' - 2*d*hHs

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

private theorem monomial_exponent (i j : ℕ) (a : FirstShapeJet) :
    monomial (exponent i j) a = C a*uPoly^i*vPoly^j := by
  rw [uPoly, vPoly, C_mul_X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, mul_one]
  rfl

private theorem linear_zero_by_values {p : DiskPolynomial FirstShapeJet} (hp : p.IsHomogeneous 1)
    (hu : eval (![1, 0] : Fin 2 → FirstShapeJet) p = 0)
    (hv : eval (![0, 1] : Fin 2 → FirstShapeJet) p = 0) :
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

private theorem quadratic_zero_by_values {p : DiskPolynomial FirstShapeJet} (hp : p.IsHomogeneous 2)
    (hu : eval (![1, 0] : Fin 2 → FirstShapeJet) p = 0)
    (hv : eval (![0, 1] : Fin 2 → FirstShapeJet) p = 0)
    (huv : eval (![1, 1] : Fin 2 → FirstShapeJet) p = 0) :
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

set_option maxRecDepth 3072 in
set_option maxHeartbeats 600000 in
/-- The particular degree-two shape solves the four triangular rows.
Both the constant and first-amplitude coefficients are checked. -/
theorem circularPressureFirstShape_triangularRows (c d k σ : ℂ) :
    let q := circularPressureFirstShape c d k σ
    let κ := curvature k
    let τ := torsion d σ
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
    simp [circularPressureFirstShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      DiskJetData.rawMetric, DiskJetData.rawJacobian, DiskJetData.toroidalTangent,
      rhsU, rhsV, firstT, firstBeta, firstMetric, pitch, dotProduct, Fin.sum_univ_three,
      cross_apply, uPoly, vPoly, pderiv_X, diskRayHom]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, coeff_two_product, Polynomial.mul_coeff_zero, mul_pow,
      Polynomial.coeff_X_pow, pow_two, Polynomial.coeff_C, Polynomial.coeff_X,
      Polynomial.coeff_one, Polynomial.coeff_zero]
    apply TrivSqZeroExt.ext <;>
      norm_num [curvature, torsion, zeroJet, jet_fst, jet_snd, x20, x11, x02, y11, y02,
        z20, z11, z02, angleJet, jet_fst_ofNat, jet_snd_ofNat, op_smul_eq_smul,
        smul_eq_mul, nsmul_eq_mul] <;>
      ring

/-! Exact cubic coefficients on the normalized pressure background. -/

private def derivedCubicX30 (c t d k σ : ℂ) : FirstShapeJet :=
  jet (-(-7056*c^2 - 52584*c + 1764*t - 34171)/5292) (((-21168*c^2 + 15876*c*d^2 - 164808*c - 2646*d^4 + 31731*d^2 + 5292*t - 103577)/15876)*k+(d*(27*d^2 + 17)/162)*σ)
private def derivedCubicX21 (c t d k σ : ℂ) : FirstShapeJet :=
  jet (0) ((482*d/189)*k+((3780*c*d^2 - 1680*c + 378*d^4 + 2793*d^2 - 1996)/1512)*σ)
private def derivedCubicX12 (c t d k σ : ℂ) : FirstShapeJet :=
  jet ((8*c + 6*t - 33)/6) ((-(-252*c*d^2 + 448*c - 126*d^4 - 1735*d^2 + 252*t - 882)/252)*k+(-d*(1008*c + 189*d^2 + 1277)/378)*σ)
private def derivedCubicX03 (c t d k σ : ℂ) : FirstShapeJet :=
  jet (0) ((-d*(189*d^2 + 1082)/567)*k+((2268*c*d^2 + 1008*c - 378*d^4 - 5079*d^2 + 1996)/4536)*σ)
private def derivedCubicYpart21 (c t d k σ : ℂ) : FirstShapeJet :=
  jet ((-9716*c + 588*t - 4959)/588) (((5292*c*d^2 - 85092*c + 2646*d^4 + 6069*d^2 + 5292*t - 52555)/5292)*k+(-d*(504*c + 189*d^2 + 1019)/378)*σ)
private def derivedCubicYpart12 (c t d k σ : ℂ) : FirstShapeJet :=
  jet (0) ((-d*(2268*c - 3761)/378)*k+((127008*c^2 - 26460*c*d^2 - 220584*c - 2646*d^4 - 41097*d^2 + 10584*t - 230564)/10584)*σ)
private def derivedCubicYpart03 (c t d k σ : ℂ) : FirstShapeJet :=
  jet (-(-3528*c^2 + 2058*c + 882*t + 15625)/2646) ((-(-7056*c^2 - 5292*c*d^2 + 4900*c + 882*d^4 + 13909*d^2 + 1764*t + 27134)/5292)*k+(d*(504*c + 189*d^2 + 1403)/1134)*σ)
private def derivedCubicZ30 (c t d k σ : ℂ) : FirstShapeJet :=
  jet (0) ((d*(756*c - 126*d^2 + 923)/756)*k+((1512*c + 189*d^2 + 935)/1134)*σ)
private def derivedCubicZ21 (c t d k σ : ℂ) : FirstShapeJet :=
  jet ((28*c + 43)/21) ((398/189)*k+(d*(180*c + 18*d^2 + 145)/72)*σ)
private def derivedCubicZ12 (c t d k σ : ℂ) : FirstShapeJet :=
  jet (0) ((d*(252*c + 126*d^2 + 1651)/252)*k+(-(504*c + 189*d^2 + 1061)/378)*σ)
private def derivedCubicZ03 (c t d k σ : ℂ) : FirstShapeJet :=
  jet (-(28*c - 43)/63) ((-(189*d^2 + 1124)/567)*k+(d*(756*c - 126*d^2 - 1777)/1512)*σ)

private def pressureCubicShapeFirst (c t d k σ : ℂ) : DiskJetData FirstShapeJet :=
  let x (L : FirstShapeJet → FirstShapeJet) :=
    C (L (derivedCubicX30 c t d k σ))*uPoly^3 + C (L (derivedCubicX21 c t d k σ))*uPoly^2*vPoly +
    C (L (derivedCubicX12 c t d k σ))*uPoly*vPoly^2 + C (L (derivedCubicX03 c t d k σ))*vPoly^3
  let y (L : FirstShapeJet → FirstShapeJet) :=
    C (L (derivedCubicYpart21 c t d k σ))*uPoly^2*vPoly +
    C (L (derivedCubicYpart12 c t d k σ))*uPoly*vPoly^2 +
    C (L (derivedCubicYpart03 c t d k σ))*vPoly^3
  let z (L : FirstShapeJet → FirstShapeJet) :=
    C (L (derivedCubicZ30 c t d k σ))*uPoly^3 + C (L (derivedCubicZ21 c t d k σ))*uPoly^2*vPoly +
    C (L (derivedCubicZ12 c t d k σ))*uPoly*vPoly^2 + C (L (derivedCubicZ03 c t d k σ))*vPoly^3
  ⟨![x id, y id, z id], ![x (angleJet d), y (angleJet d), z (angleJet d)]⟩

/-- The particular cubic shape with the quadratic free binormal term already eliminated. -/
def circularPressureCubicFirstShape (c t d k σ : ℂ) : DiskJetData FirstShapeJet :=
  let h := jet 0 ((3/2)*F01 c d k σ)
  (circularPressureFirstShape c d k σ + freeBinormalData 0 h (angleJet d h)) +
    pressureCubicShapeFirst c t d k σ

private def cubicPitch (c : ℂ) : DiskPolynomial FirstShapeJet :=
  pitch + C (zeroJet (-(5292*c^2+8127*c+5513)/2646))*(uPoly^2+vPoly^2)

/-- Degree-two `v^2` coefficient of the cubic transverse curl, at first modal order
for the explicit cubic shape coefficients. -/
def circularPressureDerivedAlgebraicRow (c t d k σ : ℂ) : ℂ :=
  (eval (![0, 1] : Fin 2 → FirstShapeJet)
    ((circularPressureCubicFirstShape c t d k σ).curlRow 3 1
      (curvature k) (torsion d σ) (cubicPitch c) (rhsU c) (rhsV c))).snd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem circularPressureDerivedAlgebraicRow_eq (c t d k σ : ℂ) :
    circularPressureDerivedAlgebraicRow c t d k σ =
      (105840*c^2+37044*c*d^2+522732*c+7938*d^4+171045*d^2-42336*t+243520)/7938*k +
      d*(63504*c^2-10584*c*d^2-147336*c-2772*d^2-85763)/5292*σ := by
  unfold circularPressureDerivedAlgebraicRow DiskJetData.curlRow
  simp only [transverseCurl, ← homogeneousComponent_pderiv, ← map_sub, ← diskRayHom_coefficient]
  simp [circularPressureCubicFirstShape, freeBinormalData, pressureCubicShapeFirst, cubicPitch,
    circularPressureFirstShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
    DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
    rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly,
    pderiv_X, diskRayHom, pderiv_natConstant]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    coeff_one_product, coeff_two_product, Polynomial.mul_coeff_zero, mul_pow,
    Polynomial.coeff_X_pow, pow_two, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
    Polynomial.coeff_zero]
  norm_num [curvature, torsion, zeroJet, jet_fst, jet_snd,
    x20, x11, x02, y11, y02, z20, z11, z02, angleJet, jet_fst_ofNat, jet_snd_ofNat,
    derivedCubicX30, derivedCubicX21, derivedCubicX12, derivedCubicX03,
    derivedCubicYpart21, derivedCubicYpart12, derivedCubicYpart03, derivedCubicZ30,
    derivedCubicZ21, derivedCubicZ12, derivedCubicZ03, firstCurl_atV,
    op_smul_eq_smul, smul_eq_mul, nsmul_eq_mul]
  ring


private def cubicMetric (c t : ℂ) : DiskPolynomial FirstShapeJet :=
  let b30 := (7056*c^2+61992*c-1764*t+54373)/5292
  firstMetric c + C (zeroJet (67/6 + 6*c - 2*b30))*uPoly^3 +
    C (zeroJet (91/6 - 6*c - 2*t))*uPoly*vPoly^2

private theorem coeff_three_product {R : Type*} [CommSemiring R] (p q : Polynomial R) :
    (p*q).coeff 3 = p.coeff 0*q.coeff 3 + p.coeff 1*q.coeff 2 +
      p.coeff 2*q.coeff 1 + p.coeff 3*q.coeff 0 := by
  have h : Finset.antidiagonal 3 = {(0,3),(1,2),(2,1),(3,0)} := by decide
  rw [Polynomial.coeff_mul,h]
  simp
  ring


private theorem cubic_zero_by_values {p : DiskPolynomial FirstShapeJet} (hp : p.IsHomogeneous 3)
    (hu : eval (![1, 0] : Fin 2 → FirstShapeJet) p = 0)
    (hv : eval (![0, 1] : Fin 2 → FirstShapeJet) p = 0)
    (huv : eval (![1, 1] : Fin 2 → FirstShapeJet) p = 0)
    (humv : eval (![1, -1] : Fin 2 → FirstShapeJet) p = 0) :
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
    apply TrivSqZeroExt.ext
    · have h := congrArg TrivSqZeroExt.fst huv
      have h' := congrArg TrivSqZeroExt.fst humv
      simp at h h' ⊢
      linear_combination (h-h')/2
    · have h := congrArg TrivSqZeroExt.snd huv
      have h' := congrArg TrivSqZeroExt.snd humv
      simp at h h' ⊢
      linear_combination (h-h')/2
  have h12 : p.coeff (exponent 1 2) = 0 := by simpa [h21] using huv
  simp [hu, hv, h21, h12]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1950000 in
/-- On the `E₂ = 0` locus, the cubic coefficients solve the four triangular rows.
Both the constant and first modal orders are checked. -/
theorem circularPressureCubicFirstShape_triangularRows (c t d k σ : ℂ)
    (hE : circularPressureDerivedFirstRow c d k σ = 0) :
    let q := circularPressureCubicFirstShape c t d k σ
    let κ := curvature k
    let τ := torsion d σ
    let w := cubicPitch c
    homogeneousComponent 2 (q.rawCovariant 1 κ τ w (rhsU c) 0) = 0 ∧
      homogeneousComponent 2 (q.rawCovariant 1 κ τ w (rhsV c) 1) = 0 ∧
      homogeneousComponent 3 (q.rawMetric 1 κ τ w (cubicMetric c t)) = 0 ∧
      homogeneousComponent 2 (q.rawJacobian 1 κ τ (firstT c)) = 0 := by
  rw [circularPressureDerivedFirstRow_eq c d k (-d*σ/2) σ (by ring)] at hE
  dsimp only []
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
    | apply quadratic_zero_by_values (homogeneousComponent_isHomogeneous _ _)
    | apply cubic_zero_by_values (homogeneousComponent_isHomogeneous _ _)
  all_goals
    rw [← diskRayHom_coefficient]
    simp [circularPressureCubicFirstShape, freeBinormalData, pressureCubicShapeFirst, cubicPitch, cubicMetric,
      circularPressureFirstShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      DiskJetData.rawMetric, DiskJetData.rawJacobian, DiskJetData.toroidalTangent,
      rhsU, rhsV, firstT, firstBeta, firstMetric, pitch, dotProduct, Fin.sum_univ_three,
      cross_apply, uPoly, vPoly, pderiv_X, diskRayHom]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, coeff_two_product, coeff_three_product, Polynomial.mul_coeff_zero, mul_pow,
      Polynomial.coeff_X_pow, pow_two, pow_succ, Polynomial.coeff_C, Polynomial.coeff_X,
      Polynomial.coeff_one, Polynomial.coeff_zero]
    apply TrivSqZeroExt.ext <;>
      norm_num [curvature, torsion, zeroJet, jet_fst, jet_snd, x20, x11, x02, y11, y02,
        z20, z11, z02, angleJet, jet_fst_ofNat, jet_snd_ofNat, firstCurl_atV,
        derivedCubicX30, derivedCubicX21, derivedCubicX12, derivedCubicX03, derivedCubicYpart21,
        derivedCubicYpart12, derivedCubicYpart03, derivedCubicZ30, derivedCubicZ21,
        derivedCubicZ12, derivedCubicZ03, op_smul_eq_smul, smul_eq_mul, nsmul_eq_mul] <;>
      first | (ring; done) | linear_combination hE/3 | linear_combination -hE/3

private def circularPressureCubicCurlFirst (c t d k σ : ℂ) : DiskPolynomial FirstShapeJet :=
  (circularPressureCubicFirstShape c t d k σ).curlRow 3 1
    (curvature k) (torsion d σ) (cubicPitch c) (rhsU c) (rhsV c)

private def circularPressureCubicCurlFirst_atU (c t d k σ : ℂ) : ℂ :=
  (eval (![1, 0] : Fin 2 → FirstShapeJet) (circularPressureCubicCurlFirst c t d k σ)).snd

private def circularPressureCubicCurlFirst_atUV (c t d k σ : ℂ) : ℂ :=
  (eval (![1, 1] : Fin 2 → FirstShapeJet) (circularPressureCubicCurlFirst c t d k σ)).snd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
private theorem circularPressureCubicCurlFirst_rays (c t d k σ : ℂ) :
    let A := (-7560*c^2-756*c*d^2-43458*c-8205*d^2+3024*t-22802)/567*k +
      d*(30240*c^2-756*c*d^2+44184*c-378*d^4+1851*d^2+1512*t+8888)/1512*σ
    let B := -2*d*(6300*c+1323*d^2+514)/567*k +
      (719712*c^2+26460*c*d^2-428400*c+2646*d^4-61845*d^2+74088*t-637006)/15876*σ
    circularPressureCubicCurlFirst_atU c t d k σ = A ∧
      circularPressureCubicCurlFirst_atUV c t d k σ - circularPressureDerivedAlgebraicRow c t d k σ = A+B := by
  dsimp only []
  refine ⟨?_, ?_⟩ <;>
    dsimp only [circularPressureCubicCurlFirst_atU, circularPressureCubicCurlFirst_atUV,
      circularPressureCubicCurlFirst]
  all_goals
    try rw [circularPressureDerivedAlgebraicRow_eq]
    simp only [DiskJetData.curlRow, transverseCurl, ← homogeneousComponent_pderiv,
      ← map_sub, ← diskRayHom_coefficient]
    simp [circularPressureCubicFirstShape, freeBinormalData, pressureCubicShapeFirst, cubicPitch,
      circularPressureFirstShape, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      rhsU, rhsV, firstT, firstBeta, pitch, dotProduct, Fin.sum_univ_three, uPoly, vPoly,
      pderiv_X, diskRayHom, pderiv_natConstant]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      coeff_one_product, coeff_two_product, Polynomial.mul_coeff_zero, mul_pow,
      Polynomial.coeff_X_pow, pow_two, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_zero]
    norm_num [curvature, torsion, zeroJet, jet_fst, jet_snd,
      x20, x11, x02, y11, y02, z20, z11, z02, angleJet, jet_fst_ofNat, jet_snd_ofNat,
      derivedCubicX30, derivedCubicX21, derivedCubicX12, derivedCubicX03,
      derivedCubicYpart21, derivedCubicYpart12, derivedCubicYpart03, derivedCubicZ30,
      derivedCubicZ21, derivedCubicZ12, derivedCubicZ03, firstCurl_atV,
      op_smul_eq_smul, smul_eq_mul, nsmul_eq_mul]
    ring

/-- The differential curl obstruction of the explicit modal shape after imposing
the `uv` component of (12). Its three rays extract `F₂₀` and `F₁₁`. -/
def circularPressureDerivedDifferentialRow (c t d k σ : ℂ) : ℂ :=
  let A := circularPressureCubicCurlFirst_atU c t d k σ
  let B := circularPressureCubicCurlFirst_atUV c t d k σ -
    circularPressureDerivedAlgebraicRow c t d k σ - A
  A + 3*d*B/2

theorem circularPressureDerivedDifferentialRow_eq (c t d k σ : ℂ) :
    circularPressureDerivedDifferentialRow c t d k σ =
      (-7560*c^2-19656*c*d^2-43458*c-3969*d^4-9747*d^2+3024*t-22802)/567*k +
      d*(465696*c^2+10584*c*d^2-59556*c-24444*d^2+42336*t-287395)/5292*σ := by
  obtain ⟨hA, hB⟩ := circularPressureCubicCurlFirst_rays c t d k σ
  unfold circularPressureDerivedDifferentialRow
  rw [hB, hA]
  ring


set_option maxHeartbeats 400000 in
private theorem pressureCubicShapeFirst_order (c t d k σ : ℂ) :
    (pressureCubicShapeFirst c t d k σ).VanishesBelow 3 := by
  have hu : (uPoly : DiskPolynomial FirstShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial FirstShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have h30 (a : FirstShapeJet) : VanishesBelow 3 (C a*uPoly^3) :=
    vanishesBelow_of_homogeneous ((hu.pow 3).C_mul a)
  have h21 (a : FirstShapeJet) : VanishesBelow 3 (C a*uPoly^2*vPoly) :=
    vanishesBelow_of_homogeneous (((hu.pow 2).C_mul a).mul hv)
  have h12 (a : FirstShapeJet) : VanishesBelow 3 (C a*uPoly*vPoly^2) :=
    vanishesBelow_of_homogeneous (((hu.C_mul a).mul (hv.pow 2)))
  have h03 (a : FirstShapeJet) : VanishesBelow 3 (C a*vPoly^3) :=
    vanishesBelow_of_homogeneous ((hv.pow 3).C_mul a)
  have hx (a b c e : FirstShapeJet) :
      VanishesBelow 3 (C a*uPoly^3+C b*uPoly^2*vPoly+C c*uPoly*vPoly^2+C e*vPoly^3) :=
    (((h30 a).add (h21 b)).add (h12 c)).add (h03 e)
  have hy (b c e : FirstShapeJet) :
      VanishesBelow 3 (C b*uPoly^2*vPoly+C c*uPoly*vPoly^2+C e*vPoly^3) :=
    ((h21 b).add (h12 c)).add (h03 e)
  intro i
  fin_cases i
  · exact ⟨hx _ _ _ _, hx _ _ _ _⟩
  · exact ⟨hy _ _ _, hy _ _ _⟩
  · exact ⟨hx _ _ _ _, hx _ _ _ _⟩

private theorem leadingBinormalLine_cubicPitch (c d k σ : ℂ) :
    let w := zeroJet (1/3)
    let a := jet 1 (-k)
    let b := jet 0 σ
    let cv := jet 1 k
    homogeneousComponent 1
        ((circularPressureFirstShape c d k σ).fieldLine 1 (curvature k) (torsion d σ) (cubicPitch c) 1) =
      C (angleJet d b + torsion d σ*a + w*cv) * uPoly +
        C (angleJet d cv - w*b) * vPoly := by
  dsimp only []
  rw [← leadingBinormalLine]
  let q := circularPressureFirstShape c d k σ
  let R := C (zeroJet (-(5292*c^2+8127*c+5513)/2646))*(uPoly^2+vPoly^2)
  let p := uPoly * q.partial 1 1 - vPoly * q.partial 0 1
  have hR : VanishesBelow 2 R := by
    have hu : (uPoly : DiskPolynomial FirstShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
    have hv : (vPoly : DiskPolynomial FirstShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
    exact vanishesBelow_of_homogeneous (((hu.pow 2).add (hv.pow 2)).C_mul _)
  have hRP : homogeneousComponent 1 (R*p) = 0 :=
    (hR.mul (vanishesBelow_zero p)).homogeneousComponent_eq_zero (by decide)
  simp only [DiskJetData.fieldLine, DiskJetData.fieldLineChange, Pi.add_apply,
    show cubicPitch c = pitch + R from rfl, add_mul]
  change homogeneousComponent 1 (((![0, 0, C 1] : ShapeVector FirstShapeJet) 1) +
    (q.toroidalChange 1 (curvature k) (torsion d σ) 1 + (pitch*p+R*p))) = _
  rw [map_add, map_add, map_add, hRP, add_zero]
  rw [map_add, map_add]

private theorem circularPressureCubicFirstShape_onlyHigher (c t d k σ : ℂ) :
    ∃ rest : DiskJetData FirstShapeJet, rest.VanishesBelow 2 ∧
      circularPressureCubicFirstShape c t d k σ = circularPressureFirstShape c d k σ + rest := by
  let h := jet 0 ((3/2)*F01 c d k σ)
  refine ⟨freeBinormalData 0 h (angleJet d h) + pressureCubicShapeFirst c t d k σ,
    (freeBinormalData_order 0 h (angleJet d h)).add ((pressureCubicShapeFirst_order c t d k σ).mono (by decide)), ?_⟩
  unfold circularPressureCubicFirstShape
  apply DiskJetData.add_assoc

/-- The two retained degree-three covariant equations of the particular modal shape
with a free cubic binormal coefficient and a higher transverse extension. -/
def circularPressureRawCubicRows (c t d k σ h : ℂ) (r : DiskJetData FirstShapeJet) : Prop :=
  let q := (circularPressureCubicFirstShape c t d k σ +
      freeBinormalData 1 (jet 0 h) (angleJet d (jet 0 h))) + r
  homogeneousComponent 3 (q.rawCovariant 1 (curvature k) (torsion d σ) (cubicPitch c) (rhsU c) 0) = 0 ∧
  homogeneousComponent 3 (q.rawCovariant 1 (curvature k) (torsion d σ) (cubicPitch c) (rhsV c) 1) = 0

/-- The two cubic obstructions are forced by the degree-three covariant rows
of the particular modal shape with a cubic free binormal term and any shape
extension of transverse degree at least four. -/
theorem circularPressureDerivedCubicRows_necessary (c t d k σ h : ℂ) (r : DiskJetData FirstShapeJet)
    (hHigh : r.VanishesBelow 4)
    (hRows : circularPressureRawCubicRows c t d k σ h r) :
    circularPressureDerivedDifferentialRow c t d k σ = 0 ∧
      circularPressureDerivedAlgebraicRow c t d k σ = 0 := by
  let q := circularPressureCubicFirstShape c t d k σ
  let a := jet 1 (-k)
  let b := jet 0 σ
  let cv := jet 1 k
  let cv' := angleJet d cv
  let w := zeroJet (1/3)
  let wpoly := cubicPitch c
  let vfree := jet 0 h
  let vfree' := angleJet d vfree
  let p := angleJet d b + torsion d σ*a + w*cv
  obtain ⟨rest, hrest, hq⟩ := circularPressureCubicFirstShape_onlyHigher c t d k σ
  change q = circularPressureFirstShape c d k σ + rest at hq
  have hq₁ : q.VanishesBelow 1 := by
    rw [hq]
    exact (firstShape_order c d k σ).add (hrest.mono (by decide))
  have hw : wpoly.coeff 0 = w := by change constantCoeff wpoly = w; simp [wpoly, cubicPitch, pitch, w, uPoly, vPoly]
  have hu₀ : (q.partial 0 0).coeff 0 = a := by
    rw [hq, DiskJetData.partial_axis_add hrest]
    change constantCoeff ((circularPressureFirstShape c d k σ).partial 0 0) = a
    simp [a, DiskJetData.partial, circularPressureFirstShape, pderiv_X, uPoly, vPoly]
  have hu₁ : (q.partial 0 1).coeff 0 = b := by
    rw [hq, DiskJetData.partial_axis_add hrest]
    change constantCoeff ((circularPressureFirstShape c d k σ).partial 0 1) = b
    simp [b, DiskJetData.partial, circularPressureFirstShape, pderiv_X, uPoly, vPoly]
  have hv₀ : (q.partial 1 0).coeff 0 = 0 := by
    rw [hq, DiskJetData.partial_axis_add hrest]
    change constantCoeff ((circularPressureFirstShape c d k σ).partial 1 0) = 0
    simp [DiskJetData.partial, circularPressureFirstShape, pderiv_X, uPoly, vPoly]
  have hv₁ : (q.partial 1 1).coeff 0 = cv := by
    rw [hq, DiskJetData.partial_axis_add hrest]
    change constantCoeff ((circularPressureFirstShape c d k σ).partial 1 1) = cv
    simp [cv, DiskJetData.partial, circularPressureFirstShape, pderiv_X, uPoly, vPoly]
  have hD₁ : homogeneousComponent 1 (q.fieldLine 1 (curvature k) (torsion d σ) wpoly 1) =
      C p * uPoly + C (cv' - w*b) * vPoly := by
    rw [hq, DiskJetData.fieldLine_add]
    simp only [Pi.add_apply, map_add,
      (hrest.fieldLineChange 1 (curvature k) (torsion d σ) wpoly 1).homogeneousComponent_eq_zero (show 1 < 2 by decide), add_zero]
    exact leadingBinormalLine_cubicPitch c d k σ
  have hc := curlRow_freeBinormal_of_rawRows q r 1 a b cv cv' w vfree vfree' p 1
    (curvature k) (torsion d σ) wpoly (rhsU c) (rhsV c) hq₁
    hHigh hw hu₀ hu₁ hv₀ hv₁ hD₁ hRows.1 hRows.2
  have hV := congrArg (fun P : DiskPolynomial FirstShapeJet =>
    (eval (![0, 1] : Fin 2 → FirstShapeJet) P).snd) hc
  have hEa : circularPressureDerivedAlgebraicRow c t d k σ = 0 := by
    simpa [circularPressureDerivedAlgebraicRow, q, wpoly, uPoly, vPoly] using hV
  refine ⟨?_, hEa⟩
  have hU := congrArg (fun P : DiskPolynomial FirstShapeJet =>
    (eval (![1, 0] : Fin 2 → FirstShapeJet) P).snd) hc
  have hUV := congrArg (fun P : DiskPolynomial FirstShapeJet =>
    (eval (![1, 1] : Fin 2 → FirstShapeJet) P).snd) hc
  simp [uPoly, vPoly, cv, cv', w, b, vfree', vfree, angleJet, zeroJet,
    jet_fst, jet_snd, jet_fst_ofNat, jet_snd_ofNat, op_smul_eq_smul, smul_eq_mul] at hU hUV
  have hU' : circularPressureCubicCurlFirst_atU c t d k σ + 3*d*h = 0 := by
    unfold circularPressureCubicCurlFirst_atU circularPressureCubicCurlFirst
    linear_combination hU
  have hUV' : circularPressureCubicCurlFirst_atUV c t d k σ + 3*d*h-2*h = 0 := by
    unfold circularPressureCubicCurlFirst_atUV circularPressureCubicCurlFirst
    linear_combination hUV
  unfold circularPressureDerivedDifferentialRow
  linear_combination (1-3*d/2)*hU' + (3*d/2)*hUV' - (3*d/2)*hEa


end
end GarrenBoozer.Pressure
