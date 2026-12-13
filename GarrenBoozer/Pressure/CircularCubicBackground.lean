import GarrenBoozer.NearAxis.ClosureCoefficients
import GarrenBoozer.NearAxis.PressureParticular
import GarrenBoozer.NearAxis.StaticShapeLayers
import GarrenBoozer.NearAxis.PressureStrengthJet
import GarrenBoozer.Generic.CircularEvaluator

/-! Cubic coefficient extraction on the static reflection-symmetric circular
pressure branch. The two retained curl coefficients determine the remaining
circular background parameters after solving the quadratic equation. -/

namespace GarrenBoozer.Pressure

open NearAxis Generic MvPolynomial Matrix

noncomputable section

/- The degree solver only tags the monomials left by ring normalization.
The projection itself is Mathlib's homogeneous component. -/
private class DiskDegree (p : DiskPolynomial ℝ) (n : outParam ℕ) where
  homogeneous : p.IsHomogeneous n

local instance (a : ℝ) : DiskDegree (C a) 0 := ⟨isHomogeneous_C _ _⟩
local instance (i : Fin 2) : DiskDegree (X i) 1 := ⟨isHomogeneous_X _ _⟩
local instance : DiskDegree (1 : DiskPolynomial ℝ) 0 := ⟨isHomogeneous_one _ _⟩
local instance (a : ℕ) : DiskDegree ((a : ℕ) : DiskPolynomial ℝ) 0 := by
  rw [← map_natCast C a]
  infer_instance
local instance {a : ℕ} [a.AtLeastTwo] : DiskDegree (ofNat(a) : DiskPolynomial ℝ) 0 := by
  change DiskDegree ((a : ℕ) : DiskPolynomial ℝ) 0
  infer_instance
local instance (p q : DiskPolynomial ℝ) {a b : ℕ} [DiskDegree p a] [DiskDegree q b] :
    DiskDegree (p * q) (a + b) :=
  ⟨(DiskDegree.homogeneous (p := p)).mul (DiskDegree.homogeneous (p := q))⟩
local instance (p : DiskPolynomial ℝ) {a : ℕ} [DiskDegree p a] (k : ℕ) :
    DiskDegree (p ^ k) (a * k) :=
  ⟨(DiskDegree.homogeneous (p := p)).pow _⟩

private theorem projectCircleMonomial (k : ℕ) (p : DiskPolynomial ℝ)
    {n : ℕ} [DiskDegree p n] :
    homogeneousComponent k p = if k = n then p else 0 :=
  homogeneousComponent_of_mem (DiskDegree.homogeneous (p := p))

private def staticCircleShape
    (x20 x02 y11 z21 z03 x30 x12 y21 y03 : ℝ) : DiskJetData ℝ :=
  ⟨![uPoly + C x20 * uPoly^2 + C x02 * vPoly^2 + C x30 * uPoly^3 + C x12 * uPoly * vPoly^2,
     vPoly + C y11 * uPoly * vPoly + C y21 * uPoly^2 * vPoly + C y03 * vPoly^3,
     C z21 * uPoly^2 * vPoly + C z03 * vPoly^3], 0⟩

private def staticCirclePitch (w shear : ℝ) : DiskPolynomial ℝ :=
  C w + C shear * (uPoly^2 + vPoly^2)

private def staticCircleT (T20 T02 : ℝ) : DiskPolynomial ℝ :=
  1 - 2 * uPoly + C T20 * uPoly^2 + C T02 * vPoly^2

private def staticCircleBeta (β1 β11 : ℝ) : DiskPolynomial ℝ :=
  C β1 * vPoly + C β11 * uPoly * vPoly

private def staticCircleCovariantU (w β1 β11 T20 T02 : ℝ) : DiskPolynomial ℝ :=
  staticCircleT T20 T02 * (staticCircleBeta β1 β11 * uPoly - C w * vPoly)

private def staticCircleCovariantV (w β1 β11 T20 T02 : ℝ) : DiskPolynomial ℝ :=
  staticCircleT T20 T02 * (staticCircleBeta β1 β11 * vPoly + C w * uPoly)

private def staticCircleMetricThree (S30 S12 : ℝ) : DiskPolynomial ℝ :=
  C S30 * uPoly^3 + C S12 * uPoly * vPoly^2

private theorem circle_covariantU_two
    (a b c z h d e f g w shear β1 β11 T20 T02 : ℝ) :
    homogeneousComponent 2 ((staticCircleShape a c b z h d e f g).rawCovariant
      1 1 0 (staticCirclePitch w shear) (staticCircleCovariantU w β1 β11 T20 T02) 0) =
    C (-4*a*w + b*w - β1 + 2*c*w - 2*w + 2*z) * uPoly * vPoly := by
  conv_lhs =>
    arg 2
    simp [staticCircleShape, staticCirclePitch, staticCircleCovariantU, staticCircleT,
      staticCircleBeta, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      dotProduct, Fin.sum_univ_three, uPoly, vPoly, pderiv_X]
    ring_nf
  simp only [map_add, map_sub, map_neg, map_zero, projectCircleMonomial, Nat.reduceMul,
    Nat.reduceAdd, ↓reduceIte]
  norm_num [map_mul, map_add, map_sub, map_neg, map_ofNat, map_pow, uPoly, vPoly]
  ring

private theorem circle_covariantV_two
    (a b c z h d e f g w shear β1 β11 T20 T02 : ℝ) :
    homogeneousComponent 2 ((staticCircleShape a c b z h d e f g).rawCovariant
      1 1 0 (staticCirclePitch w shear) (staticCircleCovariantV w β1 β11 T20 T02) 1) =
    C (2*b*w + 2*w + z) * uPoly^2 + C (-b*w - β1 - 2*c*w + 3*h) * vPoly^2 := by
  conv_lhs =>
    arg 2
    simp [staticCircleShape, staticCirclePitch, staticCircleCovariantV, staticCircleT,
      staticCircleBeta, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      dotProduct, Fin.sum_univ_three, uPoly, vPoly, pderiv_X]
    ring_nf
  simp only [map_add, map_sub, map_neg, map_zero, projectCircleMonomial, Nat.reduceMul,
    Nat.reduceAdd, ↓reduceIte]
  norm_num [map_mul, map_add, map_sub, map_neg, map_ofNat, map_pow, uPoly, vPoly]
  ring

set_option maxRecDepth 3072 in
private theorem circle_metric_three
    (a b c z h d e f g w shear S30 S12 : ℝ) :
    homogeneousComponent 3 ((staticCircleShape a c b z h d e f g).rawMetric
      1 1 0 (staticCirclePitch w shear) (staticCircleMetricThree S30 S12)) =
    C (2*a + 2*b*w^2 - 2*d - S30 + 2*w*z) * uPoly^3 +
      C (4*a*w^2 - 2*b*w^2 - 4*c*w^2 + 2*c - 2*e + 6*h*w - S12 - 4*w*z) *
        uPoly * vPoly^2 := by
  conv_lhs =>
    arg 2
    simp [staticCircleShape, staticCirclePitch, staticCircleMetricThree, DiskJetData.rawMetric,
      DiskJetData.fieldLine, DiskJetData.fieldLineChange, DiskJetData.toroidalChange,
      DiskJetData.partial, dotProduct, Fin.sum_univ_three, uPoly, vPoly, pderiv_X]
    ring_nf
  simp only [map_add, map_sub, map_neg, map_zero, projectCircleMonomial, Nat.reduceMul,
    Nat.reduceAdd, ↓reduceIte]
  norm_num [map_mul, map_add, map_sub, map_neg, map_ofNat, map_pow, uPoly, vPoly]
  ring

private theorem circle_jacobian_two (a b c z h d e f g T20 T02 : ℝ) :
    homogeneousComponent 2 ((staticCircleShape a c b z h d e f g).rawJacobian
      1 1 0 (staticCircleT T20 T02)) =
    C (2*a*b - 3*a - b + 3*d + f - T20) * uPoly^2 +
      C (-2*b*c - c + e + 3*g - T02) * vPoly^2 := by
  conv_lhs =>
    arg 2
    simp [staticCircleShape, staticCircleT, DiskJetData.rawJacobian, DiskJetData.toroidalTangent,
      DiskJetData.toroidalChange, DiskJetData.partial, dotProduct, Fin.sum_univ_three,
      cross_apply, uPoly, vPoly, pderiv_X]
    ring_nf
  simp only [map_add, map_sub, map_neg, map_zero, projectCircleMonomial, Nat.reduceMul,
    Nat.reduceAdd, ↓reduceIte]
  norm_num [map_mul, map_add, map_sub, map_neg, map_ofNat, map_pow, uPoly, vPoly]
  ring

private theorem circle_covariantU_three
    (a b c z h d e f g w shear β1 β11 T20 T02 : ℝ) :
    homogeneousComponent 3 ((staticCircleShape a c b z h d e f g).rawCovariant
      1 1 0 (staticCirclePitch w shear) (staticCircleCovariantU w β1 β11 T20 T02) 0) =
    C (-shear - 4*a^2*w + 4*a*c*w + b^2*w + 2*β1 - β11 - 6*d*w +
      2*e*w + 2*f*w + T20*w - z) * uPoly^2 * vPoly +
    C (-shear - b^2*w - 2*e*w + h + T02*w) * vPoly^3 := by
  conv_lhs =>
    arg 2
    simp [staticCircleShape, staticCirclePitch, staticCircleCovariantU, staticCircleT,
      staticCircleBeta, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      dotProduct, Fin.sum_univ_three, uPoly, vPoly, pderiv_X]
    ring_nf
  simp only [map_add, map_sub, map_neg, map_zero, projectCircleMonomial, Nat.reduceMul,
    Nat.reduceAdd, ↓reduceIte]
  norm_num [map_mul, map_add, map_sub, map_neg, map_ofNat, map_pow, uPoly, vPoly]
  ring

private theorem circle_covariantV_three
    (a b c z h d e f g w shear β1 β11 T20 T02 : ℝ) :
    homogeneousComponent 3 ((staticCircleShape a c b z h d e f g).rawCovariant
      1 1 0 (staticCirclePitch w shear) (staticCircleCovariantV w β1 β11 T20 T02) 1) =
    C (shear + b^2*w + 2*f*w - T20*w - z) * uPoly^3 +
    C (shear - 4*a*c*w - b^2*w + 2*β1 - β11 + 4*c^2*w -
      2*e*w - 2*f*w + 6*g*w - 3*h - T02*w) * uPoly * vPoly^2 := by
  conv_lhs =>
    arg 2
    simp [staticCircleShape, staticCirclePitch, staticCircleCovariantV, staticCircleT,
      staticCircleBeta, DiskJetData.rawCovariant, DiskJetData.fieldLine,
      DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
      dotProduct, Fin.sum_univ_three, uPoly, vPoly, pderiv_X]
    ring_nf
  simp only [map_add, map_sub, map_neg, map_zero, projectCircleMonomial, Nat.reduceMul,
    Nat.reduceAdd, ↓reduceIte]
  norm_num [map_mul, map_add, map_sub, map_neg, map_ofNat, map_pow, uPoly, vPoly]
  ring

private theorem circle_curl_three
    (a b c z h d e f g w shear β1 β11 T20 T02 : ℝ) :
    (staticCircleShape a c b z h d e f g).curlRow 3 1 1 0
      (staticCirclePitch w shear) (staticCircleCovariantU w β1 β11 T20 T02)
      (staticCircleCovariantV w β1 β11 T20 T02) =
    C (4*shear + 4*a^2*w - 4*a*c*w + 2*b^2*w + 4*f*w + 6*d*w -
      2*e*w - 4*T20*w - 2*z - 2*β1 + β11) * uPoly^2 +
    C (4*shear - 4*a*c*w + 2*b^2*w + 2*β1 - β11 + 4*c^2*w +
      4*e*w - 2*f*w + 6*g*w - 6*h - 4*T02*w) * vPoly^2 := by
  unfold DiskJetData.curlRow
  rw [circle_covariantU_three, circle_covariantV_three]
  have dNat (j : Fin 2) {n : ℕ} [n.AtLeastTwo] :
      pderiv j (ofNat(n) : DiskPolynomial ℝ) = 0 :=
    (pderiv j).map_natCast n
  simp [transverseCurl, pderiv_X, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, dNat]
  ring

private def axisTwist : ℝ := 1/3
private def meanStrengthTwo : ℝ := 661/252
private def normalTwenty (c : ℝ) : ℝ := c + 43/28
private def normalZeroTwo (c : ℝ) : ℝ := 71/28 - c
private def binormalEleven (c : ℝ) : ℝ := -2*c - 57/14
private def betaOne : ℝ := 12/7
private def betaEleven (c : ℝ) : ℝ := 3*(4*c - 3)/7
private def leftTTwo (c : ℝ) : ℝ := 3 - 2*(meanStrengthTwo+c) + 1/7
private def rightTTwo (c : ℝ) : ℝ := -2*(meanStrengthTwo-c) + 1/7
private def leftMetricThree (c b30 : ℝ) : ℝ :=
  -4 + 6*(meanStrengthTwo+c) - 2*b30 - 4/7
private def rightMetricThree (c t : ℝ) : ℝ :=
  6*(meanStrengthTwo-c) - 2*t - 4/7

private def circleH₂ : DiskPolynomial ℝ :=
  C (1/7) * (uPoly^2 + vPoly^2)

private def circleB₂ (c : ℝ) : DiskPolynomial ℝ :=
  C (meanStrengthTwo+c) * uPoly^2 + C (meanStrengthTwo-c) * vPoly^2

private def circleB₃ (t b30 : ℝ) : DiskPolynomial ℝ :=
  C b30 * uPoly^3 + C t * uPoly * vPoly^2

/-- Field-strength data of the normalized pressure reference through degree three. -/
def circularPressureStrength (c t b30 : ℝ) : DiskPolynomial ℝ :=
  1 + uPoly + circleB₂ c + circleB₃ t b30

/-- The metric target is the cubic expansion of the square of H over b. -/
def circularPressureMetric (c t b30 : ℝ) : DiskPolynomial ℝ :=
  1 - 2*uPoly + (3*uPoly^2 - 2*circleB₂ c + 2*circleH₂) +
    (-4*uPoly^3 + 6*uPoly*circleB₂ c - 2*circleB₃ t b30 - 4*uPoly*circleH₂)

private theorem jetEqFromHomogeneousComponents {n : ℕ} {p q : DiskPolynomial ℝ}
    (h : ∀ k ≤ n, homogeneousComponent k p = homogeneousComponent k q) : JetEq n p q := by
  intro d hd
  have hd' := congrArg (fun p : DiskPolynomial ℝ => p.coeff d) (h d.degree hd)
  simpa [coeff_homogeneousComponent] using hd'

/-- Exact verification of the metric target through the required cubic order. -/
theorem circularPressureMetric_valid (c t b30 : ℝ) :
    JetEq 3 ((circularPressureStrength c t b30)^2 * circularPressureMetric c t b30)
      ((1 + circleH₂)^2) := by
  let x : DiskPolynomial ℝ := uPoly
  let y := circleB₂ c
  let z := circleB₃ t b30
  let h := circleH₂
  have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hx : VanishesBelow 1 x := vanishesBelow_of_homogeneous hu
  have hy : VanishesBelow 2 y := vanishesBelow_of_homogeneous
    (((hu.pow 2).C_mul _).add ((hv.pow 2).C_mul _))
  have hz : VanishesBelow 3 z := vanishesBelow_of_homogeneous
    (((hu.pow 3).C_mul _).add ((hu.C_mul _).mul (hv.pow 2)))
  have hh : VanishesBelow 2 h := vanishesBelow_of_homogeneous
    (((hu.pow 2).add (hv.pow 2)).C_mul _)
  let r := y + z
  let s := x + r
  have hr : VanishesBelow 2 r := hy.add (hz.mono (by decide))
  have hs : VanishesBelow 1 s := hx.add (hr.mono (by decide))
  let inverseSquare := 1 - 2*s + 3*s^2 - 4*s^3
  let remainder := 6*(x*z) + 3*(r*r) - 4*(r*(s*s+s*x+x*x))
  let quadraticTail := -(2*r) + (s*s)*(3-4*s)
  have hr4 : VanishesBelow 4 remainder :=
    (((hx.mul hz).mul_left _).add ((hr.mul hr).mul_left _)).sub
      ((hr.mul (((hs.mul hs).add (hs.mul hx)).add (hx.mul hx))).mul_left _)
  have hq2 : VanishesBelow 2 quadraticTail :=
    (VanishesBelow.zero 2 |>.sub (hr.mul_left (2 : DiskPolynomial ℝ)) |>.add
      ((hs.mul hs).mul (vanishesBelow_zero _))) |> fun hp => by
        simpa only [zero_sub] using hp
  let tail := remainder + 2*(h*quadraticTail) + h*h*inverseSquare
  have ht4 : VanishesBelow 4 tail :=
    (hr4.add ((hh.mul hq2).mul_left _)).add ((hh.mul hh).mul (vanishesBelow_zero _))
  have hs4 : VanishesBelow 4 (s^4) := by
    rw [show s^4 = (s*s)*(s*s) by ring]
    exact (hs.mul hs).mul (hs.mul hs)
  have he : (circularPressureStrength c t b30)^2 * circularPressureMetric c t b30 -
      (1 + circleH₂)^2 =
      0 - (1+s)^2*tail - (s^4*(5+4*s))*(1+h)^2 := by
    dsimp [circularPressureStrength, circularPressureMetric, x, y, z, h, r, s,
      tail, remainder, quadraticTail, inverseSquare]
    ring
  have hv4 : VanishesBelow 4 (0 - (1+s)^2*tail - (s^4*(5+4*s))*(1+h)^2) :=
    ((VanishesBelow.zero 4).sub (ht4.mul_left _)).sub
      ((hs4.mul (vanishesBelow_zero _)).mul (vanishesBelow_zero _))
  intro d hd
  have hd' := hv4 d (by omega)
  rw [← he, coeff_sub] at hd'
  exact sub_eq_zero.mp hd'

theorem circularPressureMetric_cubicPart (c t b30 : ℝ) :
    homogeneousComponent 3 (circularPressureMetric c t b30) =
      staticCircleMetricThree (leftMetricThree c b30) (rightMetricThree c t) := by
  unfold circularPressureMetric circleB₂ circleB₃ circleH₂ staticCircleMetricThree
  simp only [uPoly, vPoly]
  conv_lhs =>
    arg 2
    simp only [map_add, map_sub]
    ring_nf
  simp only [map_add, map_sub, projectCircleMonomial, Nat.reduceMul,
    Nat.reduceAdd, ↓reduceIte]
  unfold leftMetricThree rightMetricThree
  norm_num [map_add, map_sub, map_mul, map_neg]
  rw [show (4/7 : ℝ) = 4 * (1/7) by ring, C.map_mul]
  simp only [map_ofNat]
  ring

set_option maxRecDepth 3072 in
/-- The quadratic target T has the prescribed coefficient in the covariant
rows. Its third-order coefficient is unnecessary because those rows have a
vanishing constant covector. -/
theorem circularPressureT_valid (c t b30 : ℝ) :
    JetEq 2 ((circularPressureStrength c t b30)^2 * staticCircleT (leftTTwo c) (rightTTwo c))
      (1 + circleH₂) := by
  apply jetEqFromHomogeneousComponents
  intro k hk
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases_k with rfl | rfl | rfl
  all_goals
    unfold circularPressureStrength staticCircleT circleB₂ circleB₃ circleH₂
      leftTTwo rightTTwo
    simp only [uPoly, vPoly, map_add, map_sub, map_mul, map_ofNat, map_neg]
    conv_lhs => arg 2; ring_nf
    conv_rhs => arg 2; ring_nf
    simp only [map_add, map_sub, map_neg, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte,
      projectCircleMonomial]
    norm_num <;> ring

/-- The radial covariant coefficient used in the static circle calculations
is the pressure particular with the two flux means set to zero. -/
theorem circularPressureBeta_valid (c : ℝ) :
    staticCircleBeta betaOne (betaEleven c) =
      pressureBetaParticular 1 c 0 (-1/7) axisTwist 0 0 := by
  norm_num [staticCircleBeta, betaOne, betaEleven, pressureBetaParticular, axisTwist]
  ring_nf

private def tangentTwentyOne (c : ℝ) : ℝ :=
  -2 * binormalEleven c * axisTwist - 2 * axisTwist
private def tangentZeroThree (c : ℝ) : ℝ :=
  (binormalEleven c * axisTwist + betaOne + 2 * normalZeroTwo c * axisTwist) / 3
private def normalThirty (c b30 : ℝ) : ℝ :=
  (2 * normalTwenty c + 2 * binormalEleven c * axisTwist^2 -
    leftMetricThree c b30 + 2 * axisTwist * tangentTwentyOne c) / 2
private def normalTwelve (c t : ℝ) : ℝ :=
  (4 * normalTwenty c * axisTwist^2 - 2 * binormalEleven c * axisTwist^2 -
    4 * normalZeroTwo c * axisTwist^2 + 2 * normalZeroTwo c +
    6 * tangentZeroThree c * axisTwist - rightMetricThree c t -
    4 * axisTwist * tangentTwentyOne c) / 2
private def binormalTwentyOne (c b30 : ℝ) : ℝ :=
  -2 * normalTwenty c * binormalEleven c + 3 * normalTwenty c + binormalEleven c -
    3 * normalThirty c b30 + leftTTwo c
private def binormalZeroThree (c t : ℝ) : ℝ :=
  (2 * binormalEleven c * normalZeroTwo c + normalZeroTwo c -
    normalTwelve c t + rightTTwo c) / 3

/-- The particular static cubic shape with no pure u³ binormal term.
The input mean strength is the value obtained in the quadratic stage. -/
def circularPressureCubicShape (c t b30 : ℝ) : DiskJetData ℝ :=
  staticCircleShape (normalTwenty c) (normalZeroTwo c) (binormalEleven c)
    (tangentTwentyOne c) (tangentZeroThree c)
    (normalThirty c b30) (normalTwelve c t) (binormalTwentyOne c b30) (binormalZeroThree c t)

/-- Coefficient equations used to obtain the particular cubic shape.
The metric right-hand side is its homogeneous cubic part. -/
theorem circularPressureCubicShape_triangularRows (c t b30 shear : ℝ) :
    let p := circularPressureCubicShape c t b30
    let w := axisTwist
    let pitch := staticCirclePitch w shear
    let A := staticCircleCovariantU w betaOne (betaEleven c) (leftTTwo c) (rightTTwo c)
    let C₂ := staticCircleCovariantV w betaOne (betaEleven c) (leftTTwo c) (rightTTwo c)
    homogeneousComponent 2 (p.rawCovariant 1 1 0 pitch A 0) = 0 ∧
    homogeneousComponent 2 (p.rawCovariant 1 1 0 pitch C₂ 1) = 0 ∧
    homogeneousComponent 3 (p.rawMetric 1 1 0 pitch
      (staticCircleMetricThree (leftMetricThree c b30) (rightMetricThree c t))) = 0 ∧
    homogeneousComponent 2 (p.rawJacobian 1 1 0 (staticCircleT (leftTTwo c) (rightTTwo c))) = 0 := by
  dsimp only [circularPressureCubicShape]
  rw [circle_covariantU_two, circle_covariantV_two, circle_metric_three, circle_jacobian_two]
  simp only [normalTwenty, normalZeroTwo, binormalEleven, axisTwist, betaOne, betaEleven,
    tangentTwentyOne, tangentZeroThree, normalThirty, normalTwelve, binormalTwentyOne,
    binormalZeroThree, leftTTwo, rightTTwo, leftMetricThree, rightMetricThree, meanStrengthTwo]
  ring_nf
  simp

/-- The retained transverse curl of the particular cubic shape. -/
def circularPressureCubicCurl (c t b30 shear : ℝ) : DiskPolynomial ℝ :=
  (circularPressureCubicShape c t b30).curlRow 3 1 1 0 (staticCirclePitch axisTwist shear)
    (staticCircleCovariantU axisTwist betaOne (betaEleven c) (leftTTwo c) (rightTTwo c))
    (staticCircleCovariantV axisTwist betaOne (betaEleven c) (leftTTwo c) (rightTTwo c))

theorem circularPressureCubicCurl_coefficients (c t b30 shear : ℝ) :
    circularPressureCubicCurl c t b30 shear =
      C ((-5292*b30 + 28224*c^2 + 94500*c + 10584*shear - 1764*t + 76425)/2646) *
        uPoly^2 +
      C ((5292*b30 + 14112*c^2 - 29484*c + 10584*shear + 1764*t - 32321)/2646) *
        vPoly^2 := by
  rw [circularPressureCubicCurl, circularPressureCubicShape, circle_curl_three]
  simp only [normalTwenty, normalZeroTwo, binormalEleven, axisTwist, betaOne, betaEleven,
    tangentTwentyOne, tangentZeroThree, normalThirty, normalTwelve, binormalTwentyOne,
    binormalZeroThree, leftTTwo, rightTTwo, leftMetricThree, rightMetricThree, meanStrengthTwo]
  ring_nf

/-- The two cubic constant equations give the last two values in eq. (base). -/
theorem circularPressureCubicBackground_iff (c t b30 shear : ℝ) :
    circularPressureCubicCurl c t b30 shear = 0 ↔
      b30 = (7056*c^2+61992*c-1764*t+54373)/5292 ∧
      shear = -(5292*c^2+8127*c+5513)/2646 := by
  rw [circularPressureCubicCurl_coefficients]
  constructor
  · intro h
    have hu := congrArg (eval (![1, 0] : Fin 2 → ℝ)) h
    have hv := congrArg (eval (![0, 1] : Fin 2 → ℝ)) h
    simp [uPoly, vPoly] at hu hv
    constructor <;> linarith
  · rintro ⟨hb, hs⟩
    rw [hb, hs]
    ring_nf
    simp

/-- Scalar representatives for the static outward-pressure reference.
Their required orders are fixed by the normalized physical profiles. -/
def circularPressureReferenceJet (c t b30 shear : ℝ) : RetainedGeometricJet ℝ :=
  ⟨circularPressureCubicShape c t b30,1,1,0,staticCirclePitch axisTwist shear,
    staticCircleCovariantU axisTwist betaOne (betaEleven c) (leftTTwo c) (rightTTwo c),
    staticCircleCovariantV axisTwist betaOne (betaEleven c) (leftTTwo c) (rightTTwo c),
    circularPressureMetric c t b30,staticCircleT (leftTTwo c) (rightTTwo c)⟩

theorem circularPressureReferenceJet_static_shape (c t b30 shear : ℝ) :
    let p := circularPressureReferenceJet c t b30 shear
    p.data.VanishesBelow 1 ∧ p.data.toroidal = 0 ∧
      (∀ i, (p.data.shape i).totalDegree ≤ 3) ∧
      staticShapeCut 1 p.data = leadingPlanarEllipse 1 0 1 0 0 0 := by
  intro p
  have h₀ (i : Fin 3) : homogeneousComponent 0 (p.data.shape i) = 0 := by
    fin_cases i <;> change homogeneousComponent 0 _ = 0
    all_goals
      conv_lhs =>
        arg 2
        simp [p,circularPressureReferenceJet,circularPressureCubicShape,staticCircleShape,uPoly,vPoly]
        ring_nf
      simp only [map_add,map_zero,projectCircleMonomial,Nat.reduceMul,Nat.reduceAdd,
        ↓reduceIte,add_zero]
      norm_num
  have hOrder : p.data.VanishesBelow 1 := by
    intro i
    refine ⟨?_,VanishesBelow.zero 1⟩
    intro j hj
    have he := congrArg (fun z : DiskPolynomial ℝ => z.coeff j) (h₀ i)
    rw [coeff_homogeneousComponent,ite_eq_left (by omega : j.degree = 0)] at he
    simpa using he
  refine ⟨hOrder,rfl,?_,?_⟩
  · intro i
    have bound {r : DiskPolynomial ℝ} {n : ℕ} (hr : r.IsHomogeneous n) (hn : n ≤ 3) :
        r.totalDegree ≤ 3 := hr.totalDegree_le.trans hn
    have plus {r s : DiskPolynomial ℝ} (hr : r.totalDegree ≤ 3) (hs : s.totalDegree ≤ 3) :
        (r+s).totalDegree ≤ 3 := (totalDegree_add _ _).trans (max_le hr hs)
    have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
    have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
    fin_cases i
    · exact plus (plus (plus (plus (bound hu (by decide)) (bound ((hu.pow 2).C_mul _) (by decide)))
        (bound ((hv.pow 2).C_mul _) (by decide))) (bound ((hu.pow 3).C_mul _) (by decide)))
        (bound ((hu.C_mul _).mul (hv.pow 2)) (by decide))
    · exact plus (plus (plus (bound hv (by decide)) (bound ((hu.C_mul _).mul hv) (by decide)))
        (bound (((hu.pow 2).C_mul _).mul hv) (by decide))) (bound ((hv.pow 3).C_mul _) (by decide))
    · exact plus (bound (((hu.pow 2).C_mul _).mul hv) (by decide)) (bound ((hv.pow 3).C_mul _) (by decide))
  · apply staticShapeCut_one_eq_ellipse p.data hOrder
    all_goals
      conv_lhs =>
        arg 2
        simp [p,circularPressureReferenceJet,circularPressureCubicShape,staticCircleShape,uPoly,vPoly]
        ring_nf
      simp only [map_add,map_zero,projectCircleMonomial,Nat.reduceMul,Nat.reduceAdd,
        ↓reduceIte,zero_add,add_zero,map_one,one_mul,uPoly,vPoly]
      norm_num

private theorem circularPressureReferenceJet_lowCovariant (c t b30 shear : ℝ) (k : ℕ)
    (hk : k ≤ 1) (i : Fin 2) :
    let p := circularPressureReferenceJet c t b30 shear
    let rhs := ![p.covariantU,p.covariantV]
    homogeneousComponent k (p.data.rawCovariant 1 1 0 p.pitch (rhs i) i) = 0 := by
  intro p rhs
  have hCases : k = 0 ∨ k = 1 := by omega
  rcases hCases with rfl | rfl <;> fin_cases i
  all_goals
    conv_lhs =>
      arg 2
      simp [p,rhs,circularPressureReferenceJet,circularPressureCubicShape,staticCircleShape,
        staticCirclePitch,staticCircleCovariantU,staticCircleCovariantV,staticCircleT,staticCircleBeta,
        DiskJetData.rawCovariant,DiskJetData.fieldLine,DiskJetData.fieldLineChange,
        DiskJetData.toroidalChange,DiskJetData.partial,dotProduct,Fin.sum_univ_three,uPoly,vPoly,pderiv_X]
      ring_nf
    simp only [map_add,map_sub,map_neg,Nat.reduceMul,Nat.reduceAdd,↓reduceIte,projectCircleMonomial]
    norm_num <;> ring

private theorem circularPressureReferenceJet_lowJacobian (c t b30 shear : ℝ) (k : ℕ)
    (hk : k ≤ 1) :
    let p := circularPressureReferenceJet c t b30 shear
    homogeneousComponent k (p.data.rawJacobian 1 1 0 p.jacobian) = 0 := by
  intro p
  have hCases : k = 0 ∨ k = 1 := by omega
  rcases hCases with rfl | rfl
  all_goals
    conv_lhs =>
      arg 2
      simp [p,circularPressureReferenceJet,circularPressureCubicShape,staticCircleShape,staticCircleT,
        DiskJetData.rawJacobian,DiskJetData.toroidalTangent,DiskJetData.toroidalChange,
        DiskJetData.partial,cross_apply,dotProduct,Fin.sum_univ_three,uPoly,vPoly,pderiv_X]
      ring_nf
    simp only [map_add,map_sub,map_neg,Nat.reduceMul,Nat.reduceAdd,↓reduceIte,projectCircleMonomial]
    norm_num [normalTwenty,binormalEleven,map_ofNat]
  all_goals
    have hReal : (57/14 : ℝ) = 1+2*(43/28) := by norm_num
    have hc : (C (57/14 : ℝ) : DiskPolynomial ℝ) = 1+2*C (43/28 : ℝ) := by
      simpa only [map_add,map_mul,map_one,map_ofNat] using
        congrArg (C : ℝ →+* DiskPolynomial ℝ) hReal
    rw [hc]
    ring

set_option maxRecDepth 3072 in
private theorem circularPressureReferenceJet_lowMetric (c t b30 shear : ℝ) (k : ℕ)
    (hk : k ≤ 2) :
    let p := circularPressureReferenceJet c t b30 shear
    homogeneousComponent k (p.data.rawMetric 1 1 0 p.pitch p.metric) = 0 := by
  intro p
  let p₂ := staticCircleShape (normalTwenty c) (normalZeroTwo c) (binormalEleven c)
    0 0 0 0 0 0
  let r : DiskJetData ℝ :=
    ⟨![C (normalThirty c b30)*uPoly^3+C (normalTwelve c t)*uPoly*vPoly^2,
       C (binormalTwentyOne c b30)*uPoly^2*vPoly+C (binormalZeroThree c t)*vPoly^3,
       C (tangentTwentyOne c)*uPoly^2*vPoly+C (tangentZeroThree c)*vPoly^3],0⟩
  have hr : r.VanishesBelow 3 := by
    have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
    have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
    intro j
    refine ⟨vanishesBelow_of_homogeneous ?_,VanishesBelow.zero 3⟩
    fin_cases j
    · exact ((hu.pow 3).C_mul _).add ((hu.C_mul _).mul (hv.pow 2))
    · exact (((hu.pow 2).C_mul _).mul hv).add ((hv.pow 3).C_mul _)
    · exact (((hu.pow 2).C_mul _).mul hv).add ((hv.pow 3).C_mul _)
  have he : p₂+r = p.data := by
    apply congrArg₂ DiskJetData.mk _ (by simp [p,p₂,r,circularPressureReferenceJet,circularPressureCubicShape,
      staticCircleShape])
    funext j
    fin_cases j <;> simp [p,p₂,r,circularPressureReferenceJet,circularPressureCubicShape,staticCircleShape,
      add_assoc]
  have hm := (p₂.rawMetric_ignoreHigher (n := 2) r hr 1 1 0 p.pitch p.metric).homogeneous_eq hk
  rw [he] at hm
  rw [hm]
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  conv_lhs =>
    arg 2
    simp [p,p₂,circularPressureReferenceJet,staticCircleShape,staticCirclePitch,
      circularPressureMetric,circleB₂,circleB₃,circleH₂,DiskJetData.rawMetric,DiskJetData.fieldLine,
      DiskJetData.fieldLineChange,DiskJetData.toroidalChange,DiskJetData.partial,
      dotProduct,Fin.sum_univ_three,uPoly,vPoly,pderiv_X]
    ring_nf
  rcases hCases with rfl | rfl | rfl
  all_goals
    simp only [map_add,map_sub,map_neg,Nat.reduceMul,Nat.reduceAdd,↓reduceIte,projectCircleMonomial]
    norm_num [normalTwenty,normalZeroTwo,meanStrengthTwo,axisTwist]
  all_goals
    have hR₁ : (1/3 : ℝ)^2-2-(43/28)*2+(661/252)*2-(1/7)*2 = 0 := by norm_num
    have hR₂ : (1/3 : ℝ)^2+(661/252)*2-(1/7)*2-(71/28)*2 = 0 := by norm_num
    have h₁ : (C (1/3 : ℝ) : DiskPolynomial ℝ)^2-2-C (43/28 : ℝ)*2+
        C (661/252 : ℝ)*2-C (1/7 : ℝ)*2 = 0 := by
      simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using
        congrArg (C : ℝ →+* DiskPolynomial ℝ) hR₁
    have h₂ : (C (1/3 : ℝ) : DiskPolynomial ℝ)^2+C (661/252 : ℝ)*2-C (1/7 : ℝ)*2-
        C (71/28 : ℝ)*2 = 0 := by
      simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using
        congrArg (C : ℝ →+* DiskPolynomial ℝ) hR₂
    linear_combination (X 0)^2*h₁+(X 1)^2*h₂

/-- The explicit circular shape is compatible with its retained
scalar targets exactly when its two cubic curl coefficients vanish. -/
theorem circularPressureReferenceJet_compatible (c t b30 shear : ℝ)
    (hCurl : circularPressureCubicCurl c t b30 shear = 0) :
    (circularPressureReferenceJet c t b30 shear).Compatible := by
  let p := circularPressureReferenceJet c t b30 shear
  obtain ⟨hA₂,hV₂,hS₃,hJ₂⟩ := circularPressureCubicShape_triangularRows c t b30 shear
  have hs := circularPressureMetric_cubicPart c t b30
  have hS₃' : homogeneousComponent 3 (p.data.rawMetric 1 1 0 p.pitch p.metric) = 0 := by
    change homogeneousComponent 3 (p.data.fieldLine 1 1 0 p.pitch ⬝ᵥ
      p.data.fieldLine 1 1 0 p.pitch - circularPressureMetric c t b30) = 0
    rw [map_sub,hs]
    simpa [p,circularPressureReferenceJet,DiskJetData.rawMetric,map_sub,staticCircleMetricThree,
      projectCircleMonomial] using hS₃
  refine ⟨jetEqFromHomogeneousComponents ?_,jetEqFromHomogeneousComponents ?_,
    jetEqFromHomogeneousComponents ?_,jetEqFromHomogeneousComponents ?_,hCurl⟩
  · intro k hk
    rw [map_zero]
    by_cases h : k = 2
    · subst k
      exact hA₂
    · exact circularPressureReferenceJet_lowCovariant c t b30 shear k (by omega) 0
  · intro k hk
    rw [map_zero]
    by_cases h : k = 2
    · subst k
      exact hV₂
    · exact circularPressureReferenceJet_lowCovariant c t b30 shear k (by omega) 1
  · intro k hk
    rw [map_zero]
    by_cases h : k = 3
    · subst k
      exact hS₃'
    · exact circularPressureReferenceJet_lowMetric c t b30 shear k (by omega)
  · intro k hk
    rw [map_zero]
    by_cases h : k = 2
    · subst k
      exact hJ₂
    · exact circularPressureReferenceJet_lowJacobian c t b30 shear k (by omega)

private theorem jetEq_cancel_of_inverse {n : ℕ} {B Bi S T : DiskPolynomial ℝ}
    (hInv : JetEq n (Bi*B) 1) (h : JetEq n (B*S) (B*T)) :
    JetEq n S T := by
  have left : JetEq n (Bi*(B*S)) S := by
    simpa only [mul_assoc,one_mul] using hInv.mul (show JetEq n S S from fun _ _ => rfl)
  have right : JetEq n (Bi*(B*T)) T := by
    simpa only [mul_assoc,one_mul] using hInv.mul (show JetEq n T T from fun _ _ => rfl)
  have hm := (show JetEq n Bi Bi from fun _ _ => rfl).mul h
  intro i hi
  exact ((left i hi).symm.trans (hm i hi)).trans (right i hi)

/-- Both the explicit reference shape and the common circular evaluator
use the same scalar targets at the retained orders. -/
theorem circularPressureReferenceJet_targets (c t b30 shear : ℝ) :
    let x : CircularParameters ℝ := ⟨-1/7,1/3,1,c,t,0,0,0,0,0⟩
    let y : CircularCompletion ℝ := ⟨661/252,b30,shear⟩
    let P := circularTargets x y (RingHom.id ℝ)
    let p := circularPressureReferenceJet c t b30 shear
    p.pitch = P.pitch ∧ JetEq 2 p.jacobian P.jacobian ∧ JetEq 3 p.metric P.metric ∧
      JetEq 3 p.covariantU P.covariantU ∧ JetEq 3 p.covariantV P.covariantV := by
  intro x y P p
  let U : DiskPolynomial ℝ := uPoly
  let V : DiskPolynomial ℝ := vPoly
  let Q := circleB₂ c
  let Z := circleB₃ t b30
  let H := 1+circleH₂
  let B := (circularPressureStrength c t b30)^2
  let inv := 1-2*U+3*U^2-2*Q-4*U^3+6*U*Q-2*Z
  have hU : U.IsHomogeneous 1 := isHomogeneous_X _ _
  have hV : V.IsHomogeneous 1 := isHomogeneous_X _ _
  have hQ : VanishesBelow 2 Q := vanishesBelow_of_homogeneous
    (((hU.pow 2).C_mul _).add ((hV.pow 2).C_mul _))
  have hZ : VanishesBelow 3 Z := vanishesBelow_of_homogeneous
    (((hU.pow 3).C_mul _).add ((hU.C_mul _).mul (hV.pow 2)))
  have hb : B.coeff 0 ≠ 0 := by
    change constantCoeff B ≠ 0
    simp [B,circularPressureStrength,circleB₂,circleB₃,uPoly,vPoly]
  have hInv : JetEq 3 (transverseInverse 3 B) inv := by
    have he : B = (1+(U+Q+Z))^2 := by dsimp only [B,circularPressureStrength,U,Q,Z]; ring
    rw [he]
    exact cubic_inverse_square_jet U Q Z (vanishesBelow_of_homogeneous hU) hQ hZ
  have hi : JetEq 3 (inv*B) 1 := by
    have h := hInv.mul (show JetEq 3 B B from fun _ _ => rfl)
    intro i hi
    exact (h i hi).symm.trans (transverseInverse_correct 3 B hb i hi)
  have hW : x.w = axisTwist := by norm_num [x,CircularParameters.w,axisTwist]
  have hP : P =
      ⟨p.pitch,H*(H*inv),H*inv,
        H*inv*(staticCircleBeta betaOne (betaEleven c)*U-C axisTwist*V),
        H*inv*(staticCircleBeta betaOne (betaEleven c)*V+C axisTwist*U)⟩ := by
    dsimp only [P,circularTargets]
    rw [hW]
    simp only [p,circularPressureReferenceJet,staticCirclePitch,RingHom.id_apply,MvPolynomial.map_id,
      x,y,map_one,map_zero,zero_mul,mul_zero,add_zero,sub_zero,one_mul,U,V,Q,Z,H,inv,
      circleB₂,circleB₃,circleH₂,meanStrengthTwo,neg_div,map_neg,sub_neg_eq_add]
    have hβ : staticCircleBeta betaOne (betaEleven c) =
        pressureBetaParticular 1 c 0 (-(1/7)) axisTwist 0 0 := by
      simpa only [neg_div] using circularPressureBeta_valid c
    rw [← hβ]
    simp only [neg_mul,sub_neg_eq_add,axisTwist]
  have hOne : JetEq 3 (B*inv) 1 := by simpa only [mul_comm B inv] using hi
  have hJacB : JetEq 3 (B*(H*inv)) H := by
    have he : B*(H*inv) = H*(B*inv) := by ac_rfl
    rw [he]
    simpa only [mul_one] using (show JetEq 3 H H from fun _ _ => rfl).mul hOne
  have hMetB : JetEq 3 (B*(H*(H*inv))) (H^2) := by
    have he : B*(H*(H*inv)) = H^2*(B*inv) := by rw [pow_two]; ac_rfl
    rw [he]
    simpa only [mul_one] using (show JetEq 3 (H^2) (H^2) from fun _ _ => rfl).mul hOne
  have hJ' : JetEq 2 p.jacobian (H*inv) :=
    jetEq_cancel_of_inverse (fun j hj => hi j (by omega)) (fun j hj =>
      ((circularPressureT_valid c t b30) j hj).trans (hJacB j (by omega)).symm)
  have hS' : JetEq 3 p.metric (H*(H*inv)) :=
    jetEq_cancel_of_inverse hi (fun j hj =>
      ((circularPressureMetric_valid c t b30) j hj).trans (hMetB j hj).symm)
  have hA : VanishesBelow 1 (staticCircleBeta betaOne (betaEleven c)*U-C axisTwist*V) :=
    ((vanishesBelow_of_homogeneous hU).mul_left _).sub
      ((vanishesBelow_of_homogeneous hV).mul_left _)
  have hV' : VanishesBelow 1 (staticCircleBeta betaOne (betaEleven c)*V+C axisTwist*U) :=
    ((vanishesBelow_of_homogeneous hV).mul_left _).add
      ((vanishesBelow_of_homogeneous hU).mul_left _)
  rw [hP]
  exact ⟨rfl,hJ',hS',hJ'.mul_right_of_order hA,hJ'.mul_right_of_order hV'⟩

end
end GarrenBoozer.Pressure
