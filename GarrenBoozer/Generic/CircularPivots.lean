import GarrenBoozer.Generic.CircularEvaluator

/-! Evaluate the constant circular compatibility equations of the shared
polynomial evaluator on the ten-parameter chart. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private class CircularMonomialDegree (p : DiskPolynomial K) (n : outParam ℕ) where
  homogeneous : p.IsHomogeneous n

local instance (a : K) : CircularMonomialDegree (C a) 0 := ⟨isHomogeneous_C _ _⟩
local instance (i : Fin 2) : CircularMonomialDegree (X (R := K) i) 1 := ⟨isHomogeneous_X _ _⟩
local instance : CircularMonomialDegree (1 : DiskPolynomial K) 0 := ⟨isHomogeneous_one _ _⟩
local instance (a : ℕ) : CircularMonomialDegree ((a : ℕ) : DiskPolynomial K) 0 := by
  rw [← map_natCast C a]
  infer_instance
local instance {a : ℕ} [a.AtLeastTwo] : CircularMonomialDegree (ofNat(a) : DiskPolynomial K) 0 := by
  change CircularMonomialDegree ((a : ℕ) : DiskPolynomial K) 0
  infer_instance
local instance (p q : DiskPolynomial K) {a b : ℕ} [CircularMonomialDegree p a]
    [CircularMonomialDegree q b] : CircularMonomialDegree (p*q) (a+b) :=
  ⟨(CircularMonomialDegree.homogeneous (p := p)).mul (CircularMonomialDegree.homogeneous (p := q))⟩
local instance (p : DiskPolynomial K) {a : ℕ} [CircularMonomialDegree p a] (n : ℕ) :
    CircularMonomialDegree (p^n) (a*n) := ⟨(CircularMonomialDegree.homogeneous (p := p)).pow _⟩
local instance (p q : DiskPolynomial K) {n : ℕ} [CircularMonomialDegree p n]
    [CircularMonomialDegree q n] : CircularMonomialDegree (p+q) n :=
  ⟨(CircularMonomialDegree.homogeneous (p := p)).add (CircularMonomialDegree.homogeneous (p := q))⟩
local instance (p q : DiskPolynomial K) {n : ℕ} [CircularMonomialDegree p n]
    [CircularMonomialDegree q n] : CircularMonomialDegree (p-q) n :=
  ⟨(CircularMonomialDegree.homogeneous (p := p)).sub (CircularMonomialDegree.homogeneous (p := q))⟩

private theorem projectCircularMonomial (k : ℕ) (p : DiskPolynomial K)
    {n : ℕ} [CircularMonomialDegree p n] :
    homogeneousComponent k p = if k = n then p else 0 :=
  homogeneousComponent_of_mem (CircularMonomialDegree.homogeneous (p := p))

private def circularQuadratic (a b c : K) : DiskPolynomial K :=
  C a*uPoly^2+C b*uPoly*vPoly+C c*vPoly^2

private theorem circularQuadratic_homogeneous (a b c : K) : (circularQuadratic a b c).IsHomogeneous 2 := by
  have hu := isHomogeneous_X (R := K) (0 : Fin 2)
  have hv := isHomogeneous_X (R := K) (1 : Fin 2)
  exact (((hu.pow 2).C_mul a).add ((hu.C_mul b).mul hv)).add ((hv.pow 2).C_mul c)

private def circularPlanarQuadratic (a b X₂₀ X₁₁ X₀₂ Y₂₀ Y₁₁ Y₀₂ Z₁₁ : K) : DiskJetData K :=
  ⟨![C a*uPoly+circularQuadratic X₂₀ X₁₁ X₀₂,
     C b*vPoly+circularQuadratic Y₂₀ Y₁₁ Y₀₂, C Z₁₁*uPoly*vPoly], 0⟩

private def constantPitch (w shear : K) : DiskPolynomial K := C w+C shear*(uPoly^2+vPoly^2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem circularTargets_low (x : CircularParameters K) (y : CircularCompletion K) :
    let a := x.eta
    let p := x.pressureTwo
    let w := x.w
    let i := x.currentTwo
    let β := (-4*a*p)/w
    let P := circularTargets x y (RingHom.id K)
    homogeneousComponent 1 P.covariantU = C (-i)*vPoly ∧
      homogeneousComponent 1 P.covariantV = C i*uPoly ∧
      homogeneousComponent 2 P.covariantU = C (β+2*a*i)*uPoly*vPoly ∧
      homogeneousComponent 2 P.covariantV = circularQuadratic (-2*a*i) 0 β ∧
      homogeneousComponent 1 P.jacobian = C (-2*a)*uPoly ∧
      homogeneousComponent 2 P.metric =
        circularQuadratic (3*a^2-2*(y.mean+x.cosineTwo+p)) (-4*x.sineTwo)
          (-2*(y.mean-x.cosineTwo+p)) := by
  intro a p w i β P
  let r : DiskPolynomial K := uPoly^2+vPoly^2
  let b₁ : DiskPolynomial K := C a*uPoly
  let b₂ := circularQuadratic (y.mean+x.cosineTwo) (2*x.sineTwo) (y.mean-x.cosineTwo)
  let b₃ : DiskPolynomial K := C y.cubicU*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+
    C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3
  let L := -2*b₁
  let Q := 3*b₁^2-2*b₂
  let Z := -4*b₁^3+6*b₁*b₂-2*b₃
  let H := C p*r
  let B₁ : DiskPolynomial K := C β*vPoly
  let B₂ := circularQuadratic ((2*p*x.sineTwo)/w) (p*(3*a^2-4*x.cosineTwo)/w) ((-2*p*x.sineTwo)/w)
  let I₀ : DiskPolynomial K := C i
  let I₂ : DiskPolynomial K := C x.currentFour*r
  let T := (1-H)*(1+L+Q+Z)
  have hT : P.jacobian = T := by
    dsimp [P, circularTargets, T, H, r, L, Q, Z, b₁, b₂, b₃, circularQuadratic]
    ring
  have hS : P.metric = (1-H)*T := by
    change (1-H)*P.jacobian = _
    rw [hT]
  have hA : P.covariantU = T*((B₁+B₂)*uPoly-(I₀+I₂)*vPoly) := by
    change P.jacobian*_ = _
    rw [hT]
    congr 1
    simp [B₁, B₂, I₀, I₂, r, circularQuadratic, pressureBetaParticular, β, a, p, w, i]
  have hC : P.covariantV = T*((B₁+B₂)*vPoly+(I₀+I₂)*uPoly) := by
    change P.jacobian*_ = _
    rw [hT]
    congr 1
    simp [B₁, B₂, I₀, I₂, r, circularQuadratic, pressureBetaParticular, β, a, p, w, i]
  let U : DiskPolynomial K := uPoly
  let V : DiskPolynomial K := vPoly
  letI : CircularMonomialDegree U 1 := ⟨isHomogeneous_X _ _⟩
  letI : CircularMonomialDegree V 1 := ⟨isHomogeneous_X _ _⟩
  have hu : (uPoly : DiskPolynomial K).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial K).IsHomogeneous 1 := isHomogeneous_X _ _
  have hb₁ : b₁.IsHomogeneous 1 := hu.C_mul a
  have hb₂ : b₂.IsHomogeneous 2 := circularQuadratic_homogeneous ..
  have hb₃ : b₃.IsHomogeneous 3 :=
    ((((hu.pow 3).C_mul _).add (((hu.pow 2).C_mul _).mul hv)).add
      ((hu.C_mul _).mul (hv.pow 2))).add ((hv.pow 3).C_mul _)
  letI : CircularMonomialDegree L 1 := ⟨by
    simpa only [map_ofNat, map_neg] using hb₁.C_mul (-2 : K)⟩
  letI : CircularMonomialDegree Q 2 := ⟨by
    simpa only [map_ofNat] using ((hb₁.pow 2).C_mul (3:K)).sub (hb₂.C_mul (2:K))⟩
  letI : CircularMonomialDegree Z 3 := ⟨by
    simpa only [Z, map_ofNat, map_neg, mul_assoc] using
      ((((hb₁.pow 3).C_mul (-4:K)).add ((hb₁.mul hb₂).C_mul (6:K))).sub (hb₃.C_mul (2:K)))⟩
  letI : CircularMonomialDegree H 2 := ⟨by
    exact (((isHomogeneous_X (R := K) (0 : Fin 2)).pow 2).add
      ((isHomogeneous_X (R := K) (1 : Fin 2)).pow 2)).C_mul p⟩
  letI : CircularMonomialDegree B₁ 1 := ⟨(isHomogeneous_X _ _).C_mul _⟩
  letI : CircularMonomialDegree B₂ 2 := ⟨circularQuadratic_homogeneous ..⟩
  letI : CircularMonomialDegree I₀ 0 := ⟨isHomogeneous_C _ _⟩
  letI : CircularMonomialDegree I₂ 2 := ⟨by
    exact (((isHomogeneous_X (R := K) (0 : Fin 2)).pow 2).add
      ((isHomogeneous_X (R := K) (1 : Fin 2)).pow 2)).C_mul _⟩
  change homogeneousComponent 1 P.covariantU = C (-i)*V ∧
    homogeneousComponent 1 P.covariantV = C i*U ∧
    homogeneousComponent 2 P.covariantU = C (β+2*a*i)*U*V ∧
    homogeneousComponent 2 P.covariantV = circularQuadratic (-2*a*i) 0 β ∧
    homogeneousComponent 1 P.jacobian = C (-2*a)*U ∧
    homogeneousComponent 2 P.metric = _
  change P.covariantU = T*((B₁+B₂)*U-(I₀+I₂)*V) at hA
  change P.covariantV = T*((B₁+B₂)*V+(I₀+I₂)*U) at hC
  simp only [hA, hC, hT, hS, T, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    map_add, map_sub, projectCircularMonomial, Nat.reduceMul, Nat.reduceAdd, reduceCtorEq,
    ↓reduceIte, add_zero, zero_add, sub_zero, zero_sub]
  simp [L, Q, H, b₁, b₂, r, U, V, B₁, I₀, circularQuadratic, map_mul, map_sub, map_pow, map_ofNat]
  constructor
  · ring
  · exact ⟨by ring, by ring, by ring⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem planarQuadratic_geometric_low (a b X₂₀ X₁₁ X₀₂ Y₂₀ Y₁₁ Y₀₂ Z₁₁ w shear : K) :
    let q := circularPlanarQuadratic a b X₂₀ X₁₁ X₀₂ Y₂₀ Y₁₁ Y₀₂ Z₁₁
    let P := constantPitch w shear
    homogeneousComponent 1 (q.rawCovariant 1 1 0 P 0 0) = C (Z₁₁-w*a^2)*vPoly ∧
      homogeneousComponent 1 (q.rawCovariant 1 1 0 P 0 1) = C (Z₁₁+w*b^2)*uPoly ∧
      homogeneousComponent 2 (q.rawCovariant 1 1 0 P 0 0) =
        circularQuadratic (a*w*X₁₁+2*w*b*Y₂₀) (w*(2*a*X₀₂-4*a*X₂₀+b*Y₁₁)) (-2*a*w*X₁₁) ∧
      homogeneousComponent 2 (q.rawCovariant 1 1 0 P 0 1) =
        circularQuadratic (2*w*b*Y₁₁-a*Z₁₁) (-a*w*X₁₁+2*w*b*(2*Y₀₂-Y₂₀)) (-2*w*a*X₀₂-w*b*Y₁₁) ∧
      homogeneousComponent 1 (q.rawJacobian 1 1 0 0) =
        C (a*Y₁₁+2*b*X₂₀-a^2*b)*uPoly+C (2*a*Y₀₂+b*X₁₁)*vPoly ∧
      homogeneousComponent 2 (q.rawMetric 1 1 0 P 0) =
        circularQuadratic (w^2*b^2+a^2+2*w*Z₁₁-2*X₂₀) (-2*X₁₁) (w^2*a^2-2*w*Z₁₁-2*X₀₂) := by
  dsimp only []
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs =>
      arg 2
      simp [circularPlanarQuadratic, circularQuadratic, constantPitch, DiskJetData.rawMetric,
        DiskJetData.rawJacobian, DiskJetData.rawCovariant, DiskJetData.fieldLine,
        DiskJetData.toroidalTangent, DiskJetData.fieldLineChange, DiskJetData.toroidalChange,
        DiskJetData.partial, pderiv_X, dotProduct, cross_apply, Fin.sum_univ_three, uPoly, vPoly]
      ring_nf
    simp only [map_add, map_sub, map_neg, map_zero, projectCircularMonomial,
      Nat.reduceMul, Nat.reduceAdd, reduceCtorEq, ↓reduceIte]
    norm_num only [ite_true, ite_false, add_zero, zero_add, sub_zero, zero_sub]
    simp only [circularQuadratic, map_add, map_sub, map_mul, map_pow, map_neg, map_zero,
      map_ofNat, uPoly, vPoly]
    ring

private def quadraticCircularStep (x : CircularParameters K) (μ : K) : HomogeneousShapeStep K 2 := by
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let p := x.pressureTwo
  let X₂₀ := μ+x.cosineTwo+p-a^2+a^2*w^2/2
  let X₀₂ := μ-x.cosineTwo+p+b^2*w^2/2
  let X₁₁ := 2*x.sineTwo
  let Y₁₁ := -b*(2*b*X₂₀-a^2*b+2*a)
  let Y₀₂ := -b^2*X₁₁/2
  let Z₁₁ := w*(a^2-b^2)/2
  have hu := isHomogeneous_X (R := K) (0 : Fin 2)
  have hv := isHomogeneous_X (R := K) (1 : Fin 2)
  exact ⟨C Z₁₁*uPoly*vPoly, circularQuadratic X₂₀ X₁₁ X₀₂, circularQuadratic 0 Y₁₁ Y₀₂,
    (hu.C_mul _).mul hv, circularQuadratic_homogeneous .., circularQuadratic_homogeneous ..⟩

private def circularEllipse (x : CircularParameters K) : DiskJetData K :=
  leadingPlanarEllipse x.eta 0 x.eta⁻¹ 0 0 0

private theorem quadraticCircularStep_apply (x : CircularParameters K) (μ : K) :
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    let p := x.pressureTwo
    let X₂₀ := μ+x.cosineTwo+p-a^2+a^2*w^2/2
    let X₀₂ := μ-x.cosineTwo+p+b^2*w^2/2
    let X₁₁ := 2*x.sineTwo
    let Y₁₁ := -b*(2*b*X₂₀-a^2*b+2*a)
    let Y₀₂ := -b^2*X₁₁/2
    let Z₁₁ := w*(a^2-b^2)/2
    (quadraticCircularStep x μ).apply (circularEllipse x) (fun _ => 0) =
      circularPlanarQuadratic a b X₂₀ X₁₁ X₀₂ 0 Y₁₁ Y₀₂ Z₁₁ := by
  dsimp only []
  apply congrArg₂ DiskJetData.mk
  · funext i
    fin_cases i <;> simp [quadraticCircularStep, circularEllipse, circularPlanarQuadratic,
      leadingPlanarEllipse, HomogeneousShapeStep.apply, singleShapeTerm, vecHead, vecTail]
  · funext i
    fin_cases i <;> simp [quadraticCircularStep, circularEllipse, circularPlanarQuadratic,
      leadingPlanarEllipse, HomogeneousShapeStep.apply, singleShapeTerm, vecHead, vecTail]

private theorem circular_w_current (x : CircularParameters K) (h : x.Regular) :
    x.w*(x.eta^2+(x.eta⁻¹)^2) = 2*x.currentTwo := by
  have ha := (x.regular_pivots h).1
  have he := circularParameters_riccati x h
  field_simp [ha]
  linear_combination he

private theorem projectedRawCovariant_sub (q : DiskJetData K) (n : ℕ) (p rhs : DiskPolynomial K)
    (i : Fin 2) : homogeneousComponent n (q.rawCovariant 1 1 0 p rhs i) =
    homogeneousComponent n (q.rawCovariant 1 1 0 p 0 i)-homogeneousComponent n rhs := by
  simp only [DiskJetData.rawCovariant, sub_zero, map_sub]

private theorem projectedRawMetric_sub (q : DiskJetData K) (n : ℕ) (p rhs : DiskPolynomial K) :
    homogeneousComponent n (q.rawMetric 1 1 0 p rhs) =
    homogeneousComponent n (q.rawMetric 1 1 0 p 0)-homogeneousComponent n rhs := by
  simp only [DiskJetData.rawMetric, sub_zero, map_sub]

theorem projectedRawJacobian_sub (q : DiskJetData K) (n : ℕ) (rhs : DiskPolynomial K) :
    homogeneousComponent n (q.rawJacobian 1 1 0 rhs) =
    homogeneousComponent n (q.rawJacobian 1 1 0 0)-homogeneousComponent n rhs := by
  simp only [DiskJetData.rawJacobian, sub_zero, map_sub]

set_option maxHeartbeats 500000 in
private theorem quadraticCircularStep_compatible (x : CircularParameters K) (y : CircularCompletion K)
    (h : x.Regular) :
    let P := circularTargets x y (RingHom.id K)
    (quadraticCircularStep x y.mean).Compatible (circularEllipse x) (fun _ => 0)
      1 1 0 P.pitch P.covariantU P.covariantV P.metric P.jacobian := by
  dsimp only [HomogeneousShapeStep.Compatible]
  rw [quadraticCircularStep_apply]
  have ha := (x.regular_pivots h).1
  have he := circular_w_current x h
  obtain ⟨hAu, hCv, _, _, hJ, hS⟩ := circularTargets_low x y
  have hP : (circularTargets x y (RingHom.id K)).pitch = constantPitch x.w y.shear := rfl
  rw [hP]
  have hraw := planarQuadratic_geometric_low x.eta x.eta⁻¹
    (y.mean+x.cosineTwo+x.pressureTwo-x.eta^2+x.eta^2*x.w^2/2) (2*x.sineTwo)
    (y.mean-x.cosineTwo+x.pressureTwo+(x.eta⁻¹)^2*x.w^2/2) 0
    (-x.eta⁻¹*(2*x.eta⁻¹*(y.mean+x.cosineTwo+x.pressureTwo-x.eta^2+x.eta^2*x.w^2/2)
      -x.eta^2*x.eta⁻¹+2*x.eta)) (-(x.eta⁻¹)^2*(2*x.sineTwo)/2)
    (x.w*(x.eta^2-(x.eta⁻¹)^2)/2) x.w y.shear
  dsimp only [] at hAu hCv hJ hS hraw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [projectedRawCovariant_sub, hraw.1, hAu]
    have hL : x.w*(x.eta^2-(x.eta⁻¹)^2)/2-x.w*x.eta^2 = -x.currentTwo := by
      linear_combination -he/2
    rw [hL]
    exact sub_self _
  · rw [projectedRawCovariant_sub, hraw.2.1, hCv]
    have hL : x.w*(x.eta^2-(x.eta⁻¹)^2)/2+x.w*(x.eta⁻¹)^2 = x.currentTwo := by
      linear_combination he/2
    rw [hL]
    exact sub_self _
  · rw [projectedRawMetric_sub, hraw.2.2.2.2.2, hS]
    apply sub_eq_zero.mpr
    congr 1 <;> ring
  · rw [projectedRawJacobian_sub, hraw.2.2.2.2.1, hJ]
    have hi : x.eta*x.eta⁻¹ = 1 := mul_inv_cancel₀ ha
    let X₂₀ := y.mean+x.cosineTwo+x.pressureTwo-x.eta^2+x.eta^2*x.w^2/2
    have hU : x.eta*(-x.eta⁻¹*(2*x.eta⁻¹*X₂₀-x.eta^2*x.eta⁻¹+2*x.eta))+
        2*x.eta⁻¹*X₂₀-x.eta^2*x.eta⁻¹ = -2*x.eta := by
      linear_combination -(2*x.eta⁻¹*X₂₀-x.eta^2*x.eta⁻¹+2*x.eta)*hi
    have hV : 2*x.eta*(-(x.eta⁻¹)^2*(2*x.sineTwo)/2)+x.eta⁻¹*(2*x.sineTwo) = 0 := by
      linear_combination -x.eta⁻¹*(2*x.sineTwo)*hi
    rw [hU, hV, map_zero, zero_mul, add_zero, sub_self]

theorem circularParticularStep_quadratic (x : CircularParameters K) (y : CircularCompletion K)
    (h : x.Regular) :
    circularParticularStep 1 (RingHom.id K) (circularEllipse x) (fun _ => 0) 1 0 1 x.eta⁻¹
      (circularTargets x y (RingHom.id K)) =
      (quadraticCircularStep x y.mean).apply (circularEllipse x) (fun _ => 0) := by
  let q := circularEllipse x
  let s := quadraticCircularStep x y.mean
  let inv := fun j : ℕ => (((j : K)+1)⁻¹)
  let P := circularTargets x y (RingHom.id K)
  have ha := (x.regular_pivots h).1
  have hN (k : ℕ) : IsUnit ((k : K)+1) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero k)
  have hInv (k : ℕ) (_ : k ≤ 1) : ((k : K)+1)*inv k = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k)
  have hq : q.VanishesBelow 1 := leadingPlanarEllipse_order x.eta 0 x.eta⁻¹ 0 0 0
  have hu : (q.partial 0 0).coeff 0 = x.eta := by
    change constantCoeff (q.partial 0 0) = _
    simp [q, circularEllipse, leadingPlanarEllipse, DiskJetData.partial, uPoly, vPoly, pderiv_X]
  have hv : (q.partial 1 0).coeff 0 = 0 := by
    change constantCoeff (q.partial 1 0) = _
    simp [q, circularEllipse, leadingPlanarEllipse, DiskJetData.partial, uPoly, vPoly, pderiv_X]
  have hs := triangularShapeCoefficients_of_compatible (n := 1) (by decide) q s (fun _ => 0)
    x.eta 1 1 0 (1/2) (1/2) x.eta⁻¹ inv P.pitch P.covariantU P.covariantV P.metric P.jacobian
    (fun _ _ => isHomogeneous_zero _ _ _) hN hInv hq hu hv (by norm_num) (by norm_num)
    (by simpa using mul_inv_cancel₀ ha) (quadraticCircularStep_compatible x y h)
  have hzero : s.binormal.coeff (Finsupp.single 0 2) = 0 := by
    dsimp [s, quadraticCircularStep, circularQuadratic]
    have hUV (b : K) : C b*uPoly*vPoly = monomial (Finsupp.single 0 1+Finsupp.single 1 1) b := by
      rw [uPoly, vPoly, C_mul_X_eq_monomial, X, monomial_mul_monomial, mul_one]
    have hU (b : K) : C b*vPoly^2 = monomial (Finsupp.single 1 2) b := by
      rw [vPoly, C_mul_X_pow_eq_monomial]
    rw [hUV, hU]
    have hn : (Finsupp.single 0 1+Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := by
      intro h
      have he := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      simp at he
    have hn' : (Finsupp.single 1 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := by
      intro h
      have he := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      simp at he
    simp [coeff_monomial, hn, hn']
  rw [hzero] at hs
  have hsame : (circularParticularStep 1 (RingHom.id K) q (fun _ => 0) 1 0 1 x.eta⁻¹ P) =
      (fun (zyx : DiskPolynomial K × DiskPolynomial K × DiskPolynomial K) =>
        ((q+singleShapeTerm (fun _ => 0) 2 zyx.1)+singleShapeTerm (fun _ => 0) 0 zyx.2.1)+
          singleShapeTerm (fun _ => 0) 1 zyx.2.2)
        (triangularShapeCoefficients (n := 1) q (fun _ => 0) 1 1 0
          (1/2) (1/2) x.eta⁻¹ 0 inv P.pitch P.covariantU P.covariantV P.metric P.jacobian) := by
    unfold circularParticularStep
    dsimp only [RingHom.id_apply, mul_one]
    norm_num [div_eq_mul_inv, inv]
  rw [hsame, hs]
  rfl

private theorem circularQuadratic_curl (a b c d e f : K) :
    transverseCurl (circularQuadratic a b c) (circularQuadratic d e f) =
      C (2*d-b)*uPoly+C (e-2*c)*vPoly := by
  simp [transverseCurl, circularQuadratic, uPoly, vPoly, pderiv_X, map_add, map_sub,
    map_neg, map_mul, map_ofNat]
  ring

private theorem circularQuadratic_sub (a b c d e f : K) :
    circularQuadratic a b c-circularQuadratic d e f = circularQuadratic (a-d) (b-e) (c-f) := by
  simp only [circularQuadratic, map_sub]
  ring

private theorem quadraticCurl_coefficientU (a b : K) :
    transverseCoefficient (C a*uPoly+C b*vPoly) 1 0 = a := by
  have hn : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro he
    have h := congrArg (fun d : Fin 2 →₀ ℕ => d 1) he
    simp at h
  simp [transverseCoefficient, uPoly, vPoly, C_mul_X_eq_monomial, coeff_monomial, hn]

/-- The exact constant quadratic closure, including its term independent
of the circular completion parameters. -/
theorem constantQuadraticRow_formula (x : CircularParameters K) (y : CircularCompletion K)
    (h : x.Regular) :
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    let p := x.pressureTwo
    let X₂₀ := y.mean+x.cosineTwo+p-a^2+a^2*w^2/2
    let X₀₂ := y.mean-x.cosineTwo+p+b^2*w^2/2
    let Y₁₁ := -b*(2*b*X₂₀-a^2*b+2*a)
    let Z₁₁ := w*(a^2-b^2)/2
    circularConstantRows x y 0 = 3*w*b*Y₁₁-2*a*Z₁₁+6*a*x.currentTwo+
      4*w*a*X₂₀-2*w*a*X₀₂+(-4*a*p)/w := by
  dsimp only []
  unfold circularConstantRows circularCompatibilityRows
  simp only [Matrix.cons_val_zero, RingHom.id_apply, mul_one, one_mul, zero_mul, mul_zero,
    sub_zero, add_zero]
  change transverseCoefficient ((circularParticularStep 1 (RingHom.id K) (circularEllipse x) (fun _ => 0)
    1 0 1 x.eta⁻¹ (circularTargets x y (RingHom.id K))).curlRow 2 1 1 0
      (circularTargets x y (RingHom.id K)).pitch
      (circularTargets x y (RingHom.id K)).covariantU (circularTargets x y (RingHom.id K)).covariantV) 1 0 = _
  rw [circularParticularStep_quadratic x y h, quadraticCircularStep_apply]
  have hP : (circularTargets x y (RingHom.id K)).pitch = constantPitch x.w y.shear := rfl
  rw [hP]
  obtain ⟨_, _, hU, hV, _, _⟩ := circularTargets_low x y
  have hh := planarQuadratic_geometric_low x.eta x.eta⁻¹
    (y.mean+x.cosineTwo+x.pressureTwo-x.eta^2+x.eta^2*x.w^2/2) (2*x.sineTwo)
    (y.mean-x.cosineTwo+x.pressureTwo+(x.eta⁻¹)^2*x.w^2/2) 0
    (-x.eta⁻¹*(2*x.eta⁻¹*(y.mean+x.cosineTwo+x.pressureTwo-x.eta^2+x.eta^2*x.w^2/2)
      -x.eta^2*x.eta⁻¹+2*x.eta)) (-(x.eta⁻¹)^2*(2*x.sineTwo)/2)
    (x.w*(x.eta^2-(x.eta⁻¹)^2)/2) x.w y.shear
  dsimp only [] at hh hU hV
  have hU' : homogeneousComponent 2 (circularTargets x y (RingHom.id K)).covariantU =
      circularQuadratic 0 ((-4*x.eta*x.pressureTwo)/x.w+2*x.eta*x.currentTwo) 0 := by
    rw [hU]
    simp [circularQuadratic]
  unfold DiskJetData.curlRow
  rw [projectedRawCovariant_sub _ _ _ (circularTargets x y (RingHom.id K)).covariantU 0,
    projectedRawCovariant_sub _ _ _ (circularTargets x y (RingHom.id K)).covariantV 1,
    hh.2.2.1, hh.2.2.2.1, hU', hV, circularQuadratic_sub, circularQuadratic_sub,
    circularQuadratic_curl, quadraticCurl_coefficientU]
  ring

/-- The quadratic closure is affine in `B₂₀`, independent of `b₃₀`
and the transform shear. Its coefficient is precisely the manuscript's `α`. -/
theorem circularConstantRow_quadratic_affine (x : CircularParameters K) (y : CircularCompletion K)
    (h : x.Regular) : circularConstantRows x y 0 =
      circularConstantRows x ⟨0, 0, 0⟩ 0+x.alpha*y.mean := by
  have ha := (x.regular_pivots h).1
  have hw := (x.regular_pivots h).2.1
  rw [constantQuadraticRow_formula x y h, constantQuadraticRow_formula x ⟨0, 0, 0⟩ h]
  dsimp [CircularParameters.alpha]
  field_simp [ha, hw]
  ring

/-- The first affine solve makes the shared evaluator's first constant row vanish. -/
theorem solveCircularCompletion_quadratic (x : CircularParameters K) (h : x.Regular) :
    circularConstantRows x (solveCircularCompletion x) 0 = 0 := by
  rw [circularConstantRow_quadratic_affine x _ h]
  dsimp only [solveCircularCompletion]
  field_simp [(x.regular_pivots h).2.2.1]
  ring

private theorem circularTargets_cubic_difference (x : CircularParameters K) (μ b s : K) :
    let P := circularTargets x ⟨μ, b, s⟩ (RingHom.id K)
    let P₀ := circularTargets x ⟨μ, 0, 0⟩ (RingHom.id K)
    let H : DiskPolynomial K := 1-C x.pressureTwo*(uPoly^2+vPoly^2)
    P.pitch-P₀.pitch = C s*(uPoly^2+vPoly^2) ∧
      P.jacobian-P₀.jacobian = H*(C (-2*b)*uPoly^3) ∧
      P.metric-P₀.metric = H^2*(C (-2*b)*uPoly^3) ∧
      VanishesBelow 4 (P.covariantU-P₀.covariantU) ∧
      VanishesBelow 4 (P.covariantV-P₀.covariantV) := by
  intro P P₀ H
  have hP : P.pitch-P₀.pitch = C s*(uPoly^2+vPoly^2) := by
    dsimp [P, P₀, circularTargets]
    simp
  have hJ : P.jacobian-P₀.jacobian = H*(C (-2*b)*uPoly^3) := by
    simp only [P, P₀, circularTargets, H, RingHom.id_apply, map_neg, map_mul, map_ofNat, map_zero,
      zero_mul, zero_add, mul_sub]
    ring
  have hS : P.metric-P₀.metric = H^2*(C (-2*b)*uPoly^3) := by
    change H*P.jacobian-H*P₀.jacobian = _
    rw [← mul_sub, hJ, pow_two, mul_assoc]
  let β := pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0
  let J : DiskPolynomial K := C x.currentTwo+C x.currentFour*(uPoly^2+vPoly^2)
  have hU : P.covariantU-P₀.covariantU = (P.jacobian-P₀.jacobian)*(β*uPoly-J*vPoly) := by
    change P.jacobian*(MvPolynomial.map (RingHom.id K) β*uPoly-J*vPoly)-
      P₀.jacobian*(MvPolynomial.map (RingHom.id K) β*uPoly-J*vPoly) = _
    simp only [MvPolynomial.map_id, ← sub_mul]
  have hV : P.covariantV-P₀.covariantV = (P.jacobian-P₀.jacobian)*(β*vPoly+J*uPoly) := by
    change P.jacobian*(MvPolynomial.map (RingHom.id K) β*vPoly+J*uPoly)-
      P₀.jacobian*(MvPolynomial.map (RingHom.id K) β*vPoly+J*uPoly) = _
    simp only [MvPolynomial.map_id, ← sub_mul]
  have hu : (uPoly : DiskPolynomial K).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial K).IsHomogeneous 1 := isHomogeneous_X _ _
  have hj : VanishesBelow 3 (P.jacobian-P₀.jacobian) := by
    rw [hJ]
    exact (vanishesBelow_of_homogeneous ((hu.pow 3).C_mul (-2*b))).mul_left H
  have hU₁ : VanishesBelow 1 (β*uPoly-J*vPoly) :=
    ((vanishesBelow_of_homogeneous hu).mul_left β).sub ((vanishesBelow_of_homogeneous hv).mul_left J)
  have hV₁ : VanishesBelow 1 (β*vPoly+J*uPoly) :=
    ((vanishesBelow_of_homogeneous hv).mul_left β).add ((vanishesBelow_of_homogeneous hu).mul_left J)
  refine ⟨hP, hJ, hS, ?_, ?_⟩
  · rw [hU]
    exact hj.mul hU₁
  · rw [hV]
    exact hj.mul hV₁

/-- The cubic and shear freedoms alter only the required homogeneous target components.
This is a direct calculation with the same finite profiles used by the evaluator. -/
theorem circularTargets_cubic_shift (x : CircularParameters K) (μ b s : K) :
    let P := circularTargets x ⟨μ, b, s⟩ (RingHom.id K)
    let P₀ := circularTargets x ⟨μ, 0, 0⟩ (RingHom.id K)
    P.pitch-P₀.pitch = C s*(uPoly^2+vPoly^2) ∧
      homogeneousComponent 2 P.jacobian = homogeneousComponent 2 P₀.jacobian ∧
      homogeneousComponent 3 P.metric-homogeneousComponent 3 P₀.metric = C (-2*b)*uPoly^3 ∧
      (∀ n ≤ 3, homogeneousComponent n P.covariantU = homogeneousComponent n P₀.covariantU) ∧
      (∀ n ≤ 3, homogeneousComponent n P.covariantV = homogeneousComponent n P₀.covariantV) := by
  intro P P₀
  let H : DiskPolynomial K := 1-C x.pressureTwo*(uPoly^2+vPoly^2)
  obtain ⟨hp, hj, hs, hu, hv⟩ := circularTargets_cubic_difference x μ b s
  change P.pitch-P₀.pitch = _ at hp
  change P.jacobian-P₀.jacobian = H*(C (-2*b)*uPoly^3) at hj
  change P.metric-P₀.metric = H^2*(C (-2*b)*uPoly^3) at hs
  change VanishesBelow 4 (P.covariantU-P₀.covariantU) at hu
  change VanishesBelow 4 (P.covariantV-P₀.covariantV) at hv
  have hh : (C (-2*b)*uPoly^3 : DiskPolynomial K).IsHomogeneous 3 :=
    ((isHomogeneous_X (R := K) (0 : Fin 2)).pow 3).C_mul _
  have hW := vanishesBelow_of_homogeneous hh
  have hC (n : ℕ) (hn : n ≤ 3) (d e : DiskPolynomial K) (h : VanishesBelow 4 (d-e)) :
      homogeneousComponent n d = homogeneousComponent n e := by
    have he := h.homogeneousComponent_eq_zero (show n < 4 by omega)
    rwa [map_sub, sub_eq_zero] at he
  refine ⟨hp, ?_, ?_, fun n hn => hC n hn _ _ hu, fun n hn => hC n hn _ _ hv⟩
  · have he := (hW.mul_left H).homogeneousComponent_eq_zero (by decide : 2 < 3)
    rwa [← hj, map_sub, sub_eq_zero] at he
  · rw [← map_sub, hs, homogeneousComponent_mul_of_order hW, homogeneousComponent_eq_self hh]
    have hc : (H^2).coeff 0 = 1 := by
      change constantCoeff (H^2) = 1
      simp [H, uPoly, vPoly]
    rw [hc, map_one, one_mul]

def circularAngular (p : DiskPolynomial K) : DiskPolynomial K :=
  uPoly*pderiv 1 p-vPoly*pderiv 0 p

theorem circularAngular_order {n : ℕ} {p : DiskPolynomial K} (hp : VanishesBelow n p) :
    VanishesBelow n (circularAngular p) := by
  cases n with
  | zero => exact vanishesBelow_zero _
  | succ n =>
    have hu := vanishesBelow_of_homogeneous (isHomogeneous_X (R := K) (0 : Fin 2))
    have hv := vanishesBelow_of_homogeneous (isHomogeneous_X (R := K) (1 : Fin 2))
    simpa only [circularAngular, Nat.one_add] using (hu.mul (hp.pderiv 1)).sub (hv.mul (hp.pderiv 0))

def circularAngularCovariant (q : DiskJetData K) (j : Fin 2) : DiskPolynomial K :=
  ∑ i, circularAngular (q.shape i) * q.partial j i

private theorem circularAngularCovariant_order (q : DiskJetData K) (hq : q.VanishesBelow 1) (j : Fin 2) :
    VanishesBelow 1 (circularAngularCovariant q j) := by
  intro e he
  simp only [circularAngularCovariant, coeff_sum]
  exact Finset.sum_eq_zero (fun i _ ↦ ((circularAngular_order (hq i).1).mul (vanishesBelow_zero _)) e he)

theorem circularRawCovariant_pitch_difference (q : DiskJetData K) (p p₀ rhs rhs₀ : DiskPolynomial K)
    (j : Fin 2) :
    q.rawCovariant 1 1 0 p rhs j-q.rawCovariant 1 1 0 p₀ rhs₀ j =
      (p-p₀)*circularAngularCovariant q j-(rhs-rhs₀) := by
  simp [DiskJetData.rawCovariant, DiskJetData.fieldLine, DiskJetData.fieldLineChange,
    DiskJetData.partial, circularAngularCovariant, circularAngular, dotProduct, Fin.sum_univ_three]
  ring

/-- At fixed quadratic shape and mean, the retained covariant inputs of the cubic
tangent solve are independent of the two cubic completion variables. -/
theorem circularCubicTangentInputs_independent (x : CircularParameters K) (μ b s : K)
    (q : DiskJetData K) (hq : q.VanishesBelow 1) :
    let P := circularTargets x ⟨μ, b, s⟩ (RingHom.id K)
    let P₀ := circularTargets x ⟨μ, 0, 0⟩ (RingHom.id K)
    homogeneousComponent 2 (q.rawCovariant 1 1 0 P.pitch P.covariantU 0) =
       homogeneousComponent 2 (q.rawCovariant 1 1 0 P₀.pitch P₀.covariantU 0) ∧
    homogeneousComponent 2 (q.rawCovariant 1 1 0 P.pitch P.covariantV 1) =
       homogeneousComponent 2 (q.rawCovariant 1 1 0 P₀.pitch P₀.covariantV 1) := by
  intro P P₀
  obtain ⟨hp, _, _, hu, hv⟩ := circularTargets_cubic_difference x μ b s
  change P.pitch-P₀.pitch = _ at hp
  change VanishesBelow 4 (P.covariantU-P₀.covariantU) at hu
  change VanishesBelow 4 (P.covariantV-P₀.covariantV) at hv
  have hP : VanishesBelow 2 (P.pitch-P₀.pitch) := by
    rw [hp]
    exact vanishesBelow_of_homogeneous ((((isHomogeneous_X (R := K) (0 : Fin 2)).pow 2).add
      ((isHomogeneous_X (R := K) (1 : Fin 2)).pow 2)).C_mul s)
  have he (j : Fin 2) (rhs rhs₀ : DiskPolynomial K) (h : VanishesBelow 4 (rhs-rhs₀)) :
      homogeneousComponent 2 (q.rawCovariant 1 1 0 P.pitch rhs j) =
        homogeneousComponent 2 (q.rawCovariant 1 1 0 P₀.pitch rhs₀ j) := by
    rw [← sub_eq_zero, ← map_sub, circularRawCovariant_pitch_difference, map_sub,
      (hP.mul (circularAngularCovariant_order q hq j)).homogeneousComponent_eq_zero (by decide : 2 < 2+1),
      h.homogeneousComponent_eq_zero (by decide : 2 < 4), sub_self]
  exact ⟨he 0 _ _ hu, he 1 _ _ hv⟩

/-- The cubic tangent correction of the exact triangular recurrence is independent
of the remaining cubic field-strength and shear variables. -/
theorem circularCubicTangent_independent (x : CircularParameters K) (μ b s : K)
    (q : DiskJetData K) (hq : q.VanishesBelow 1) :
    let P := circularTargets x ⟨μ, b, s⟩ (RingHom.id K)
    let P₀ := circularTargets x ⟨μ, 0, 0⟩ (RingHom.id K)
    (triangularShapeCoefficients (n := 2) q (fun _ => 0) 1 1 0 (1/3) (1/2) x.eta⁻¹ 0
      (fun j : ℕ => (((j : K)+1)⁻¹)) P.pitch P.covariantU P.covariantV P.metric P.jacobian).1 =
    (triangularShapeCoefficients (n := 2) q (fun _ => 0) 1 1 0 (1/3) (1/2) x.eta⁻¹ 0
      (fun j : ℕ => (((j : K)+1)⁻¹)) P₀.pitch P₀.covariantU P₀.covariantV P₀.metric P₀.jacobian).1 := by
  intro P P₀
  obtain ⟨h₁, h₂⟩ := circularCubicTangentInputs_independent x μ b s q hq
  change homogeneousComponent 2 (q.rawCovariant 1 1 0 P.pitch P.covariantU 0) =
    homogeneousComponent 2 (q.rawCovariant 1 1 0 P₀.pitch P₀.covariantU 0) at h₁
  change homogeneousComponent 2 (q.rawCovariant 1 1 0 P.pitch P.covariantV 1) =
    homogeneousComponent 2 (q.rawCovariant 1 1 0 P₀.pitch P₀.covariantV 1) at h₂
  simp only [triangularShapeCoefficients, h₁, h₂]

private theorem circularMetric_pitch_eq (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (hz : VanishesBelow 2 (q.shape 2)) (p p₀ rhs : DiskPolynomial K)
    (hp : VanishesBelow 2 (p-p₀)) :
    homogeneousComponent 3 (q.rawMetric 1 1 0 p rhs) =
      homogeneousComponent 3 (q.rawMetric 1 1 0 p₀ rhs) := by
  let D := q.fieldLine 1 1 0 p₀
  let W : ShapeVector K := fun i => (p-p₀)*circularAngular (q.shape i)
  have hD : q.fieldLine 1 1 0 p = D+W := by
    funext i
    change (![0, 0, C (1:K)] : ShapeVector K) i+q.fieldLineChange 1 1 0 p i =
      ((![0, 0, C (1:K)] : ShapeVector K) i+q.fieldLineChange 1 1 0 p₀ i) +
        (p-p₀)*circularAngular (q.shape i)
    dsimp only [DiskJetData.fieldLineChange, DiskJetData.partial, circularAngular]
    ring
  have hW (i : Fin 3) : VanishesBelow 3 (W i) := hp.mul (circularAngular_order (hq i).1)
  have hW₂ : VanishesBelow 4 (W 2) := hp.mul (circularAngular_order hz)
  have hg₀ : (D 0).coeff 0 = 0 := by
    simpa [D] using q.fieldLine_coeff_axis hq 1 1 0 p₀ 0
  have hg₁ : (D 1).coeff 0 = 0 := by
    simpa [D] using q.fieldLine_coeff_axis hq 1 1 0 p₀ 1
  have hg₂ : (D 2).coeff 0 = 1 := by
    simpa [D] using q.fieldLine_coeff_axis hq 1 1 0 p₀ 2
  have he := metric_shapeUpdate (by decide : 0 < 3) D W 1 hg₀ hg₁ hg₂ hW
  rw [hW₂.homogeneousComponent_eq_zero (by decide : 3 < 4), mul_zero, map_sub, sub_eq_zero] at he
  simp only [DiskJetData.rawMetric, hD, map_sub]
  rw [he]

/-- The third-order metric input shifts by `2 b u³` after the common cubic tangent
step. The change in the quadratic radial pitch has no cubic metric contribution. -/
theorem circularCubicNormalInput_shift (x : CircularParameters K) (μ b s : K)
    (q : DiskJetData K) (hq : q.VanishesBelow 1) (hz : VanishesBelow 2 (q.shape 2)) :
    let P := circularTargets x ⟨μ, b, s⟩ (RingHom.id K)
    let P₀ := circularTargets x ⟨μ, 0, 0⟩ (RingHom.id K)
    homogeneousComponent 3 (q.rawMetric 1 1 0 P.pitch P.metric)-
      homogeneousComponent 3 (q.rawMetric 1 1 0 P₀.pitch P₀.metric) = C (2*b)*uPoly^3 := by
  intro P P₀
  obtain ⟨hp, _, hs, _, _⟩ := circularTargets_cubic_shift x μ b s
  change P.pitch-P₀.pitch = _ at hp
  change homogeneousComponent 3 P.metric-homogeneousComponent 3 P₀.metric = _ at hs
  have hP : VanishesBelow 2 (P.pitch-P₀.pitch) := by
    rw [hp]
    exact vanishesBelow_of_homogeneous ((((isHomogeneous_X (R := K) (0 : Fin 2)).pow 2).add
      ((isHomogeneous_X (R := K) (1 : Fin 2)).pow 2)).C_mul s)
  rw [circularMetric_pitch_eq q hq hz P.pitch P₀.pitch P.metric hP,
    projectedRawMetric_sub, projectedRawMetric_sub q 3 P₀.pitch P₀.metric]
  have h := congrArg Neg.neg hs
  simp only [neg_sub, ← neg_mul, ← map_neg, neg_neg] at h
  linear_combination h

def circularThirdTriangle (aInv : K) (q : DiskJetData K) (P : CircularTargets K) :=
  triangularShapeCoefficients (n := 2) q (fun _ => 0) 1 1 0 (1/3) (1/2) aInv 0
    (fun j : ℕ => (((j : K)+1)⁻¹)) P.pitch P.covariantU P.covariantV P.metric P.jacobian

theorem circularThirdTriangle_tangent_degree (aInv : K) (q : DiskJetData K)
    (P : CircularTargets K) : (circularThirdTriangle aInv q P).1.IsHomogeneous 3 := by
  let A := homogeneousComponent 2 (q.rawCovariant 1 1 0 P.pitch P.covariantU 0)
  let B := homogeneousComponent 2 (q.rawCovariant 1 1 0 P.pitch P.covariantV 1)
  change ((-(uPoly*A+vPoly*B))*C (1/3 : K)).IsHomogeneous 3
  rw [mul_comm]
  exact (((isHomogeneous_X (R := K) (0 : Fin 2)).mul (homogeneousComponent_isHomogeneous _ _)).add
    ((isHomogeneous_X (R := K) (1 : Fin 2)).mul (homogeneousComponent_isHomogeneous _ _))).neg.C_mul _

theorem circularTangentShift_order {z : DiskPolynomial K} (hz : z.IsHomogeneous 3) :
    (singleShapeTerm (fun _ => 0) 2 z).VanishesBelow 3 := by
  intro i
  fin_cases i <;> simp [singleShapeTerm, vecHead, vecTail, VanishesBelow.zero,
    vanishesBelow_of_homogeneous hz]

/-- The normal polynomial produced by the exact cubic triangular solve changes
by `b u³`. The determinant of the quadratic solve is used elsewhere to get the
same input shape at fixed mean. -/
theorem circularCubicNormal_shift (x : CircularParameters K) (μ b s : K)
    (q : DiskJetData K) (hq : q.VanishesBelow 1) (hz : VanishesBelow 2 (q.shape 2)) :
    let P := circularTargets x ⟨μ, b, s⟩ (RingHom.id K)
    let P₀ := circularTargets x ⟨μ, 0, 0⟩ (RingHom.id K)
    (circularThirdTriangle x.eta⁻¹ q P).2.1-(circularThirdTriangle x.eta⁻¹ q P₀).2.1 = C b*uPoly^3 := by
  intro P P₀
  let z := (circularThirdTriangle x.eta⁻¹ q P₀).1
  let qZ := q+singleShapeTerm (fun _ => 0) 2 z
  have hZT : (circularThirdTriangle x.eta⁻¹ q P).1 = z :=
    circularCubicTangent_independent x μ b s q hq
  have hZo := circularTangentShift_order (circularThirdTriangle_tangent_degree x.eta⁻¹ q P₀)
  have hQ : qZ.VanishesBelow 1 := hq.add (hZo.mono (by decide))
  have hqZ : VanishesBelow 2 (qZ.shape 2) := hz.add ((hZo 2).1.mono (by decide))
  have he := circularCubicNormalInput_shift x μ b s qZ hQ hqZ
  change homogeneousComponent 3 (qZ.rawMetric 1 1 0 P.pitch P.metric)-
      homogeneousComponent 3 (qZ.rawMetric 1 1 0 P₀.pitch P₀.metric) = _ at he
  have hN (p : CircularTargets K) : (circularThirdTriangle x.eta⁻¹ q p).2.1 =
      homogeneousComponent 3 ((q+singleShapeTerm (fun _ => 0) 2
        (circularThirdTriangle x.eta⁻¹ q p).1).rawMetric 1 1 0 p.pitch p.metric)*C (1/2 : K) := rfl
  rw [hN, hN, hZT, ← sub_mul]
  change (homogeneousComponent 3 (qZ.rawMetric 1 1 0 P.pitch P.metric)-
      homogeneousComponent 3 (qZ.rawMetric 1 1 0 P₀.pitch P₀.metric))*C (1/2 : K) = _
  rw [he, mul_comm _ (C (1/2 : K)), ← mul_assoc, ← map_mul]
  congr 2
  ring

/-- The cubic normal increment affects the degree-two geometric Jacobian only
through its transverse `u` derivative times the axis binormal coefficient. -/
theorem circularCubicJacobian_normal_shift (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (b v : K) (hv : (q.partial 1 1).coeff 0 = v) (rhs : DiskPolynomial K) :
    let r := singleShapeTerm (fun _ => 0) 0 (C b*uPoly^3)
    homogeneousComponent 2 ((q+r).rawJacobian 1 1 0 rhs)-
      homogeneousComponent 2 (q.rawJacobian 1 1 0 rhs) = C (3*b*v)*uPoly^2 := by
  intro r
  let P : DiskPolynomial K := C (3*b)*uPoly^2
  let Q := q.toroidalTangent 1 1 0
  let R := r.toroidalChange 1 1 0
  let E := (q.partial 0+r.partial 0) ⨯₃ q.partial 1
  let J := q.partial 1 1 * Q 2-q.partial 1 2 * Q 1
  have hr : r.VanishesBelow 3 := by
    intro i
    have hN := vanishesBelow_of_homogeneous (((isHomogeneous_X (R := K) (0 : Fin 2)).pow 3).C_mul b)
    fin_cases i <;> simp [r, singleShapeTerm, vecHead, vecTail, VanishesBelow.zero, hN]
  have hU : r.partial 0 = ![P, 0, 0] := by
    funext i
    fin_cases i <;> simp [r, P, singleShapeTerm, DiskJetData.partial, vecHead, vecTail, uPoly, pderiv_X,
      map_mul, map_ofNat] <;> ring
  have hV : r.partial 1 = 0 := by
    funext i
    fin_cases i <;> simp [r, singleShapeTerm, DiskJetData.partial, vecHead, vecTail, uPoly, pderiv_X]
  have he : (q+r).rawJacobian 1 1 0 rhs-q.rawJacobian 1 1 0 rhs = J*P+E ⬝ᵥ R := by
    simp only [DiskJetData.rawJacobian, DiskJetData.toroidalTangent_add, DiskJetData.partial_add, hV, add_zero]
    change ((E ⬝ᵥ (Q+R))-rhs)-((q.partial 0 ⨯₃ q.partial 1 ⬝ᵥ Q)-rhs) = J*P+E ⬝ᵥ R
    simp [E, J, hU, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  have hEo : VanishesBelow 3 (E ⬝ᵥ R) :=
    dot_vanishesBelow (fun i => vanishesBelow_zero (E i)) (hr.toroidalChange 1 1 0)
  have hE : homogeneousComponent 2 (E ⬝ᵥ R) = 0 := hEo.homogeneousComponent_eq_zero (by decide)
  have hP : P.IsHomogeneous 2 := ((isHomogeneous_X (R := K) (0 : Fin 2)).pow 2).C_mul _
  have hQa (i : Fin 3) : (Q i).coeff 0 = ((![0, 0, 1] : ShapeVector K) i).coeff 0 := by
    have hz := hq.toroidalChange 1 1 0 i 0 (by simp)
    change ((![0, 0, C (1:K)] : ShapeVector K) i+q.toroidalChange 1 1 0 i).coeff 0 = _
    simp [hz]
  have hJ : J.coeff 0 = v := by
    have h₁ : constantCoeff (Q 1) = 0 := by
      change (Q 1).coeff 0 = 0
      simpa using hQa 1
    have h₂ : constantCoeff (Q 2) = 1 := by
      change (Q 2).coeff 0 = 1
      simpa using hQa 2
    change constantCoeff (q.partial 1 1 * Q 2-q.partial 1 2 * Q 1) = v
    have hV' : constantCoeff (q.partial 1 1) = v := hv
    simp [hV', h₁, h₂]
  rw [← map_sub, he, map_add, hE, add_zero, homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hP),
    homogeneousComponent_eq_self hP, hJ]
  dsimp [P]
  rw [← mul_assoc, ← map_mul]
  congr 2
  ring

end

end GarrenBoozer.Generic
