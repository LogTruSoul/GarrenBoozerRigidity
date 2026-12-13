import GarrenBoozer.Generic.CircularPivots

/-! Further cubic increments in the universal constant circular evaluator. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem primitiveVWith_circular_shift (p p₀ : DiskPolynomial K) (k : K)
    (hp : p.IsHomogeneous 2) (hp₀ : p₀.IsHomogeneous 2) (he : p-p₀ = C k*uPoly^2) :
    let invSucc : ℕ → K := fun j => (((j : K)+1)⁻¹)
    primitiveVWith invSucc p-primitiveVWith invSucc p₀ = C k*uPoly^2*vPoly := by
  intro invSucc
  let r := C k*uPoly^2*vPoly
  have hN (j : ℕ) : IsUnit ((j : K)+1) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero j)
  have hI (d : Fin 2 →₀ ℕ) : ((d 1 : K)+1)*invSucc (d 1) = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (d 1))
  have hr : r.IsHomogeneous 3 :=
    (((isHomogeneous_X (R := K) (0 : Fin 2)).pow 2).C_mul k).mul (isHomogeneous_X _ _)
  have hd : pderiv 1 (primitiveVWith invSucc p₀+r) = p := by
    rw [map_add, pderiv_primitiveVWith _ _ (fun d _ => hI d)]
    have h : pderiv 1 r = C k*uPoly^2 := by
      simp [r, uPoly, vPoly, pderiv_X]
    rw [h, ← he]
    ring
  have h := primitiveVWith_of_homogeneous invSucc hN (fun d _ => hI d)
    ((primitiveVWith_homogeneous invSucc hp₀).add hr) hp hd
  have hr0 : r.coeff (Finsupp.single 0 3) = 0 := by
    change (C k*X (0 : Fin 2)^2*X 1).coeff (Finsupp.single 0 3) = 0
    rw [C_mul_X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
    have hn : (Finsupp.single 0 2+Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 3 := by
      intro hv
      have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) hv
      simp at h1
    simp [coeff_monomial, hn]
  rw [MvPolynomial.coeff_add, primitiveVWith_coeff_pure_u, hr0, zero_add, monomial_zero, add_zero] at h
  linear_combination -h

private theorem circularNormalShift_order {z : DiskPolynomial K} (hz : z.IsHomogeneous 3) :
    (singleShapeTerm (fun _ => 0) 0 z).VanishesBelow 3 := by
  intro i
  fin_cases i <;> simp [singleShapeTerm, vecHead, vecTail, VanishesBelow.zero,
    vanishesBelow_of_homogeneous hz]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2048 in
/-- At fixed quadratic input the exact cubic binormal correction changes by
`-3 b a⁻² u²v`. Its pure-`u` coefficient is fixed by the triangular primitive. -/
theorem circularCubicBinormal_shift (x : CircularParameters K) (μ b s : K)
    (q : DiskJetData K) (hq : q.VanishesBelow 1) (hz : VanishesBelow 2 (q.shape 2))
    (hv : (q.partial 1 1).coeff 0 = x.eta⁻¹) :
    let P := circularTargets x ⟨μ, b, s⟩ (RingHom.id K)
    let P₀ := circularTargets x ⟨μ, 0, 0⟩ (RingHom.id K)
    (circularThirdTriangle x.eta⁻¹ q P).2.2-(circularThirdTriangle x.eta⁻¹ q P₀).2.2 =
      C (-3*b*(x.eta⁻¹)^2)*uPoly^2*vPoly := by
  intro P P₀
  let aInv := x.eta⁻¹
  let z := (circularThirdTriangle aInv q P₀).1
  let n := (circularThirdTriangle aInv q P).2.1
  let n₀ := (circularThirdTriangle aInv q P₀).2.1
  let qZ := q+singleShapeTerm (fun _ => 0) 2 z
  let qX := qZ+singleShapeTerm (fun _ => 0) 0 n₀
  let r := singleShapeTerm (fun _ => 0) 0 (C b*uPoly^3)
  have hZT : (circularThirdTriangle aInv q P).1 = z := circularCubicTangent_independent x μ b s q hq
  have hNT : n-n₀ = C b*uPoly^3 := circularCubicNormal_shift x μ b s q hq hz
  have hN : n = n₀+C b*uPoly^3 := by linear_combination hNT
  have hZ₃ := circularTangentShift_order (circularThirdTriangle_tangent_degree aInv q P₀)
  have hN₃ : (singleShapeTerm (fun _ => 0) 0 n₀).VanishesBelow 3 := by
    apply circularNormalShift_order
    change (homogeneousComponent 3 (qZ.rawMetric 1 1 0 P₀.pitch P₀.metric)*C (1/2 : K)).IsHomogeneous 3
    rw [mul_comm]
    exact (homogeneousComponent_isHomogeneous _ _).C_mul _
  have hQX : qX.VanishesBelow 1 := hq.add (hZ₃.mono (by decide)) |>.add (hN₃.mono (by decide))
  have hV : (qX.partial 1 1).coeff 0 = aInv := by
    rw [show qX = qZ+singleShapeTerm (fun _ => 0) 0 n₀ from rfl,
      DiskJetData.partial_axis_add (hN₃.mono (by decide)),
      show qZ = q+singleShapeTerm (fun _ => 0) 2 z from rfl,
      DiskJetData.partial_axis_add (hZ₃.mono (by decide))]
    exact hv
  have hQR : qZ+singleShapeTerm (fun _ => 0) 0 n = qX+r := by
    have hs : singleShapeTerm (fun _ => 0) 0 n = singleShapeTerm (fun _ => 0) 0 n₀+r := by
      rw [hN]
      apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
        simp [r, singleShapeTerm, vecHead, vecTail]
    calc
      _ = qZ+(singleShapeTerm (fun _ => 0) 0 n₀+r) := congrArg (qZ+·) hs
      _ = qX+r := (DiskJetData.add_assoc qZ _ r).symm
  obtain ⟨_, hj, _, _, _⟩ := circularTargets_cubic_shift x μ b s
  change homogeneousComponent 2 P.jacobian = homogeneousComponent 2 P₀.jacobian at hj
  have hjΔ := circularCubicJacobian_normal_shift qX hQX b aInv hV P.jacobian
  change homogeneousComponent 2 ((qX+r).rawJacobian 1 1 0 P.jacobian)-
    homogeneousComponent 2 (qX.rawJacobian 1 1 0 P.jacobian) = _ at hjΔ
  have hJ : homogeneousComponent 2 ((qX+r).rawJacobian 1 1 0 P.jacobian)-
      homogeneousComponent 2 (qX.rawJacobian 1 1 0 P₀.jacobian) = C (3*b*aInv)*uPoly^2 := by
    have h : homogeneousComponent 2 (qX.rawJacobian 1 1 0 P.jacobian) =
        homogeneousComponent 2 (qX.rawJacobian 1 1 0 P₀.jacobian) := by
      rw [projectedRawJacobian_sub, projectedRawJacobian_sub qX _ P₀.jacobian, hj]
    simpa only [h] using hjΔ
  let pu := -homogeneousComponent 2 ((qX+r).rawJacobian 1 1 0 P.jacobian)*C aInv
  let pu₀ := -homogeneousComponent 2 (qX.rawJacobian 1 1 0 P₀.jacobian)*C aInv
  have hu : pu.IsHomogeneous 2 := by
    dsimp [pu]
    rw [mul_comm]
    exact (homogeneousComponent_isHomogeneous _ _).neg.C_mul _
  have hu₀ : pu₀.IsHomogeneous 2 := by
    dsimp [pu₀]
    rw [mul_comm]
    exact (homogeneousComponent_isHomogeneous _ _).neg.C_mul _
  have hΔ : pu-pu₀ = C (-3*b*aInv^2)*uPoly^2 := by
    dsimp [pu, pu₀]
    rw [← sub_mul, neg_sub_neg, ← neg_sub, hJ, ← neg_mul, mul_comm _ (C aInv), ← mul_assoc, ← map_neg, ← map_mul]
    congr 2
    ring
  have hprim (p : CircularTargets K) : (circularThirdTriangle aInv q p).2.2 =
      primitiveVWith (fun j : ℕ => (((j : K)+1)⁻¹))
        (-homogeneousComponent 2 (((q+singleShapeTerm (fun _ => 0) 2
          (circularThirdTriangle aInv q p).1)+singleShapeTerm (fun _ => 0) 0
          (circularThirdTriangle aInv q p).2.1).rawJacobian 1 1 0 p.jacobian)*C aInv) := by
    simp only [circularThirdTriangle, triangularShapeCoefficients, monomial_zero, add_zero]
  rw [hprim, hprim, hZT]
  change primitiveVWith _ (-homogeneousComponent 2 ((qZ+singleShapeTerm (fun _ => 0) 0 n).rawJacobian
      1 1 0 P.jacobian)*C aInv)-primitiveVWith _ pu₀ = _
  rw [hQR]
  exact primitiveVWith_circular_shift pu pu₀ _ hu hu₀ hΔ

private theorem circularAngular_component (p : DiskPolynomial K) (n : ℕ) :
    homogeneousComponent (n+1) (circularAngular p) = circularAngular (homogeneousComponent (n+1) p) := by
  unfold circularAngular
  rw [map_sub, mul_comm uPoly, mul_comm vPoly,
    homogeneousComponent_mul_of_homogeneous (isHomogeneous_X (R := K) (0 : Fin 2)),
    homogeneousComponent_mul_of_homogeneous (isHomogeneous_X (R := K) (1 : Fin 2)),
    homogeneousComponent_pderiv, homogeneousComponent_pderiv]
  ring

private theorem circularPartial_axis_eq (p : DiskPolynomial K) (j : Fin 2) :
    (pderiv j p).coeff 0 = (pderiv j (homogeneousComponent 1 p)).coeff 0 := by
  have h := congrArg (fun f : DiskPolynomial K => f.coeff 0) (homogeneousComponent_pderiv 0 p j)
  simpa [coeff_homogeneousComponent] using h

private theorem circularAngularCovariant_linear (q : DiskJetData K) (hq : q.VanishesBelow 1) (a b : K)
    (hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly)
    (hY : homogeneousComponent 1 (q.shape 1) = C b*vPoly)
    (hZ : homogeneousComponent 1 (q.shape 2) = 0) :
    homogeneousComponent 1 (circularAngularCovariant q 0) = C (-a^2)*vPoly ∧
    homogeneousComponent 1 (circularAngularCovariant q 1) = C (b^2)*uPoly := by
  have hT (j : Fin 2) :
      homogeneousComponent 1 (circularAngularCovariant q j) =
        ∑ i, C ((pderiv j (homogeneousComponent 1 (q.shape i))).coeff 0)*
          circularAngular (homogeneousComponent 1 (q.shape i)) := by
    simp only [circularAngularCovariant, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm, homogeneousComponent_mul_of_order (circularAngular_order (hq i).1)]
    change C ((pderiv j (q.shape i)).coeff 0)*homogeneousComponent (0+1) (circularAngular (q.shape i)) = _
    rw [circularAngular_component, circularPartial_axis_eq]
  constructor <;> rw [hT] <;> simp [Fin.sum_univ_three, hX, hY, hZ, circularAngular, uPoly, vPoly, pderiv_X,
    map_neg, map_pow] <;> ring

/-- Exact cubic covariant row contributions of the quadratic radial pitch
increment, determined solely by the leading circular ellipse. -/
theorem circularCubicShearCovariant_shift (q : DiskJetData K) (hq : q.VanishesBelow 1)
    (a b s : K) (p rhsU rhsV : DiskPolynomial K)
    (hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly)
    (hY : homogeneousComponent 1 (q.shape 1) = C b*vPoly)
    (hZ : homogeneousComponent 1 (q.shape 2) = 0) :
    let Δ : DiskPolynomial K := C s*(uPoly^2+vPoly^2)
    homogeneousComponent 3 (q.rawCovariant 1 1 0 (p+Δ) rhsU 0)-
      homogeneousComponent 3 (q.rawCovariant 1 1 0 p rhsU 0) = C (-a^2*s)*(uPoly^2+vPoly^2)*vPoly ∧
    homogeneousComponent 3 (q.rawCovariant 1 1 0 (p+Δ) rhsV 1)-
      homogeneousComponent 3 (q.rawCovariant 1 1 0 p rhsV 1) = C (b^2*s)*(uPoly^2+vPoly^2)*uPoly := by
  intro Δ
  obtain ⟨hU, hV⟩ := circularAngularCovariant_linear q hq a b hX hY hZ
  have hΔ : Δ.IsHomogeneous 2 := (((isHomogeneous_X (R := K) (0 : Fin 2)).pow 2).add
      ((isHomogeneous_X (R := K) (1 : Fin 2)).pow 2)).C_mul _
  constructor <;> rw [← map_sub, circularRawCovariant_pitch_difference, add_sub_cancel_left,
    sub_self, sub_zero, mul_comm Δ, homogeneousComponent_mul_of_homogeneous (n := 1) hΔ]
  · rw [hU]
    simp only [Δ, map_mul]
    ring
  · rw [hV]
    simp only [Δ, map_mul]
    ring

private theorem angularCovariantTerm_cubic_increment (f h : DiskPolynomial K) (j : Fin 2)
    (hH : h.IsHomogeneous 3) :
    homogeneousComponent 3 (circularAngular (f+h)*pderiv j (f+h)-circularAngular f*pderiv j f) =
      C ((pderiv j (homogeneousComponent 1 f)).coeff 0)*circularAngular h+
        circularAngular (homogeneousComponent 1 f)*pderiv j h := by
  have hAh : (circularAngular h).IsHomogeneous 3 := by
    have he : homogeneousComponent 3 (circularAngular h) = circularAngular h := by
      rw [show (3 : ℕ) = 2+1 by decide, circularAngular_component, homogeneousComponent_eq_self hH]
    rw [← he]
    exact homogeneousComponent_isHomogeneous _ _
  have hdh : (pderiv j h).IsHomogeneous 2 := by
    have he : homogeneousComponent 2 (pderiv j h) = pderiv j h := by
      rw [homogeneousComponent_pderiv, homogeneousComponent_eq_self hH]
    rw [← he]
    exact homogeneousComponent_isHomogeneous _ _
  have he : circularAngular (f+h)*pderiv j (f+h)-circularAngular f*pderiv j f =
      (pderiv j f*circularAngular h+circularAngular f*pderiv j h)+circularAngular h*pderiv j h := by
    simp only [circularAngular, map_add]
    ring
  have ho : VanishesBelow 5 (circularAngular h*pderiv j h) :=
    (vanishesBelow_of_homogeneous hAh).mul (vanishesBelow_of_homogeneous hdh)
  have hh := ho.homogeneousComponent_eq_zero (by decide : 3 < 5)
  rw [he, map_add, map_add, hh, add_zero, homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hAh),
    homogeneousComponent_eq_self hAh, circularPartial_axis_eq,
    homogeneousComponent_mul_of_homogeneous (n := 1) hdh,
    show (1 : ℕ) = 0+1 by decide, circularAngular_component]

private def circularCubicXY (U V : K) : DiskJetData K :=
  ⟨![C U*uPoly^3, C V*uPoly^2*vPoly, 0], 0⟩

private theorem circularAngularCovariant_cubic_shift (q : DiskJetData K) (a b U V : K)
    (hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly)
    (hY : homogeneousComponent 1 (q.shape 1) = C b*vPoly)
    (hZ : homogeneousComponent 1 (q.shape 2) = 0) :
    let r := circularCubicXY U V
    homogeneousComponent 3 (circularAngularCovariant (q+r) 0-circularAngularCovariant q 0) =
      C (-6*a*U+2*b*V)*uPoly^2*vPoly ∧
    homogeneousComponent 3 (circularAngularCovariant (q+r) 1-circularAngularCovariant q 1) =
      C (2*b*V)*uPoly^3-C (2*b*V)*uPoly*vPoly^2 := by
  intro r
  have hr (i : Fin 3) : (r.shape i).IsHomogeneous 3 := by
    have hu := isHomogeneous_X (R := K) (0 : Fin 2)
    have hv := isHomogeneous_X (R := K) (1 : Fin 2)
    fin_cases i
    · exact (hu.pow 3).C_mul _
    · exact ((hu.pow 2).C_mul _).mul hv
    · exact isHomogeneous_zero _ _ _
  have hE (j : Fin 2) :
      circularAngularCovariant (q+r) j-circularAngularCovariant q j =
        ∑ i, (circularAngular (q.shape i+r.shape i)*pderiv j (q.shape i+r.shape i)-
          circularAngular (q.shape i)*pderiv j (q.shape i)) := by
    simp only [circularAngularCovariant, DiskJetData.shape_add, DiskJetData.partial, Pi.add_apply, Finset.sum_sub_distrib]
  have hC (j : Fin 2) : homogeneousComponent 3 (circularAngularCovariant (q+r) j-circularAngularCovariant q j) =
      ∑ i, (C ((pderiv j (homogeneousComponent 1 (q.shape i))).coeff 0)*circularAngular (r.shape i)+
        circularAngular (homogeneousComponent 1 (q.shape i))*pderiv j (r.shape i)) := by
    rw [hE, map_sum]
    exact Finset.sum_congr rfl (fun i _ => angularCovariantTerm_cubic_increment _ _ j (hr i))
  constructor <;> rw [hC] <;> simp [Fin.sum_univ_three, r, circularCubicXY, circularAngular, hX, hY, hZ,
    uPoly, vPoly, pderiv_X, map_add, map_mul, map_pow, map_neg, map_sub, map_ofNat] <;> ring

private theorem circularRawCovariant_static (q : DiskJetData K) (hq : q.toroidal = 0)
    (p rhs : DiskPolynomial K) (j : Fin 2) :
    q.rawCovariant 1 1 0 p rhs j = q.shape 2*q.partial j 0+(1-q.shape 0)*q.partial j 2+
      p*circularAngularCovariant q j-rhs := by
  simp [DiskJetData.rawCovariant, DiskJetData.fieldLine, DiskJetData.fieldLineChange, DiskJetData.toroidalChange,
    DiskJetData.partial, circularAngular, circularAngularCovariant, hq, dotProduct, Fin.sum_univ_three]
  ring

/-- The exact cubic covariant changes caused by the computed cubic normal
and binormal increments, at zero toroidal derivative and fixed uniform pitch. -/
theorem circularCubicShapeCovariant_shift (q : DiskJetData K) (a b w U V : K)
    (hq : q.toroidal = 0) (hz : VanishesBelow 2 (q.shape 2))
    (hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly)
    (hY : homogeneousComponent 1 (q.shape 1) = C b*vPoly) :
    let r := circularCubicXY U V
    homogeneousComponent 3 ((q+r).rawCovariant 1 1 0 (C w) 0 0)-
      homogeneousComponent 3 (q.rawCovariant 1 1 0 (C w) 0 0) =
        C (w*(-6*a*U+2*b*V))*uPoly^2*vPoly ∧
    homogeneousComponent 3 ((q+r).rawCovariant 1 1 0 (C w) 0 1)-
      homogeneousComponent 3 (q.rawCovariant 1 1 0 (C w) 0 1) =
        C (2*w*b*V)*uPoly^3-C (2*w*b*V)*uPoly*vPoly^2 := by
  intro r
  have hrT : r.toroidal = 0 := rfl
  have hrZ : r.shape 2 = 0 := rfl
  have he (j : Fin 2) : (q+r).rawCovariant 1 1 0 (C w) 0 j-q.rawCovariant 1 1 0 (C w) 0 j =
      (q.shape 2*r.partial j 0-r.shape 0*q.partial j 2)+
        C w*(circularAngularCovariant (q+r) j-circularAngularCovariant q j) := by
    rw [circularRawCovariant_static (q+r) (by rw [DiskJetData.toroidal_add, hq, hrT, add_zero]),
      circularRawCovariant_static q hq, DiskJetData.partial_add]
    simp only [DiskJetData.shape_add, Pi.add_apply, hrZ, add_zero, sub_zero]
    have h : r.partial j 2 = 0 := by simp only [DiskJetData.partial, hrZ, map_zero]
    rw [h, add_zero]
    ring
  have hn : VanishesBelow 3 (r.shape 0) :=
    vanishesBelow_of_homogeneous (((isHomogeneous_X (R := K) (0 : Fin 2)).pow 3).C_mul U)
  have hz' := hz.homogeneousComponent_eq_zero (by decide : 1 < 2)
  obtain ⟨hU, hV⟩ := circularAngularCovariant_cubic_shift q a b U V hX hY hz'
  have hD (j : Fin 2) : homogeneousComponent 3 (q.shape 2*r.partial j 0-r.shape 0*q.partial j 2) = 0 :=
    ((hz.mul (hn.pderiv j)).sub (hn.mul (hz.pderiv j))).homogeneousComponent_eq_zero (by decide)
  constructor <;> rw [← map_sub, he, map_add, hD, zero_add, homogeneousComponent_C_mul]
  · rw [hU]
    simp only [map_add, map_mul, map_neg, map_ofNat]
    ring
  · rw [hV]
    simp only [map_mul, map_ofNat]
    ring

private def circularCrossCubic (u₂v v₃ : K) : DiskPolynomial K :=
  C u₂v*uPoly^2*vPoly+C v₃*vPoly^3

private def circularStraightCubic (u₃ uv₂ : K) : DiskPolynomial K :=
  C u₃*uPoly^3+C uv₂*uPoly*vPoly^2

private theorem circularCubicCurl_formula (A B C₁ D : K) :
    transverseCurl (circularCrossCubic A B) (circularStraightCubic C₁ D) =
      C (3*C₁-A)*uPoly^2+C (D-3*B)*vPoly^2 := by
  simp [transverseCurl, circularCrossCubic, circularStraightCubic, uPoly, vPoly, pderiv_X,
    map_sub, map_mul, map_neg, map_ofNat]
  ring

private theorem circularCubicCurl_coefficients (A B : K) :
    transverseCoefficient (C A*uPoly^2+C B*vPoly^2) 2 0 = A ∧
    transverseCoefficient (C A*uPoly^2+C B*vPoly^2) 0 2 = B := by
  have hn : (Finsupp.single 1 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := by
    intro h
    have he := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp at he
  simp [transverseCoefficient, uPoly, vPoly, C_mul_X_pow_eq_monomial, coeff_monomial, hn, Ne.symm hn]

/-- The degree-two curl of the cubic normal, binormal and shear row increments
has precisely the two coefficient rows of the manuscript's matrix `Γ`. -/
theorem circularGamma_curl_increment (x : CircularParameters K) (h : x.Regular) (U S : K) :
    let a := x.eta
    let b := a⁻¹
    let L := -3*U*b^2
    let w := x.w
    let dA := circularCrossCubic (w*(-6*a*U+2*b*L)-a^2*S) (-a^2*S)
    let dC := circularStraightCubic (2*w*b*L+b^2*S) (-2*w*b*L+b^2*S)
    ![transverseCoefficient (transverseCurl dA dC) 2 0, transverseCoefficient (transverseCurl dA dC) 0 2] =
      x.gamma *ᵥ ![U,S] := by
  dsimp only []
  rw [circularCubicCurl_formula]
  obtain ⟨h0, h1⟩ := circularCubicCurl_coefficients
    (3*(2*x.w*x.eta⁻¹*(-3*U*(x.eta⁻¹)^2)+(x.eta⁻¹)^2*S)-
      (x.w*(-6*x.eta*U+2*x.eta⁻¹*(-3*U*(x.eta⁻¹)^2))-x.eta^2*S))
    (-2*x.w*x.eta⁻¹*(-3*U*(x.eta⁻¹)^2)+(x.eta⁻¹)^2*S-3*(-x.eta^2*S))
  rw [h0, h1]
  funext i
  fin_cases i <;> simp [CircularParameters.gamma, mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [(x.regular_pivots h).1] <;> ring

private structure ConstantCircularPlane (q : DiskJetData K) (a b : K) : Prop where
  order : q.VanishesBelow 1
  static : q.toroidal = 0
  normal : homogeneousComponent 1 (q.shape 0) = C a*uPoly
  binormal : homogeneousComponent 1 (q.shape 1) = C b*vPoly
  tangent : VanishesBelow 2 (q.shape 2)

private theorem circularPlane_high (q r : DiskJetData K) (a b : K)
    (hq : ConstantCircularPlane q a b) (hr : r.VanishesBelow 2) (hφ : r.toroidal = 0) :
    ConstantCircularPlane (q+r) a b := by
  have hh (i : Fin 3) : homogeneousComponent 1 (r.shape i) = 0 :=
    (hr i).1.homogeneousComponent_eq_zero (by decide)
  refine ⟨hq.order.add (hr.mono (by decide)), ?_, ?_, ?_, hq.tangent.add (hr 2).1⟩
  · simp [hq.static, hφ]
  · simpa only [DiskJetData.shape_add, Pi.add_apply, map_add, hh, add_zero] using hq.normal
  · simpa only [DiskJetData.shape_add, Pi.add_apply, map_add, hh, add_zero] using hq.binormal

private theorem circularPlane_axis (a b : K) : ConstantCircularPlane (leadingPlanarEllipse a 0 b 0 0 0) a b := by
  refine ⟨leadingPlanarEllipse_order a 0 b 0 0 0, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [leadingPlanarEllipse]
  · simpa only [leadingPlanarEllipse, Matrix.cons_val_zero, map_zero, zero_mul, add_zero] using
      homogeneousComponent_eq_self ((isHomogeneous_X (R := K) (0 : Fin 2)).C_mul a)
  · simpa [leadingPlanarEllipse] using
      homogeneousComponent_eq_self ((isHomogeneous_X (R := K) (1 : Fin 2)).C_mul b)
  · exact VanishesBelow.zero _

private theorem circularPlane_single {n : ℕ} (q : DiskJetData K) (a b : K)
    (hq : ConstantCircularPlane q a b) (hn : 2 ≤ n) (i : Fin 3) (p : DiskPolynomial K) (hp : p.IsHomogeneous n) :
    ConstantCircularPlane (q+singleShapeTerm (fun _ => 0) i p) a b := by
  have ho : VanishesBelow 2 p := (vanishesBelow_of_homogeneous hp).mono hn
  apply circularPlane_high q _ a b hq
  · intro j
    fin_cases i <;> fin_cases j <;> simp [singleShapeTerm, vecHead, vecTail, ho, VanishesBelow.zero]
  · funext j
    fin_cases i <;> fin_cases j <;> simp [singleShapeTerm, vecHead, vecTail]

private theorem circularPlane_particular (n : ℕ) (hn : 1 ≤ n) (q : DiskJetData K) (a b : K)
    (hq : ConstantCircularPlane q a b) (P : CircularTargets K) :
    ConstantCircularPlane (circularParticularStep n (RingHom.id K) q (fun _ => 0) 1 0 1 b P) a b := by
  let coeff := triangularShapeCoefficients (n := n) q (fun _ => 0) 1 1 0 (((n:K)+1)⁻¹)
    ((1/2 : K)*1) b 0 (fun j => (((j : K)+1)⁻¹)) P.pitch P.covariantU P.covariantV P.metric P.jacobian
  have hz : coeff.1.IsHomogeneous (n+1) := by
    change ((-(uPoly * homogeneousComponent n _ + vPoly * homogeneousComponent n _))*C _).IsHomogeneous _
    rw [mul_comm, Nat.add_comm n 1]
    exact (((isHomogeneous_X (R := K) (0 : Fin 2)).mul (homogeneousComponent_isHomogeneous _ _)).add
      ((isHomogeneous_X (R := K) (1 : Fin 2)).mul (homogeneousComponent_isHomogeneous _ _))).neg.C_mul _
  have hx : coeff.2.1.IsHomogeneous (n+1) := by
    change (homogeneousComponent (n+1) _*C _).IsHomogeneous _
    rw [mul_comm]
    exact (homogeneousComponent_isHomogeneous _ _).C_mul _
  have hy : coeff.2.2.IsHomogeneous (n+1) := by
    change (primitiveVWith _ (-homogeneousComponent n _*C b)+monomial (Finsupp.single 0 (n+1)) 0).IsHomogeneous _
    rw [monomial_zero, add_zero]
    apply primitiveVWith_homogeneous
    rw [mul_comm]
    exact (homogeneousComponent_isHomogeneous _ _).neg.C_mul _
  have hh := circularPlane_single q a b hq (by omega : 2 ≤ n+1) 2 coeff.1 hz
  have he := circularPlane_single _ a b hh (by omega : 2 ≤ n+1) 0 coeff.2.1 hx
  exact circularPlane_single _ a b he (by omega : 2 ≤ n+1) 1 coeff.2.2 hy

private theorem circularPlane_free (q : DiskJetData K) (a b h : K) (hq : ConstantCircularPlane q a b) :
    ConstantCircularPlane (q+freeBinormalData 0 h 0) a b := by
  apply circularPlane_high q _ a b hq (freeBinormalData_order 0 h 0)
  funext j
  fin_cases j <;> simp [freeBinormalData]

private def constantCircularSecondParticular (x : CircularParameters K) (y : CircularCompletion K) : DiskJetData K :=
  circularParticularStep 1 (RingHom.id K) (leadingPlanarEllipse x.eta 0 x.eta⁻¹ 0 0 0) (fun _ => 0)
    1 0 1 x.eta⁻¹ (circularTargets x y (RingHom.id K))

private def constantCircularSecond (x : CircularParameters K) (y : CircularCompletion K) : DiskJetData K :=
  let P := circularTargets x y (RingHom.id K)
  let q := constantCircularSecondParticular x y
  let F := q.curlRow 2 1 1 0 P.pitch P.covariantU P.covariantV
  q+freeBinormalData 0 (transverseCoefficient F 0 1*(x.eta*(2*x.w)⁻¹)) 0

private theorem constantCircularSecond_plane (x : CircularParameters K) (y : CircularCompletion K) :
    ConstantCircularPlane (constantCircularSecond x y) x.eta x.eta⁻¹ :=
  circularPlane_free _ _ _ _ (circularPlane_particular 1 (by decide) _ _ _ (circularPlane_axis _ _) _)

private theorem constantCircularSecond_independent (x : CircularParameters K) (h : x.Regular) (μ b s : K) :
    constantCircularSecond x ⟨μ,b,s⟩ = constantCircularSecond x ⟨μ,0,0⟩ := by
  let P := circularTargets x ⟨μ,b,s⟩ (RingHom.id K)
  let P₀ := circularTargets x ⟨μ,0,0⟩ (RingHom.id K)
  let q := constantCircularSecondParticular x ⟨μ,0,0⟩
  have hq : constantCircularSecondParticular x ⟨μ,b,s⟩ = q := by
    exact (circularParticularStep_quadratic x ⟨μ,b,s⟩ h).trans
      (circularParticularStep_quadratic x ⟨μ,0,0⟩ h).symm
  have hqo : q.VanishesBelow 1 :=
    (circularPlane_particular 1 (by decide) _ _ _ (circularPlane_axis _ _) P₀).order
  obtain ⟨hU,hV⟩ := circularCubicTangentInputs_independent x μ b s q hqo
  have hC : q.curlRow 2 1 1 0 P.pitch P.covariantU P.covariantV =
      q.curlRow 2 1 1 0 P₀.pitch P₀.covariantU P₀.covariantV := by
    unfold DiskJetData.curlRow
    rw [hU,hV]
  unfold constantCircularSecond
  rw [hq]
  exact congrArg (fun R => q+freeBinormalData 0 (transverseCoefficient R 0 1*(x.eta*(2*x.w)⁻¹)) 0) hC

private theorem circularCubicParticular_shapes (q : DiskJetData K) (aInv : K) (P : CircularTargets K) :
    let Q := circularParticularStep 2 (RingHom.id K) q (fun _ => 0) 1 0 1 aInv P
    let S := circularThirdTriangle aInv q P
    Q.shape = q.shape+![S.2.1,S.2.2,S.1] ∧ Q.toroidal = q.toroidal := by
  intro Q S
  have hQ : Q = ((q+singleShapeTerm (fun _ => 0) 2 S.1)+singleShapeTerm (fun _ => 0) 0 S.2.1)+
      singleShapeTerm (fun _ => 0) 1 S.2.2 := by
    norm_num [Q, S, circularParticularStep, circularThirdTriangle, div_eq_mul_inv]
  rw [hQ]
  constructor <;> funext i <;> fin_cases i <;> simp [singleShapeTerm, vecHead, vecTail]

private theorem circularCubicParticular_shift (x : CircularParameters K) (μ b s : K) (q : DiskJetData K)
    (hq : ConstantCircularPlane q x.eta x.eta⁻¹) :
    let P := circularTargets x ⟨μ,b,s⟩ (RingHom.id K)
    let P₀ := circularTargets x ⟨μ,0,0⟩ (RingHom.id K)
    let f := circularParticularStep 2 (RingHom.id K) q (fun _ => 0) 1 0 1 x.eta⁻¹
    f P = f P₀+circularCubicXY b (-3*b*(x.eta⁻¹)^2) := by
  intro P P₀ f
  obtain ⟨ha, hφ⟩ := circularCubicParticular_shapes q x.eta⁻¹ P
  obtain ⟨ha₀,hφ₀⟩ := circularCubicParticular_shapes q x.eta⁻¹ P₀
  have hv : (q.partial 1 1).coeff 0 = x.eta⁻¹ := by
    change (pderiv 1 (q.shape 1)).coeff 0 = x.eta⁻¹
    rw [circularPartial_axis_eq, hq.binormal]
    simp [vPoly,pderiv_X]
  have hT := circularCubicTangent_independent x μ b s q hq.order
  have hN := circularCubicNormal_shift x μ b s q hq.order hq.tangent
  have hB := circularCubicBinormal_shift x μ b s q hq.order hq.tangent hv
  change (circularThirdTriangle x.eta⁻¹ q P).1 = (circularThirdTriangle x.eta⁻¹ q P₀).1 at hT
  change (circularThirdTriangle x.eta⁻¹ q P).2.1-(circularThirdTriangle x.eta⁻¹ q P₀).2.1 = _ at hN
  change (circularThirdTriangle x.eta⁻¹ q P).2.2-(circularThirdTriangle x.eta⁻¹ q P₀).2.2 = _ at hB
  have Hx : (f P).shape = (f P₀+circularCubicXY b (-3*b*x.eta⁻¹^2)).shape := by
    change (f P).shape = (f P₀).shape+(circularCubicXY b (-3*b*x.eta⁻¹^2)).shape
    change (f P).shape = _ at ha
    change (f P₀).shape = _ at ha₀
    rw [ha,ha₀]
    funext i
    fin_cases i
    · change q.shape 0+(circularThirdTriangle x.eta⁻¹ q P).2.1 =
        q.shape 0+(circularThirdTriangle x.eta⁻¹ q P₀).2.1+C b*uPoly^3
      linear_combination hN
    · change q.shape 1+(circularThirdTriangle x.eta⁻¹ q P).2.2 =
        q.shape 1+(circularThirdTriangle x.eta⁻¹ q P₀).2.2+C (-3*b*(x.eta⁻¹)^2)*uPoly^2*vPoly
      linear_combination hB
    · change q.shape 2+(circularThirdTriangle x.eta⁻¹ q P).1 =
        q.shape 2+(circularThirdTriangle x.eta⁻¹ q P₀).1+0
      rw [hT,add_zero]
  have Hφ : (f P).toroidal = (f P₀+circularCubicXY b (-3*b*x.eta⁻¹^2)).toroidal := by
    change (f P).toroidal = (f P₀).toroidal+0
    change (f P).toroidal = _ at hφ
    change (f P₀).toroidal = _ at hφ₀
    simp [hφ,hφ₀]
  exact congrArg₂ DiskJetData.mk Hx Hφ

private theorem circularPlane_cubicXY (q : DiskJetData K) (a b U V : K)
    (hq : ConstantCircularPlane q a b) : ConstantCircularPlane (q+circularCubicXY U V) a b := by
  apply circularPlane_high q _ a b hq _ rfl
  intro i
  have hu := isHomogeneous_X (R := K) (0 : Fin 2)
  have hv := isHomogeneous_X (R := K) (1 : Fin 2)
  fin_cases i
  · exact ⟨(vanishesBelow_of_homogeneous ((hu.pow 3).C_mul U)).mono (by decide), VanishesBelow.zero _⟩
  · exact ⟨(vanishesBelow_of_homogeneous (((hu.pow 2).C_mul V).mul hv)).mono (by decide), VanishesBelow.zero _⟩
  · exact ⟨VanishesBelow.zero _, VanishesBelow.zero _⟩

private theorem circularCubicParticular_covariantShift (x : CircularParameters K) (μ B S : K) (q : DiskJetData K)
    (hq : ConstantCircularPlane q x.eta x.eta⁻¹) :
    let P := circularTargets x ⟨μ,B,S⟩ (RingHom.id K)
    let P₀ := circularTargets x ⟨μ,0,0⟩ (RingHom.id K)
    let f := circularParticularStep 2 (RingHom.id K) q (fun _ => 0) 1 0 1 x.eta⁻¹
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    let L := -3*B*b^2
    homogeneousComponent 3 ((f P).rawCovariant 1 1 0 P.pitch P.covariantU 0)-
      homogeneousComponent 3 ((f P₀).rawCovariant 1 1 0 P₀.pitch P₀.covariantU 0) =
        circularCrossCubic (w*(-6*a*B+2*b*L)-a^2*S) (-a^2*S) ∧
    homogeneousComponent 3 ((f P).rawCovariant 1 1 0 P.pitch P.covariantV 1)-
      homogeneousComponent 3 ((f P₀).rawCovariant 1 1 0 P₀.pitch P₀.covariantV 1) =
        circularStraightCubic (2*w*b*L+b^2*S) (-2*w*b*L+b^2*S) := by
  intro P P₀ f a b w L
  let q₀ := f P₀
  let r := circularCubicXY B L
  let Δ : DiskPolynomial K := C S*(uPoly^2+vPoly^2)
  have hFP : f P = q₀+r := circularCubicParticular_shift x μ B S q hq
  have hg : ConstantCircularPlane q₀ a b := circularPlane_particular 2 (by decide) q a b hq P₀
  have hj : ConstantCircularPlane (q₀+r) a b := circularPlane_cubicXY q₀ a b B L hg
  obtain ⟨hsU, hsV⟩ := circularCubicShapeCovariant_shift q₀ a b w B L hg.static hg.tangent
    hg.normal hg.binormal
  obtain ⟨hhU, hhV⟩ := circularCubicShearCovariant_shift (q₀+r) hj.order a b S (C w) 0 0
    hj.normal hj.binormal (hj.tangent.homogeneousComponent_eq_zero (by decide))
  obtain ⟨_, _, _, hU, hV⟩ := circularTargets_cubic_shift x μ B S
  have hp : P.pitch = C w+Δ := rfl
  have hp₀ : P₀.pitch = C w := by simp [P₀,w,circularTargets]
  have hR (Q : DiskJetData K) (pitch rhs : DiskPolynomial K) (i : Fin 2) :
      homogeneousComponent 3 (Q.rawCovariant 1 1 0 pitch rhs i) =
      homogeneousComponent 3 (Q.rawCovariant 1 1 0 pitch 0 i)-homogeneousComponent 3 rhs := by
    simp only [DiskJetData.rawCovariant, sub_zero, map_sub]
  have he (i : Fin 2) (rhs rhs₀ answer : DiskPolynomial K)
      (ht : homogeneousComponent 3 rhs = homogeneousComponent 3 rhs₀)
      (hshape : homogeneousComponent 3 ((q₀+r).rawCovariant 1 1 0 (C w) 0 i)-
        homogeneousComponent 3 (q₀.rawCovariant 1 1 0 (C w) 0 i) = answer)
      (hshear : DiskPolynomial K)
      (hsh : homogeneousComponent 3 ((q₀+r).rawCovariant 1 1 0 (C w+Δ) 0 i)-
        homogeneousComponent 3 ((q₀+r).rawCovariant 1 1 0 (C w) 0 i) = hshear) :
      homogeneousComponent 3 ((f P).rawCovariant 1 1 0 P.pitch rhs i)-
        homogeneousComponent 3 ((f P₀).rawCovariant 1 1 0 P₀.pitch rhs₀ i) = answer+hshear := by
    rw [hFP, hp, hp₀, hR, hR q₀ (C w) rhs₀ i, ht]
    linear_combination hshape+hsh
  constructor
  · rw [he 0 _ _ _ (hU 3 (by decide)) hsU _ hhU]
    simp [circularCrossCubic, map_add, map_sub, map_neg, map_mul, map_pow]
    ring
  · rw [he 1 _ _ _ (hV 3 (by decide)) hsV _ hhV]
    simp [circularStraightCubic, map_add, map_sub, map_neg, map_mul, map_pow]
    ring

private def constantCircularThirdCurl (x : CircularParameters K) (y : CircularCompletion K) : DiskPolynomial K :=
  let P := circularTargets x y (RingHom.id K)
  let q := constantCircularSecond x y
  let f := circularParticularStep 2 (RingHom.id K) q (fun _ => 0) 1 0 1 x.eta⁻¹ P
  f.curlRow 3 1 1 0 P.pitch P.covariantU P.covariantV

private theorem constantCircularThirdCurl_coeff (x : CircularParameters K) (y : CircularCompletion K) :
    circularConstantRows x y 1 = transverseCoefficient (constantCircularThirdCurl x y) 2 0 ∧
    circularConstantRows x y 2 = transverseCoefficient (constantCircularThirdCurl x y) 0 2 := by
  simp [circularConstantRows, circularCompatibilityRows, constantCircularThirdCurl, constantCircularSecond,
    constantCircularSecondParticular]

/-- The last two constant compatibility rows are affine in the cubic completion
coordinates at every regular parameter, with the exact determinant pivot `Γ`. -/
theorem circularConstantRows_cubic_affine (x : CircularParameters K) (y : CircularCompletion K) (h : x.Regular) :
    let y₀ : CircularCompletion K := ⟨y.mean,0,0⟩
    ![circularConstantRows x y 1-circularConstantRows x y₀ 1,
      circularConstantRows x y 2-circularConstantRows x y₀ 2] = x.gamma *ᵥ ![y.cubicU,y.shear] := by
  rcases y with ⟨μ,B,S⟩
  intro y₀
  obtain ⟨h₁,h₂⟩ := constantCircularThirdCurl_coeff x ⟨μ,B,S⟩
  obtain ⟨g₁,g₂⟩ := constantCircularThirdCurl_coeff x y₀
  rw [h₁,h₂,g₁,g₂]
  let q := constantCircularSecond x y₀
  have hq : ConstantCircularPlane q x.eta x.eta⁻¹ := constantCircularSecond_plane x y₀
  obtain ⟨hU,hV⟩ := circularCubicParticular_covariantShift x μ B S q hq
  let a := x.eta
  let b := a⁻¹
  let L := -3*B*b^2
  let w := x.w
  let dA := circularCrossCubic (w*(-6*a*B+2*b*L)-a^2*S) (-a^2*S)
  let dC := circularStraightCubic (2*w*b*L+b^2*S) (-2*w*b*L+b^2*S)
  change _ = dA at hU
  change _ = dC at hV
  have hF : constantCircularThirdCurl x ⟨μ,B,S⟩-constantCircularThirdCurl x y₀ = transverseCurl dA dC := by
    unfold constantCircularThirdCurl
    rw [constantCircularSecond_independent x h μ B S]
    unfold DiskJetData.curlRow
    dsimp only []
    rw [← hU, ← hV]
    simp only [transverseCurl, map_sub]
    ring
  have hg := circularGamma_curl_increment x h B S
  change ![transverseCoefficient (transverseCurl dA dC) 2 0,
    transverseCoefficient (transverseCurl dA dC) 0 2] = _ at hg
  rw [← hg, ← hF]
  simp [transverseCoefficient, coeff_sub]

private theorem circularCramer (G : Matrix (Fin 2) (Fin 2) K) (hd : G.det ≠ 0) (u v : K) :
    G *ᵥ ![(G 0 1*v-G 1 1*u)/G.det, (G 1 0*u-G 0 0*v)/G.det] = ![-u,-v] := by
  funext i
  fin_cases i <;> simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · change G 0 0*((G 0 1*v-G 1 1*u)/G.det)+G 0 1*((G 1 0*u-G 0 0*v)/G.det) = -u
    field_simp [hd]
    rw [Matrix.det_fin_two]
    ring
  · change G 1 0*((G 0 1*v-G 1 1*u)/G.det)+G 1 1*((G 1 0*u-G 0 0*v)/G.det) = -v
    field_simp [hd]
    rw [Matrix.det_fin_two]
    ring

/-- Cramer's rule solves all three exact circular constant equations on the
regular ten-parameter chart. -/
theorem solveCircularCompletion_rows (x : CircularParameters K) (h : x.Regular) :
    circularConstantRows x (solveCircularCompletion x) = 0 := by
  let y := solveCircularCompletion x
  let y₀ : CircularCompletion K := ⟨y.mean,0,0⟩
  let F := circularConstantRows x y₀
  have hG : x.gamma.det ≠ 0 := (x.regular_pivots h).2.2.2
  have hm : x.gamma *ᵥ ![y.cubicU,y.shear] = ![-F 1,-F 2] := circularCramer x.gamma hG (F 1) (F 2)
  have hC : ![circularConstantRows x y 1-F 1, circularConstantRows x y 2-F 2] = ![-F 1,-F 2] :=
    (circularConstantRows_cubic_affine x y h).trans hm
  have h₁ := congrFun hC 0
  have h₂ := congrFun hC 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_iff_eq_add, neg_add_cancel] at h₁ h₂
  funext i
  fin_cases i
  · exact solveCircularCompletion_quadratic x h
  · exact h₁
  · exact h₂

/-- The vanishing exact constant compatibility rows determine the circular
completion uniquely on the regular ten-parameter chart. -/
theorem circularConstantRows_eq_zero_iff (x : CircularParameters K) (h : x.Regular) (y : CircularCompletion K) :
    circularConstantRows x y = 0 ↔ y = solveCircularCompletion x := by
  let z := solveCircularCompletion x
  have hz : circularConstantRows x z = 0 := solveCircularCompletion_rows x h
  refine ⟨fun hy => ?_, fun he => he.symm ▸ hz⟩
  have hy₀ := congrFun hy 0
  have hz₀ := congrFun hz 0
  change circularConstantRows x y 0 = 0 at hy₀
  change circularConstantRows x z 0 = 0 at hz₀
  rw [circularConstantRow_quadratic_affine x y h] at hy₀
  rw [circularConstantRow_quadratic_affine x z h] at hz₀
  have hm₀ : x.alpha*(y.mean-z.mean) = 0 := by linear_combination hy₀-hz₀
  have hm : y.mean = z.mean :=
    sub_eq_zero.mp ((mul_eq_zero.mp hm₀).resolve_left (x.regular_pivots h).2.2.1)
  have hyG := circularConstantRows_cubic_affine x y h
  have hzG := circularConstantRows_cubic_affine x z h
  dsimp only [] at hyG hzG
  rw [hy, hm] at hyG
  rw [hz] at hzG
  have hG : x.gamma *ᵥ ![y.cubicU,y.shear] = x.gamma *ᵥ ![z.cubicU,z.shear] := hyG.symm.trans hzG
  have h0 := congrFun hG 0
  have h1 := congrFun hG 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hc : x.gamma.det*(y.cubicU-z.cubicU) = 0 := by
    rw [Matrix.det_fin_two]
    linear_combination x.gamma 1 1*h0-x.gamma 0 1*h1
  have hs : x.gamma.det*(y.shear-z.shear) = 0 := by
    rw [Matrix.det_fin_two]
    linear_combination x.gamma 0 0*h1-x.gamma 1 0*h0
  have hG₀ := (x.regular_pivots h).2.2.2
  have hC := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hG₀)
  have hS := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hG₀)
  change CircularCompletion.mk y.mean y.cubicU y.shear = CircularCompletion.mk z.mean z.cubicU z.shear
  rw [hm,hC,hS]

end

end GarrenBoozer.Generic
