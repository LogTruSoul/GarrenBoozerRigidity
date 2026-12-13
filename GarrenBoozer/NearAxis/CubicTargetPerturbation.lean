import GarrenBoozer.NearAxis.BoozerTargetNaturality

namespace GarrenBoozer.NearAxis

open MvPolynomial

variable {R : Type*} [CommRing R]

private theorem vanishesBelow_one_of_constantCoeff (p : DiskPolynomial R)
    (h : constantCoeff p = 0) : VanishesBelow 1 p := by
  intro j hj
  have h : j = 0 := (Finsupp.degree_eq_zero_iff j).mp (by omega)
  subst j
  assumption

private theorem vanishesBelow_one_sub_axis (p : DiskPolynomial R) :
    VanishesBelow 1 (p-C (p.coeff 0)) := by
  apply vanishesBelow_one_of_constantCoeff
  rw [map_sub,constantCoeff_C]
  exact sub_self _

private theorem jetEq_three_of_diff {p q : DiskPolynomial R}
    (h : VanishesBelow 4 (p-q)) : JetEq 3 p q := by
  intro j hj
  have h := h j (by omega)
  simpa only [coeff_sub,sub_eq_zero] using h

/-- When a weight has axis value one, it acts as the identity on
the cubic part of a cubic perturbation. -/
theorem cubic_perturbation_mul_of_axis_one (W z : DiskPolynomial R)
    (hW : W.coeff 0 = 1) (hz : VanishesBelow 3 z) : JetEq 3 (W*z) z := by
  apply jetEq_three_of_diff
  have hW₁ := vanishesBelow_one_sub_axis W
  rw [hW,map_one] at hW₁
  rw [show W*z-z = (W-1)*z by ring]
  exact hW₁.mul hz

/-- A cubic perturbation passes through the finite reciprocal
with the derivative of inversion at the supplied axis value. -/
theorem transverseInverseWith_cubic_perturbation
    (p z : DiskPolynomial R) (r : R) (hz : VanishesBelow 3 z) :
    JetEq 3 (transverseInverseWith 3 (p+z) r) (transverseInverseWith 3 p r-C (r*r)*z) := by
  let A := -(C r*(p-C (p.coeff 0)))
  let E := -(C r*z)
  have hA : VanishesBelow 1 A := by
    simpa only [A,zero_sub] using (VanishesBelow.zero 1).sub ((vanishesBelow_one_sub_axis p).mul_left (C r))
  have hE : VanishesBelow 3 E := by
    simpa only [E,zero_sub] using (VanishesBelow.zero 3).sub (hz.mul_left (C r))
  have hB : VanishesBelow 1 (A+E) := hA.add (hE.mono (by decide))
  have hv : (p+z).coeff 0 = p.coeff 0 := by
    change constantCoeff (p+z) = constantCoeff p
    rw [map_add,show constantCoeff z = 0 from hz 0 (by simp),add_zero]
  have hEq (q : DiskPolynomial R) :
      transverseInverseWith 3 q r =
        let V := -(C r*(q-C (q.coeff 0)))
        C r*(1+V+V^2+V^3) := by
    norm_num [transverseInverseWith,Finset.sum_range_succ]
  have hArg : -(C r*((p+z)-C ((p+z).coeff 0))) = A+E := by
    rw [hv]
    dsimp [A,E]
    ring
  have hdiff : transverseInverseWith 3 (p+z) r - (transverseInverseWith 3 p r-C (r*r)*z) =
      C r*(E*((A+E)+A+((A+E)^2+(A+E)*A+A^2))) := by
    rw [hEq (p+z),hEq p]
    dsimp only
    rw [hArg,show -(C r*(p-C (p.coeff 0))) = A from rfl,map_mul]
    dsimp only [E]
    ring
  have hMixed : VanishesBelow 1 ((A+E)+A+((A+E)^2+(A+E)*A+A^2)) := by
    rw [pow_two,pow_two]
    exact (hB.add hA).add
      ((((hB.mul hB).add (hB.mul hA)).add (hA.mul hA)).mono (by decide))
  have hzero := ((hE.mul hMixed).mul_left (C r))
  rw [← hdiff] at hzero
  exact jetEq_three_of_diff hzero

/-- To cubic order, a cubic correction to normalized strength changes
its inverse square by minus twice the correction. -/
theorem normalized_inverseSquareWith_cubic_perturbation
    (b z : DiskPolynomial R) (hb : b.coeff 0 = 1) (hz : VanishesBelow 3 z) :
    JetEq 3 (transverseInverseWith 3 ((b+z)*(b+z)) 1)
       (transverseInverseWith 3 (b*b) 1-2*z) := by
  let y := 2*b*z+z*z
  have hSquare : (b+z)*(b+z) = b*b+y := by dsimp [y]; ring
  have hy : VanishesBelow 3 y :=
    (hz.mul_left (2*b)).add ((hz.mul hz).mono (by decide))
  have hShift := transverseInverseWith_cubic_perturbation (b*b) y 1 hy
  rw [← hSquare,one_mul,map_one,one_mul] at hShift
  have hy₁ : JetEq 3 y (2*z) := by
    apply jetEq_three_of_diff
    have he : y-2*z = 2*((b-1)*z)+z*z := by dsimp [y]; ring
    rw [he]
    have h₁ := vanishesBelow_one_sub_axis b
    rw [hb,map_one] at h₁
    exact ((h₁.mul hz).mul_left 2).add ((hz.mul hz).mono (by decide))
  intro j hj
  rw [hShift j hj,coeff_sub,coeff_sub,hy₁ j hj]

private theorem cubic_perturbation_mul (W z : DiskPolynomial R) (hz : VanishesBelow 3 z) :
    JetEq 3 (W*z) (C (W.coeff 0)*z) := by
  apply jetEq_three_of_diff
  rw [← sub_mul]
  exact (vanishesBelow_one_sub_axis W).mul hz

/-- In any finite Boozer profile, changing only cubic strength keeps
the retained Jacobian and covariant targets. The metric response has
the derivative of the inverse square at the supplied axis strength. -/
theorem boozerTargets_cubic_perturbation
    (B₀ ι₀ ι₂ I₂ I₄ G₀ G₂ G₄ reciprocal : R) (β b z : DiskPolynomial R)
    (hz : VanishesBelow 3 z) :
    let old := boozerTargetsFromRadialCoefficients B₀ ι₀ ι₂ I₂ I₄ G₀ G₂ G₄ reciprocal β b
    let new := boozerTargetsFromRadialCoefficients B₀ ι₀ ι₂ I₂ I₄ G₀ G₂ G₄ reciprocal β (b+z)
    JetEq 2 (new 0) (old 0) ∧
      JetEq 3 (new 1) (old 1-C (2*G₀^2*reciprocal^3)*z) ∧
      JetEq 3 (new 2) (old 2) ∧ JetEq 3 (new 3) (old 3) := by
  intro old new
  let q : DiskPolynomial R := uPoly^2+vPoly^2
  let I : DiskPolynomial R := C I₂+C I₄*q
  let H : DiskPolynomial R := C G₀+C G₂*q+C G₄*q^2+truncate 2 ((C ι₀+C ι₂*q)*I)*q
  let r := reciprocal
  let T := H*transverseInverseWith 3 (b*b) (r*r)
  let T' := H*transverseInverseWith 3 ((b+z)*(b+z)) (r*r)
  let S := H*transverseInverseWith 3 b r
  let S' := H*transverseInverseWith 3 (b+z) r
  let y := b*z+z*b+z*z
  have H₀ : H.coeff 0 = G₀ := by
    have hq : constantCoeff q = 0 := by simp [q,uPoly,vPoly]
    change constantCoeff H = G₀
    simp only [H,map_add,map_mul,map_pow,constantCoeff_C,hq,mul_zero,
      zero_pow (by decide : 2 ≠ 0),add_zero]
  have hS₀ : S.coeff 0 = G₀*r := by
    change constantCoeff S = _
    rw [show S = H*transverseInverseWith 3 b r from rfl,map_mul,show constantCoeff H = G₀ from H₀]
    have h : constantCoeff (transverseInverseWith 3 b r) = r := by
      simp [transverseInverseWith,Finset.sum_range_succ,show constantCoeff b = b.coeff 0 from rfl]
    rw [h]
  have hSquare : (b+z)*(b+z) = b*b+y := by dsimp [y]; ring
  have hy : VanishesBelow 3 y := by
    rw [show y = b*z+b*z+z*z by dsimp [y]; ring]
    exact ((hz.mul_left b).add (hz.mul_left b)).add ((hz.mul hz).mono (by decide))
  let dT := H*(C ((r*r)*(r*r))*y)
  have hT : JetEq 3 T' (T-dT) := by
    rw [show T' = H*transverseInverseWith 3 ((b+z)*(b+z)) (r*r) from rfl,hSquare,← mul_sub]
    exact (show JetEq 3 H H from fun _ _ => rfl).mul
      (transverseInverseWith_cubic_perturbation (b*b) y (r*r) hy)
  have hT3 : VanishesBelow 3 dT := (hy.mul_left _).mul_left H
  let measureFactor := G₀*(r*r)
  have hS : JetEq 3 S' (S-C measureFactor*z) := by
    have h := (show JetEq 3 H H from fun _ _ => rfl).mul
      (transverseInverseWith_cubic_perturbation b z r hz)
    intro j hj
    rw [h j hj,mul_sub,coeff_sub,coeff_sub,← mul_assoc,
      cubic_perturbation_mul (H*C (r*r)) z hz j hj]
    have hW : (H*C (r*r)).coeff 0 = measureFactor := by
      change constantCoeff (H*C (r*r)) = _
      simp only [map_mul,constantCoeff_C,show constantCoeff H = G₀ from H₀,measureFactor]
    rw [hW]
  have hMetric : JetEq 3 (S'*S') (S*S-C (2*G₀^2*r^3)*z) := by
    let W := C (2 : R)*S*C measureFactor
    have hW : W.coeff 0 = 2*G₀^2*r^3 := by
      change constantCoeff W = _
      simp only [W,map_mul,constantCoeff_C,show constantCoeff S = _ from hS₀,measureFactor]
      ring
    have h2 : VanishesBelow 3 (C measureFactor*z) := hz.mul_left _
    intro j hj
    rw [(hS.mul hS) j hj,show (S-C measureFactor*z)*(S-C measureFactor*z) =
      (S*S-W*z)+(C measureFactor*z)*(C measureFactor*z) by
        dsimp only [W]; rw [map_ofNat]; ring,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply,(h2.mul h2) j (by omega),add_zero,coeff_sub,coeff_sub,
      cubic_perturbation_mul W z hz j hj,hW]
  have hCov (F : DiskPolynomial R) (hF : VanishesBelow 1 F) :
      JetEq 3 (T'*F) (T*F) := by
    intro j hj
    rw [(hT.mul (show JetEq 3 F F from fun _ _ => rfl)) j hj,sub_mul,coeff_sub,
      (hT3.mul hF) j (by omega),sub_zero]
  refine ⟨?_,hMetric,?_,?_⟩
  · change JetEq 2 (C B₀*T') (C B₀*T)
    intro j hj
    rw [coeff_C_mul,coeff_C_mul,hT j (by omega),coeff_sub,hT3 j (by omega),sub_zero]
  · apply hCov
    apply vanishesBelow_one_of_constantCoeff
    simp
  · apply hCov
    apply vanishesBelow_one_of_constantCoeff
    simp

/-- With unit reference scalars the metric weight reduces to two. -/
theorem normalized_boozerTargets_cubic_perturbation
    (ι₀ ι₂ I₂ I₄ G₂ G₄ : R) (β b z : DiskPolynomial R)
    (_hb : b.coeff 0 = 1) (hz : VanishesBelow 3 z) :
    let old := boozerTargetsFromRadialCoefficients 1 ι₀ ι₂ I₂ I₄ 1 G₂ G₄ 1 β b
    let new := boozerTargetsFromRadialCoefficients 1 ι₀ ι₂ I₂ I₄ 1 G₂ G₄ 1 β (b+z)
    JetEq 2 (new 0) (old 0) ∧ JetEq 3 (new 1) (old 1-2*z) ∧
      JetEq 3 (new 2) (old 2) ∧ JetEq 3 (new 3) (old 3) := by
  simpa only [one_pow,mul_one,map_ofNat] using
    boozerTargets_cubic_perturbation 1 ι₀ ι₂ I₂ I₄ 1 G₂ G₄ 1 β b z hz

end GarrenBoozer.NearAxis
