import GarrenBoozer.NearAxis.BoozerTargetNaturality
import GarrenBoozer.NearAxis.PressureStrengthJet
import GarrenBoozer.NearAxis.ClosedCovariantRows

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

private theorem firstOrder_radial_const (c : ℝ) (q : DiskPolynomial ℝ)
    (hq : VanishesBelow 2 q) : JetEq 1 (C c+q) (C c) := by
  intro i hi
  simp [hq i (by omega)]

/-- The normalized axis and leading scalar targets of the physical
Boozer equations. This extraction precedes the determination of the
reference pitch and the higher circular profile coefficients. -/
theorem normalizedBoozerTargets_first (w shear I₂ I₄ G₂ G₄ η : ℝ)
    (β b : DiskPolynomial ℝ) (hb : JetEq 1 b (1+C η*uPoly)) :
    let P := boozerTargetsFromRadialCoefficients 1 w shear I₂ I₄ 1 G₂ G₄ 1 β b
    (P 0).coeff 0 = 1 ∧ homogeneousComponent 1 (P 1) = -(C (2*η)*uPoly) ∧
      (P 2).coeff 0 = 0 ∧ (P 3).coeff 0 = 0 ∧
      homogeneousComponent 1 (P 2) = C (β.coeff 0)*uPoly-C I₂*vPoly ∧
      homogeneousComponent 1 (P 3) = C (β.coeff 0)*vPoly+C I₂*uPoly := by
  intro P
  let U : DiskPolynomial ℝ := uPoly
  let V : DiskPolynomial ℝ := vPoly
  let L := C η*U
  let q := U^2+V^2
  let i := C I₂+C I₄*q
  let H := 1+C G₂*q+C G₄*q^2+(truncate 2 ((C w+C shear*q)*i))*q
  let s := H*transverseInverseWith 3 b 1
  let t := H*transverseInverseWith 3 (b*b) 1
  let A := β*U-i*V
  let V₀ := β*V+i*U
  have hU : U.IsHomogeneous 1 := isHomogeneous_X _ _
  have hV : V.IsHomogeneous 1 := isHomogeneous_X _ _
  have hL : VanishesBelow 1 L := vanishesBelow_of_homogeneous (hU.C_mul η)
  have hq : VanishesBelow 2 q := vanishesBelow_of_homogeneous ((hU.pow 2).add (hV.pow 2))
  have hh : JetEq 1 H 1 := by
    have hq₂ : VanishesBelow 2 (q^2) := by
      rw [pow_two]
      exact (hq.mul hq).mono (by decide)
    have hr : VanishesBelow 2 (C G₂*q+C G₄*q^2+(truncate 2 ((C w+C shear*q)*i))*q) := by
      exact ((hq.mul_left _).add (hq₂.mul_left _)).add (hq.mul_left _)
    have he : H = C 1+(C G₂*q+C G₄*q^2+(truncate 2 ((C w+C shear*q)*i))*q) := by
      dsimp only [H]
      rw [map_one]
      abel
    rw [he]
    simpa only [map_one] using firstOrder_radial_const 1 _ hr
  have hi : JetEq 1 i (C I₂) := firstOrder_radial_const I₂ _ (hq.mul_left _)
  have hb₀ : b.coeff 0 = 1 := by
    have hz := hL 0 (by simp)
    have h := hb 0 (by simp)
    change b.coeff 0 = (1+L).coeff 0 at h
    simpa [hz] using h
  have hbb₀ : (b*b).coeff 0 = 1 := by
    change constantCoeff (b*b) = 1
    rw [map_mul,show constantCoeff b = 1 from hb₀,one_mul]
  have hOneMinusL : JetEq 1 ((1-L)*b) 1 := by
    have h := (show JetEq 1 (1-L) (1-L) from fun _ _ => rfl).mul hb
    have he : (1-L)*(1+L) = 1-L*L := by ring
    rw [he] at h
    intro j hj
    exact (h j hj).trans (by simp [(hL.mul hL) j (by omega)])
  have hOneMinus : JetEq 1 (transverseInverseWith 3 b 1) (1-L) := by
    have he : transverseInverseWith 3 b 1 = transverseInverse 3 b := by
      simpa only [hb₀,inv_one] using transverseInverseWith_eq 3 b
    rw [he]
    have h₃ := transverseInverse_correct 3 b (hb₀.symm ▸ one_ne_zero)
    have h₁ := transverseInverse_agrees (hb₀.symm ▸ one_ne_zero) hOneMinusL
    have h₃' := transverseInverse_agrees (n := 1) (hb₀.symm ▸ one_ne_zero)
      (fun j hj => h₃ j (by omega))
    exact fun j hj => (h₃' j hj).symm.trans (h₁ j hj)
  have hTwo : JetEq 1 ((1-2*L)*(b*b)) 1 := by
    have h := hOneMinusL.mul hOneMinusL
    have hReorder : ((1-L)*b)*((1-L)*b) = ((1-L)*(1-L))*(b*b) := by ac_rfl
    rw [hReorder,one_mul] at h
    have he : (1-L)*(1-L) = (1-2*L)+L*L := by ring
    have hLin : JetEq 1 ((1-L)*(1-L)) (1-2*L) := by
      intro j hj
      simp [he,(hL.mul hL) j (by omega)]
    have hProd := hLin.mul (show JetEq 1 (b*b) (b*b) from fun _ _ => rfl)
    exact fun j hj => (hProd j hj).symm.trans (h j hj)
  have hInverseTwo : JetEq 1 (transverseInverseWith 3 (b*b) 1) (1-2*L) := by
    have he : transverseInverseWith 3 (b*b) 1 = transverseInverse 3 (b*b) := by
      simpa only [hbb₀,inv_one] using transverseInverseWith_eq 3 (b*b)
    rw [he]
    have h₃ := transverseInverse_correct 3 (b*b) (hbb₀.symm ▸ one_ne_zero)
    have h₁ := transverseInverse_agrees (hbb₀.symm ▸ one_ne_zero) hTwo
    have h₃' := transverseInverse_agrees (n := 1) (hbb₀.symm ▸ one_ne_zero)
      (fun j hj => h₃ j (by omega))
    exact fun j hj => (h₃' j hj).symm.trans (h₁ j hj)
  have hs : JetEq 1 s (1-L) := by simpa only [one_mul] using hh.mul hOneMinus
  have ht : JetEq 1 t (1-2*L) := by simpa only [one_mul] using hh.mul hInverseTwo
  have ht₀ : t.coeff 0 = 1 := by
    have hz := hL 0 (by simp)
    simpa only [coeff_sub,one_mul] using (ht 0 (by simp)).trans (by
      change constantCoeff (1-2*L) = 1
      rw [map_sub,map_one,map_mul,show constantCoeff L = 0 from hz,mul_zero,sub_zero])
  have hss : JetEq 1 (s*s) (1-2*L) := by
    have h := hs.mul hs
    have he : (1-L)*(1-L) = (1-2*L)+L*L := by ring
    rw [he] at h
    intro j hj
    exact (h j hj).trans (by simp [(hL.mul hL) j (by omega)])
  have hP : P = ![t,s*s,t*A,t*V₀] := by
    simp only [P,boozerTargetsFromRadialCoefficients,U,V,q,i,H,s,t,A,V₀,map_one,one_mul]
  have htA (m n : DiskPolynomial ℝ) (hm : m.IsHomogeneous 1)
      (hn : n.IsHomogeneous 1) (σ : ℝ) :
      let Q := β*m+(C σ*i)*n
      (t*Q).coeff 0 = 0 ∧ homogeneousComponent 1 (t*Q) =
        C (β.coeff 0)*m+(C σ*C I₂)*n := by
    intro Q
    have hm₀ := vanishesBelow_of_homogeneous hm
    have hn₀ := vanishesBelow_of_homogeneous hn
    have hQ : VanishesBelow 1 Q := (hm₀.mul_left _).add (hn₀.mul_left _)
    have htOne : JetEq 0 t 1 := by
      intro j hj
      have hj₀ : j = 0 := (Finsupp.degree_eq_zero_iff j).mp (by omega)
      simpa [hj₀] using ht₀
    have hβ : JetEq 0 β (C (β.coeff 0)) := by
      intro j hj
      have hj₀ : j = 0 := (Finsupp.degree_eq_zero_iff j).mp (by omega)
      simp [hj₀]
    have hBase := (htOne.mul_right_of_order hQ).homogeneous_eq (by decide : 1 ≤ 0+1)
    refine ⟨(hQ.mul_left t) 0 (by simp),?_⟩
    rw [one_mul] at hBase
    rw [hBase]
    have hw := (hβ.mul_right_of_order hm₀).homogeneous_eq (by decide : 1 ≤ 0+1)
    have hI := (show JetEq 1 (C σ) (C σ) from fun _ _ => rfl).mul hi
    have hz := (hI.mul_right_of_order hn₀).homogeneous_eq (by decide : 1 ≤ 1+1)
    have hn' : ((C σ*C I₂)*n).IsHomogeneous 1 := by
      rw [mul_assoc]
      exact (hn.C_mul I₂).C_mul σ
    simp only [Q,map_add,hw,hz,homogeneousComponent_eq_self (hm.C_mul _),homogeneousComponent_eq_self hn']
  have hA := htA U V hU hV (-1)
  have hV₀ := htA V U hV hU 1
  rw [hP]
  refine ⟨ht₀,?_,?_,?_,?_,?_⟩
  · change homogeneousComponent 1 (s*s) = -(C (2*η)*U)
    rw [hss.homogeneous_eq le_rfl,map_sub,homogeneousComponent_eq_zero 1 1 (by simp),zero_sub]
    have he : 2*L = C (2*η)*U := by simp [L,map_mul,mul_assoc,map_ofNat]
    rw [he,homogeneousComponent_eq_self (hU.C_mul _)]
  · simpa [A,sub_eq_add_neg] using hA.1
  · simpa [V₀] using hV₀.1
  · simpa [A,sub_eq_add_neg] using hA.2
  · simpa [V₀] using hV₀.2

end

end GarrenBoozer.NearAxis
