import GarrenBoozer.NearAxis.QuadraticAmplitudePolynomial
import GarrenBoozer.NearAxis.PlanarJacobianUpdate
import GarrenBoozer.NearAxis.ResidualVariation
import GarrenBoozer.NearAxis.FreeBinormal
import GarrenBoozer.Pressure.RawStrengthResponse
import GarrenBoozer.Pressure.SecondAmplitudeUniqueness

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Matrix AmplitudeTwo

noncomputable section

local notation "A" => AmplitudeTwo ℂ
local notation "I₂" => AmplitudeTwo.insertQuadraticDisk
local notation "π₀" => AmplitudeTwo.constantHom

private def insertShape (q : DiskJetData ℂ) : DiskJetData A :=
  ⟨fun i => I₂ (q.shape i), fun i => I₂ (q.toroidal i)⟩

private theorem insertedPartial (q : DiskJetData ℂ) (j : Fin 2) (i : Fin 3) :
    (insertShape q).partial j i = I₂ (q.partial j i) :=
  insertQuadraticDisk_pderiv _ _

private theorem insertedFieldLineChange (q : DiskJetData ℂ) (L κ τ : A)
    (pitch : DiskPolynomial A) (i : Fin 3) :
    (insertShape q).fieldLineChange L κ τ pitch i =
      I₂ (q.fieldLineChange (π₀ L) (π₀ κ) (π₀ τ) (MvPolynomial.map π₀ pitch) i) := by
  have h (p : DiskPolynomial A) (u v : DiskPolynomial ℂ) :
      p*(I₂ u-I₂ v) = I₂ (MvPolynomial.map π₀ p*(u-v)) := by
    rw [← insertQuadraticDisk_sub,mul_insertQuadraticDisk]
  fin_cases i <;>
    simp [DiskJetData.fieldLineChange, DiskJetData.toroidalChange, insertShape,
      show ∀ j i, pderiv j (I₂ (q.shape i)) = I₂ (q.partial j i) from insertedPartial q,
      DiskJetData.partial, h, mul_insertQuadraticDisk,
      insertQuadraticDisk_add, insertQuadraticDisk_sub, uPoly, vPoly]

private theorem insertMul (p : DiskPolynomial ℂ) (q : DiskPolynomial A) :
    I₂ p*q = I₂ (p*MvPolynomial.map π₀ q) := by
  rw [mul_comm, mul_insertQuadraticDisk, mul_comm]

private theorem pureQuadratic_rawCovariant (q : DiskJetData A) (r : DiskJetData ℂ)
    (L κ τ : A) (pitch rhs : DiskPolynomial A) (j : Fin 2) :
    (q+insertShape r).rawCovariant L κ τ pitch rhs j-q.rawCovariant L κ τ pitch rhs j =
      I₂ (((q.map π₀)+r).rawCovariant (π₀ L) (π₀ κ) (π₀ τ) (MvPolynomial.map π₀ pitch) 0 j-
        (q.map π₀).rawCovariant (π₀ L) (π₀ κ) (π₀ τ) (MvPolynomial.map π₀ pitch) 0 j-
        r.fieldLineChange (π₀ L) (π₀ κ) (π₀ τ) (MvPolynomial.map π₀ pitch) ⬝ᵥ r.partial j) := by
  have hm (i : Fin 3) : MvPolynomial.map π₀ (q.fieldLine L κ τ pitch i) =
      (q.map π₀).fieldLine (π₀ L) (π₀ κ) (π₀ τ) (MvPolynomial.map π₀ pitch) i := by
    fin_cases i <;> simp [DiskJetData.fieldLine, DiskJetData.fieldLineChange,
      DiskJetData.toroidalChange, DiskJetData.map, DiskJetData.partial, pderiv_map, uPoly, vPoly]
  have hp (i : Fin 3) : MvPolynomial.map π₀ (q.partial j i) = (q.map π₀).partial j i := by
    simp [DiskJetData.partial,DiskJetData.map,pderiv_map]
  simp only [DiskJetData.rawCovariant, DiskJetData.fieldLine_add, DiskJetData.partial_add,
    dotProduct, Fin.sum_univ_three, Pi.add_apply, mul_add, add_mul, insertedPartial,
    insertedFieldLineChange, mul_insertQuadraticDisk, insertMul,
    map_constantHom_insertQuadraticDisk, zero_mul, insertQuadraticDisk_zero, hm, hp,
    insertQuadraticDisk_add, insertQuadraticDisk_sub, sub_zero]
  ring

private theorem cubicForm_homogeneous (z : Fin 4 → ℂ) :
    (cubicDiskForm z).IsHomogeneous 3 := by
  have hu (n : ℕ) : ((uPoly : DiskPolynomial ℂ)^n).IsHomogeneous n := by
    simpa [uPoly] using isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) n
  have hv (n : ℕ) : ((vPoly : DiskPolynomial ℂ)^n).IsHomogeneous n := by
    simpa [vPoly] using isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) n
  exact (((hu 3).C_mul _).add (((hu 2).C_mul _).mul (isHomogeneous_X _ _))).add
    (((isHomogeneous_X ℂ (0 : Fin 2)).C_mul _).mul (hv 2)) |>.add ((hv 3).C_mul _)

private theorem binormal_homogeneous (z : Fin 4 → ℂ) :
    (strengthBinormal z).IsHomogeneous 3 := by
  have hu := isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) 2
  have hv := isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) 2
  have h₃ := isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) 3
  exact ((((hu.C_mul _).mul (isHomogeneous_X _ _)).add
    (((isHomogeneous_X ℂ (0 : Fin 2)).C_mul _).mul hv)).add (h₃.C_mul _)).neg

private def strengthCorrection (d : ℂ) (z : Fin 4 → ℂ) : DiskJetData ℂ :=
  ⟨![cubicDiskForm z,strengthBinormal z,0], ![C d*cubicDiskForm z,C d*strengthBinormal z,0]⟩

/-- The circular cubic shape correction carried by the positive doubled mode. -/
def modalStrengthCorrection (d : ℂ) (z : Fin 4 → ℂ) : DiskJetData A :=
  insertShape (strengthCorrection (2*d) z)

theorem modalStrengthCorrection_tangent_zero (d : ℂ) (z : Fin 4 → ℂ) :
    (modalStrengthCorrection d z).shape 2 = 0 ∧ (modalStrengthCorrection d z).toroidal 2 = 0 := by
  simp [modalStrengthCorrection,insertShape,strengthCorrection]

private theorem strengthCorrection_order (d : ℂ) (z : Fin 4 → ℂ) :
    (strengthCorrection d z).VanishesBelow 3 := by
  have hx := vanishesBelow_of_homogeneous (cubicForm_homogeneous z)
  have hy := vanishesBelow_of_homogeneous (binormal_homogeneous z)
  intro i
  fin_cases i
  · exact ⟨hx,hx.mul_left _⟩
  · exact ⟨hy,hy.mul_left _⟩
  · exact ⟨.zero _,.zero _⟩

theorem modalStrengthCorrection_order (d : ℂ) (z : Fin 4 → ℂ) :
    (modalStrengthCorrection d z).VanishesBelow 3 := fun i =>
  ⟨insertQuadraticDisk_vanishesBelow _ (strengthCorrection_order _ _ i).1,
    insertQuadraticDisk_vanishesBelow _ (strengthCorrection_order _ _ i).2⟩

theorem modalStrengthCorrection_toroidal (d : ℂ) (z : Fin 4 → ℂ) (i : Fin 3) :
    (modalStrengthCorrection d z).toroidal i =
      diskAmplitudeAngle d ((modalStrengthCorrection d z).shape i) := by
  apply MvPolynomial.ext
  intro j
  fin_cases i <;> simp [modalStrengthCorrection,insertShape,strengthCorrection,
    coeff_insertQuadraticDisk,AmplitudeTwo.angle,pureQuadratic]
  · rw [← map_mul C,coeff_C_mul]
  · rw [← map_mul C,coeff_C_mul]
  · rfl

private def unitCircleLeading : DiskJetData ℂ :=
  ⟨![uPoly,vPoly,0],0⟩

private theorem unitCircleLeading_order : unitCircleLeading.VanishesBelow 1 := by
  intro i
  fin_cases i
  · exact ⟨vanishesBelow_of_homogeneous (isHomogeneous_X _ _),.zero _⟩
  · exact ⟨vanishesBelow_of_homogeneous (isHomogeneous_X _ _),.zero _⟩
  · exact ⟨.zero _,.zero _⟩

private def polarDerivative (q : DiskJetData ℂ) (i : Fin 3) :=
  uPoly*q.partial 1 i-vPoly*q.partial 0 i

private theorem polarDerivative_order {q : DiskJetData ℂ} {n : ℕ} (hn : 0 < n)
    (hq : q.VanishesBelow n) (i : Fin 3) : VanishesBelow n (polarDerivative q i) := by
  have hu := vanishesBelow_of_homogeneous (isHomogeneous_X ℂ (0 : Fin 2))
  have hv := vanishesBelow_of_homogeneous (isHomogeneous_X ℂ (1 : Fin 2))
  have h (j : Fin 2) : VanishesBelow (n-1) (q.partial j i) :=
    ((hq i).1.mono (by omega : n-1+1 ≤ n)).pderiv j
  simpa only [show 1+(n-1)=n by omega,polarDerivative,uPoly,vPoly] using
    (hu.mul (h 1)).sub (hv.mul (h 0))

private theorem rawCovariant_cubicResponse_ignorePitchExtension (q r : DiskJetData ℂ)
    (p e : DiskPolynomial ℂ) (j : Fin 2) (hq : q.VanishesBelow 1) (hr : r.VanishesBelow 3)
    (he : VanishesBelow 1 e) :
    homogeneousComponent 3 ((q+r).rawCovariant 1 1 0 (p+e) 0 j-
      q.rawCovariant 1 1 0 (p+e) 0 j) =
    homogeneousComponent 3 ((q+r).rawCovariant 1 1 0 p 0 j-q.rawCovariant 1 1 0 p 0 j) := by
  let Δ (p : DiskPolynomial ℂ) :=
    (q+r).rawCovariant 1 1 0 p 0 j-q.rawCovariant 1 1 0 p 0 j
  have h : Δ (p+e)-Δ p =
      (fun i => e*polarDerivative q i) ⬝ᵥ r.partial j +
      (fun i => e*polarDerivative r i) ⬝ᵥ (q+r).partial j := by
    simp [Δ,DiskJetData.rawCovariant,DiskJetData.fieldLine,DiskJetData.fieldLineChange,
      DiskJetData.toroidalChange_add,DiskJetData.partial_add,polarDerivative,dotProduct,
      Fin.sum_univ_three,add_mul,mul_add]
    ring
  have h₁ : VanishesBelow 4 ((fun i => e*polarDerivative q i) ⬝ᵥ r.partial j) :=
    dot_vanishesBelow (fun i => he.mul (polarDerivative_order (by decide) hq i))
      (fun i => (hr i).1.pderiv j)
  have h₂ : VanishesBelow 4 ((fun i => e*polarDerivative r i) ⬝ᵥ (q+r).partial j) :=
    dot_vanishesBelow (fun i => he.mul (polarDerivative_order (by decide) hr i))
      (fun i => vanishesBelow_zero ((q+r).partial j i))
  have hh := (h₁.add h₂).homogeneousComponent_eq_zero (by decide : 3 < 4)
  rwa [← h,map_sub,sub_eq_zero] at hh

/-- The retained covariant curl of a modal shape changes by the staged
response polynomial, with the normalization at the doubled frequency. -/
theorem modalStrengthCorrection_curl (q : DiskJetData A) (κ τ : A)
    (pitch rhsU rhsV : DiskPolynomial A) (d : ℂ) (z : Fin 4 → ℂ)
    (hκ : κ.constant = 1) (hτ : τ.constant = 0)
    (hp : (pitch.coeff 0).constant = 1/3)
    (hBase : ∃ high : DiskJetData ℂ, high.VanishesBelow 2 ∧
      q.map π₀ = ⟨![uPoly,vPoly,0],0⟩+high) :
    (q+modalStrengthCorrection d z).curlRow 3 1 κ τ pitch rhsU rhsV =
      q.curlRow 3 1 κ τ pitch rhsU rhsV+I₂ (strengthResponseCurl (2*d) z) := by
  obtain ⟨high,hhigh,hq⟩ := hBase
  let r := strengthCorrection (2*d) z
  let p := MvPolynomial.map π₀ pitch
  let e := p-C (1/3)
  have hr := strengthCorrection_order (2*d) z
  have he : VanishesBelow 1 e := by
    intro i hi
    have hz : i = 0 := (Finsupp.degree_eq_zero_iff i).mp (by omega)
    subst i
    simp [e,p,coeff_map,hp]
  change q.map π₀ = unitCircleLeading+high at hq
  have h (rhs : DiskPolynomial A) (j : Fin 2) :
      homogeneousComponent 3 ((q+modalStrengthCorrection d z).rawCovariant 1 κ τ pitch rhs j) =
        homogeneousComponent 3 (q.rawCovariant 1 κ τ pitch rhs j)+
          I₂ (homogeneousComponent 3 ((strengthResponseShape (2*d) z).rawCovariant
            1 1 0 (C (1/3)) 0 j-unitCircleLeading.rawCovariant 1 1 0 (C (1/3)) 0 j)) := by
    have hh := congrArg (homogeneousComponent 3) (pureQuadratic_rawCovariant q r 1 κ τ pitch rhs j)
    have hhOrder : VanishesBelow 5 (r.fieldLineChange 1 1 0 p ⬝ᵥ r.partial j) :=
      dot_vanishesBelow (hr.fieldLineChange 1 1 0 p) (fun i => (hr i).1.pderiv j)
    rw [map_sub,homogeneousComponent_insertQuadraticDisk,
      show π₀ κ = 1 from hκ,show π₀ τ = 0 from hτ,show π₀ (1 : A) = 1 from map_one _,
      hq,map_sub,hhOrder.homogeneousComponent_eq_zero (by decide : 3 < 5),sub_zero,← map_sub,
      rawCovariant_cubicResponse_ignoreBaseExtension _ _ _ _ _ _ _ _ _ hhigh hr,
      show MvPolynomial.map π₀ pitch = C (1/3)+e by dsimp [e,p]; ring,
      rawCovariant_cubicResponse_ignorePitchExtension _ _ _ _ _ unitCircleLeading_order hr he] at hh
    have hShape : unitCircleLeading+r = strengthResponseShape (2*d) z := by
      apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
        simp [unitCircleLeading,r,strengthCorrection]
    rw [hShape] at hh
    rw [map_sub] at hh
    exact sub_eq_iff_eq_add.mp hh |>.trans (add_comm _ _)
  have hbase (j : Fin 2) :
      homogeneousComponent 3 (unitCircleLeading.rawCovariant 1 1 0 (C (1/3)) 0 j) = 0 := by
    have hX (i : Fin 2) : homogeneousComponent 3 (X i : DiskPolynomial ℂ) = 0 :=
      homogeneousComponent_eq_zero 3 (X i) (by simp)
    fin_cases j <;>
      simp [unitCircleLeading,DiskJetData.rawCovariant,DiskJetData.fieldLine,DiskJetData.fieldLineChange,
        DiskJetData.toroidalChange,DiskJetData.partial,dotProduct,Fin.sum_univ_three,uPoly,vPoly,
        pderiv_X,homogeneousComponent_C_mul,hX]
  unfold DiskJetData.curlRow
  rw [h rhsU 0,h rhsV 1]
  simp only [map_sub,hbase,sub_zero,transverseCurl,map_add,insertQuadraticDisk_pderiv, strengthResponseCurl]
  simp only [homogeneousComponent_pderiv,insertQuadraticDisk_sub]
  ring

theorem modalStrengthCorrection_covariant (q : DiskJetData A) (hq : q.VanishesBelow 1)
    (κ τ : A) (pitch rhs : DiskPolynomial A) (d : ℂ) (z : Fin 4 → ℂ)
    (j : Fin 2) {n : ℕ} (hn : n ≤ 2) :
    homogeneousComponent n ((q+modalStrengthCorrection d z).rawCovariant 1 κ τ pitch rhs j) =
      homogeneousComponent n (q.rawCovariant 1 κ τ pitch rhs j) := by
  have hr := (modalStrengthCorrection_order d z).mono (show n+1 ≤ 3 by omega)
  rw [DiskJetData.rawCovariant_update hq hr]
  simp [modalStrengthCorrection,insertShape,strengthCorrection]

theorem modalStrengthCorrection_metric (q : DiskJetData A) (hq : q.VanishesBelow 1)
    (κ τ : A) (hκ : κ.constant = 1) (pitch rhs : DiskPolynomial A) (d : ℂ) (z : Fin 4 → ℂ)
    {n : ℕ} (hn : 0 < n) (hn₃ : n ≤ 3) :
    homogeneousComponent n ((q+modalStrengthCorrection d z).rawMetric 1 κ τ pitch
        (rhs-2*I₂ (cubicDiskForm z))) =
      homogeneousComponent n (q.rawMetric 1 κ τ pitch rhs) := by
  let r := modalStrengthCorrection d z
  have hr := (modalStrengthCorrection_order d z).mono hn₃
  have hz : r.shape 2 = 0 := by simp [r,modalStrengthCorrection,insertShape,strengthCorrection]
  have hz' : r.toroidal 2 = 0 := by simp [r,modalStrengthCorrection,insertShape,strengthCorrection]
  have h := DiskJetData.rawMetric_update hn hq hr hz hz' (1 : A) κ τ pitch rhs
  change homogeneousComponent n ((q+r).rawMetric 1 κ τ pitch _) = _
  rw [show (q+r).rawMetric 1 κ τ pitch (rhs-2*I₂ (cubicDiskForm z)) =
    (q+r).rawMetric 1 κ τ pitch rhs+2*I₂ (cubicDiskForm z) by simp only [DiskJetData.rawMetric]; ring,
    map_add,h,show (2 : DiskPolynomial A) = C 2 from (map_ofNat C 2).symm,homogeneousComponent_C_mul]
  simp only [show (modalStrengthCorrection d z).shape 0 = I₂ (cubicDiskForm z) from rfl,
    one_pow,mul_one,homogeneousComponent_insertQuadraticDisk,mul_insertQuadraticDisk,map_C,map_mul,
    show π₀ κ = 1 from hκ,show π₀ (2 : A) = 2 from map_ofNat _ _,map_one,mul_one,sub_add_cancel]

theorem modalStrengthCorrection_jacobian (q : DiskJetData A) (hq : q.VanishesBelow 1)
    (κ τ : A) (rhs : DiskPolynomial A) (d : ℂ) (z : Fin 4 → ℂ)
    (hBase : ∃ high : DiskJetData ℂ, high.VanishesBelow 2 ∧
      q.map π₀ = ⟨![uPoly,vPoly,0],0⟩+high)
    {n : ℕ} (hn : 0 < n) (hn₂ : n ≤ 2) :
    homogeneousComponent n ((q+modalStrengthCorrection d z).rawJacobian 1 κ τ rhs) =
      homogeneousComponent n (q.rawJacobian 1 κ τ rhs) := by
  obtain ⟨high,hh,hBase⟩ := hBase
  let r := modalStrengthCorrection d z
  have hr := (modalStrengthCorrection_order d z).mono (show n+1 ≤ 3 by omega)
  have hz : r.shape 2 = 0 := by simp [r,modalStrengthCorrection,insertShape,strengthCorrection]
  have hAxis (i : Fin 2) (j : Fin 3) :
      π₀ ((q.partial i j).coeff 0) = (unitCircleLeading.partial i j).coeff 0 := by
    rw [← DiskJetData.coeff_map_partial,hBase]
    exact DiskJetData.partial_axis_add hh i j
  change homogeneousComponent n ((q+r).rawJacobian 1 κ τ rhs) = _
  rw [DiskJetData.rawJacobian_planarUpdate hn hq hr hz]
  simp only [mul_one,
    show (modalStrengthCorrection d z).shape 0 = I₂ (cubicDiskForm z) from rfl,
    show (modalStrengthCorrection d z).shape 1 = I₂ (strengthBinormal z) from rfl,
    homogeneousComponent_insertQuadraticDisk,insertQuadraticDisk_pderiv,mul_insertQuadraticDisk,map_C,hAxis]
  simp [unitCircleLeading,DiskJetData.partial,pderiv_X,uPoly,vPoly,
    ← insertQuadraticDisk_add,← map_add,← homogeneousComponent_pderiv,strengthResponseShape_linearJacobian]

end

end GarrenBoozer.Pressure
