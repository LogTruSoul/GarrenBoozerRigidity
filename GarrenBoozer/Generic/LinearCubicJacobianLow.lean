import GarrenBoozer.Generic.LinearCubicMetricLow
import GarrenBoozer.Generic.LinearJacobianPlaneProjection

/-! The order-two Jacobian projection for the exponent-two binormal cubic. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem vanishesBelow_succ_of_component_eq_zero {p : DiskPolynomial K} {n : ℕ}
    (hp : VanishesBelow n p) (hn : homogeneousComponent n p = 0) : VanishesBelow (n+1) p := by
  intro d hd
  by_cases he : d.degree = n
  · have h := congrArg (fun f : DiskPolynomial K => f.coeff d) hn
    simpa only [coeff_homogeneousComponent,he,ite_true,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using h
  · exact hp d (by omega)

set_option maxHeartbeats 900000 in
theorem circularFrequencyCubicBinormal_trace_two_jacobian
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let a := x.eta
    let b := a⁻¹
    let A := s^2*k*a^2/2
    let B := s^2*k*b^2/2
    let Q := -s^2*k
    let X₂ := C A*uPoly^2-C B*vPoly^2
    let Y₂ := C Q*uPoly*vPoly
    let X₃ := diskFrequencyLinear 2 (circularFrequencyCubicNormal x y s k t)
    let q₂ := circularFrequencyQuadraticCompleted x y s k t
    let BX := homogeneousComponent 2 (diskFrequencyBase (q₂.shape 0))
    let BY := homogeneousComponent 2 (diskFrequencyBase (q₂.shape 1))
    pderiv 1 (diskFrequencyLinear 2 (circularFrequencyCubicBinormal x y s k t)) =
      -C b*(C b*pderiv 0 X₃+pderiv 0 BX*pderiv 1 Y₂+pderiv 0 X₂*pderiv 1 BY-
        (pderiv 0 BY*pderiv 1 X₂+pderiv 0 Y₂*pderiv 1 BX)) := by
  intro a b A B Q X₂ Y₂ X₃ q₂ BX BY
  let E := diskFrequencyLinear (K:=K) 2
  let L := diskFrequencyBase (K:=K)
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let c := κ*constantBaseFrequencyOfScalar b
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let θ := AddMonoidAlgebra.map (constantBaseFrequencyAngle s) (M := Fin 2 →₀ ℕ)
  let z := circularFrequencyCubicTangent x y s k t
  let X := circularFrequencyCubicNormal x y s k t
  let rz := singleShapeTerm θ 2 z
  let rx := singleShapeTerm θ 0 X
  let qX := q₂+rx
  let U := qX.partial 0
  let V := qX.partial 1
  let Φ := qX.toroidalTangent 1 κ τ
  let Flat := U 0*V 1-U 1*V 0
  have h2 : (2:K) ≠ 0 := by norm_num
  have hκ : frequencyLinear 2 κ = 0 := baseFrequencyInput_degree 1 k 0 (by decide) 2 (by decide)
  have hτ : frequencyLinear 2 τ = 0 := baseFrequencyInput_degree 0 t 0 (by decide) 2 (by decide)
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input _ _ _ _
  have hτ₀ : frequencyBase τ = 0 := frequencyBase_input _ _ _ _
  obtain ⟨hQS,hT0,hT1,hT2⟩ := circularFrequencyQuadraticCompleted_trace_two x y s k t hs ha
  have hx : X.IsHomogeneous 3 := circularFrequencyCubicNormal_degree x y s k t
  have hz : z.IsHomogeneous 3 := circularFrequencyCubicTangent_degree x y s k t
  have hX₃ := diskFrequencyLinear_homogeneous hx 2
  have hXord := circularFrequency_singleShape_order s 0 X hx
  have hZord := circularFrequency_singleShape_order s 2 z hz
  have hu := isHomogeneous_X (R:=K) (0:Fin 2)
  have hv := isHomogeneous_X (R:=K) (1:Fin 2)
  have hX₂ : X₂.IsHomogeneous 2 := ((hu.pow 2).C_mul A).sub ((hv.pow 2).C_mul B)
  have hY₂ : Y₂.IsHomogeneous 2 := (hu.C_mul Q).mul hv
  have hSX (i : Fin 3) : E (qX.shape i) = ![X₂+X₃,Y₂,0] i := by
    change E (q₂.shape i+rx.shape i) = _
    rw [E.map_add,show E (q₂.shape i) = ![X₂,Y₂,0] i from hQS i]
    fin_cases i
    · change X₂+E X = X₂+X₃
      rfl
    · change Y₂+E 0 = Y₂
      rw [E.map_zero,add_zero]
    · change 0+E 0 = 0
      rw [E.map_zero,add_zero]
  have hSord (i : Fin 3) : VanishesBelow 2 (E (qX.shape i)) := by
    rw [hSX]
    fin_cases i
    · exact (vanishesBelow_of_homogeneous hX₂).add ((vanishesBelow_of_homogeneous hX₃).mono (by decide))
    · exact vanishesBelow_of_homogeneous hY₂
    · exact VanishesBelow.zero _
  have hEU (i : Fin 3) : VanishesBelow 1 (E (U i)) := by
    change VanishesBelow 1 (diskFrequencyLinear 2 (pderiv 0 (qX.shape i)))
    rw [diskFrequencyLinear_pderiv]
    exact (hSord i).pderiv 0
  have hEV (i : Fin 3) : VanishesBelow 1 (E (V i)) := by
    change VanishesBelow 1 (diskFrequencyLinear 2 (pderiv 1 (qX.shape i)))
    rw [diskFrequencyLinear_pderiv]
    exact (hSord i).pderiv 1
  have hZU (j : Fin 2) : E (qX.partial j 2) = 0 := by
    change diskFrequencyLinear 2 (pderiv j (qX.shape 2)) = _
    rw [diskFrequencyLinear_pderiv,show diskFrequencyLinear 2 (qX.shape 2) = 0 from hSX 2,map_zero]
  have hEX (j : Fin 2) : E (qX.partial j 0) = pderiv j (X₂+X₃) := by
    change diskFrequencyLinear 2 (pderiv j (qX.shape 0)) = _
    rw [diskFrequencyLinear_pderiv,show diskFrequencyLinear 2 (qX.shape 0) = X₂+X₃ from hSX 0]
  have hEY (j : Fin 2) : E (qX.partial j 1) = pderiv j Y₂ := by
    change diskFrequencyLinear 2 (pderiv j (qX.shape 1)) = _
    rw [diskFrequencyLinear_pderiv,show diskFrequencyLinear 2 (qX.shape 1) = Y₂ from hSX 1]
  let q₁ := principalEllipse x s k t
  let rz₂ := singleShapeTerm θ 2 (circularFrequencyQuadraticTangent x y s k t)
  let rx₂ := singleShapeTerm θ 0 (circularFrequencyQuadraticNormal x y s k t)
  let ry₂ := singleShapeTerm θ 1 (circularFrequencyQuadraticBinormal x y s k t)
  let rf := freeBinormalData 0 (circularFrequencyQuadraticFree x y s k t)
    (constantBaseFrequencyAngle s (circularFrequencyQuadraticFree x y s k t))
  let r₂ := ((rz₂+rx₂)+ry₂)+rf
  have hqR : q₂ = q₁+r₂ := by
    change ((((q₁+rz₂)+rx₂)+ry₂)+rf) = q₁+r₂
    simp only [r₂,DiskJetData.add_assoc]
  have hr₂ : r₂.VanishesBelow 2 :=
    (((circularFrequency_single_order s 2 _ (circularFrequencyQuadraticTangent_degree x y s k t)).add
      (circularFrequency_single_order s 0 _ (circularFrequencyQuadraticNormal_degree x y s k t))).add
      (circularFrequency_single_order s 1 _ (circularFrequencyQuadraticBinormal_degree x y s k t))).add
      (freeBinormalData_order 0 _ _)
  have hqX : qX = q₁+(r₂+rx) := by rw [show qX = q₂+rx from rfl,hqR,DiskJetData.add_assoc]
  have hq₂ord : q₂.VanishesBelow 1 := by
    rw [hqR]
    exact (leadingPlanarEllipse_order _ _ _ _ _ _).add (hr₂.mono (by decide))
  have hqXord : qX.VanishesBelow 1 := hq₂ord.add (hXord.mono (by decide))
  have hBOrd (j : Fin 2) : VanishesBelow 1 (L (qX.partial j 2)) := by
    have hshape : VanishesBelow 2 (qX.shape 2) := by
      rw [hqX,show (q₁+(r₂+rx)).shape 2 = q₁.shape 2+(r₂+rx).shape 2 from rfl,
        show q₁.shape 2 = 0 from rfl,zero_add]
      exact ((hr₂.add (hXord.mono (by decide))) 2).1
    exact diskFrequencyBase_order (hshape.pderiv j)
  have hAxis (j : Fin 2) (i : Fin 3) :
      (L (qX.partial j i)).coeff 0 = (pderiv j (![C a*uPoly,C b*vPoly,0] i)).coeff 0 := by
    rw [coeff_diskFrequencyBase,hqX,DiskJetData.partial_axis_add (hr₂.add (hXord.mono (by decide))),← coeff_diskFrequencyBase]
    change (diskFrequencyBase (pderiv j (q₁.shape i))).coeff 0 = _
    rw [diskFrequencyBase_pderiv]
    obtain ⟨hU,hV,hZ⟩ := principalEllipse_base x s k t
    fin_cases i
    · change (pderiv j (diskFrequencyBase (q₁.shape 0))).coeff 0 = (pderiv j (C a*uPoly)).coeff 0
      rw [show diskFrequencyBase (q₁.shape 0) = C a*uPoly from hU]
    · change (pderiv j (diskFrequencyBase (q₁.shape 1))).coeff 0 = (pderiv j (C b*vPoly)).coeff 0
      rw [show diskFrequencyBase (q₁.shape 1) = C b*vPoly from hV]
    · change (pderiv j (diskFrequencyBase (q₁.shape 2))).coeff 0 = (pderiv j 0).coeff 0
      rw [show diskFrequencyBase (q₁.shape 2) = 0 from hZ]
  have hUa : (L (U 0)).coeff 0 = a := by rw [hAxis 0 0]; simp [uPoly,pderiv_X]
  have hUb : (L (U 1)).coeff 0 = 0 := by rw [hAxis 0 1]; simp [vPoly,pderiv_X]
  have hVa : (L (V 0)).coeff 0 = 0 := by rw [hAxis 1 0]; simp [uPoly,pderiv_X]
  have hVb : (L (V 1)).coeff 0 = b := by rw [hAxis 1 1]; simp [vPoly,pderiv_X]
  have hBComp (j : Fin 2) (i : Fin 3) : homogeneousComponent 1 (L (qX.partial j i)) =
      pderiv j (homogeneousComponent 2 (L (q₂.shape i))) := by
    change homogeneousComponent 1 (diskFrequencyBase (pderiv j (q₂.shape i+rx.shape i))) = _
    rw [diskFrequencyBase_pderiv,homogeneousComponent_pderiv]
    change pderiv j (homogeneousComponent 2 (L (q₂.shape i+rx.shape i))) = _
    rw [L.map_add,map_add,
      (diskFrequencyBase_order (hXord i).1).homogeneousComponent_eq_zero (by decide),add_zero]
  have hΦAxis (i : Fin 3) : (L (Φ i)).coeff 0 = (![0,0,1] : Fin 3 → K) i := by
    change (diskFrequencyBase (qX.toroidalTangent 1 κ τ i)).coeff 0 = _
    rw [coeff_diskFrequencyBase]
    have h0 := hqXord.toroidalChange 1 κ τ i 0 (by simp)
    unfold DiskJetData.toroidalTangent
    rw [Pi.add_apply,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h0,add_zero]
    fin_cases i
    · exact (frequencyBaseHom (K:=K)).map_zero
    · exact (frequencyBaseHom (K:=K)).map_zero
    · change frequencyBase ((C 1 : DiskPolynomial (constantBaseFrequencies K)).coeff 0) = 1
      rw [coeff_C,ite_eq_left rfl]
      exact (frequencyBaseHom (K:=K)).map_one
  have hΦB (i : Fin 3) (hi : i ≠ 2) : VanishesBelow 1 (L (Φ i)) := by
    intro d hd
    obtain rfl := (Finsupp.degree_eq_zero_iff d).mp (by omega : d.degree = 0)
    rw [hΦAxis]
    fin_cases i
    · rfl
    · rfl
    · exact (hi rfl).elim
  have hΦ (i : Fin 3) : qX.fieldLine 1 κ τ 0 i = Φ i := by
    change ((![0,0,C 1] : ShapeVector (constantBaseFrequencies K))+qX.fieldLineChange 1 κ τ 0) i =
      ((![0,0,C 1] : ShapeVector (constantBaseFrequencies K))+qX.toroidalChange 1 κ τ) i
    simp only [Pi.add_apply,DiskJetData.fieldLineChange,zero_mul,add_zero]
  obtain ⟨hF0,hF1,hF2⟩ := diskFrequencyLinear_fieldLine_components 2 qX κ τ 0 hκ hτ (E.map_zero)
  rw [hΦ 0] at hF0
  rw [hΦ 1] at hF1
  rw [hΦ 2] at hF2
  simp only [hκ₀,hτ₀,map_zero,map_one,zero_mul,mul_zero,one_mul,sub_zero,add_zero] at hF0 hF1 hF2
  change E (Φ 0) = E (qX.toroidal 0)+E (qX.shape 2) at hF0
  change E (Φ 1) = E (qX.toroidal 1) at hF1
  change E (Φ 2) = E (qX.toroidal 2)-E (qX.shape 0) at hF2
  have hF2pred : E (Φ 2) = -X₃ := by
    rw [hF2,show qX.toroidal 2 = q₂.toroidal 2+0 from rfl,add_zero,show E (q₂.toroidal 2) = X₂ from hT2,
      show E (qX.shape 0) = X₂+X₃ from hSX 0]
    ring
  have hΦ₂ := vanishesBelow_of_homogeneous hX₃.neg
  have hΦE (i : Fin 3) (hi : i ≠ 2) : VanishesBelow 2 (E (Φ i)) := by
    have hTor0 := (vanishesBelow_of_homogeneous ((hu.C_mul (s*(s*(t-2*a^2*x.w*k)))).mul hv))
    have hTor1 := vanishesBelow_of_homogeneous
      (((hv.pow 2).C_mul (s*(-b^2*(s*(t-2*a^2*x.w*k))/2))).add
        ((hu.pow 2).C_mul (s*frequencyLinear 1 (circularFrequencyQuadraticFree x y s k t))))
    fin_cases i
    · change VanishesBelow 2 (E (Φ 0))
      rw [hF0,show E (qX.shape 2) = 0 from hSX 2,add_zero]
      change VanishesBelow 2 (E (q₂.toroidal 0+rx.toroidal 0))
      rw [E.map_add,show E (q₂.toroidal 0) = _ from hT0]
      exact hTor0.add ((diskFrequencyLinear_order (hXord 0).2 2).mono (by decide))
    · change VanishesBelow 2 (E (Φ 1))
      rw [hF1,show qX.toroidal 1 = q₂.toroidal 1+0 from rfl,add_zero,show E (q₂.toroidal 1) = _ from hT1]
      exact hTor1
    · exact (hi rfl).elim
  have hFlat : E Flat = L (U 0)*pderiv 1 Y₂+L (V 1)*pderiv 0 (X₂+X₃)-
      (L (U 1)*pderiv 1 (X₂+X₃)+L (V 0)*pderiv 0 Y₂) := by
    change diskFrequencyLinear 2 (U 0*V 1-U 1*V 0) = _
    rw [map_sub,diskFrequencyLinear_mul,diskFrequencyLinear_mul,
      show E (V 1) = pderiv 1 Y₂ from hEY 1,show E (U 0) = pderiv 0 (X₂+X₃) from hEX 0,
      show E (V 0) = pderiv 1 (X₂+X₃) from hEX 1,show E (U 1) = pderiv 0 Y₂ from hEY 0]
    rw [mul_comm (pderiv 0 (X₂+X₃)) (diskFrequencyBase (V 1)),
      mul_comm (pderiv 0 Y₂) (diskFrequencyBase (V 0))]
  have hDXOrd (j : Fin 2) : VanishesBelow 1 (pderiv j (X₂+X₃)) :=
    ((vanishesBelow_of_homogeneous hX₂).add ((vanishesBelow_of_homogeneous hX₃).mono (by decide))).pderiv j
  have hDYOrd (j : Fin 2) : VanishesBelow 1 (pderiv j Y₂) := (vanishesBelow_of_homogeneous hY₂).pderiv j
  have hFlat₁ : VanishesBelow 1 (E Flat) := by
    rw [hFlat]
    exact (((hDYOrd 1).mul_left _).add ((hDXOrd 0).mul_left _)).sub
      (((hDXOrd 1).mul_left _).add ((hDYOrd 0).mul_left _))
  have hFlatZero : homogeneousComponent 1 (E Flat) = 0 := by
    have hDX : homogeneousComponent 1 (pderiv 0 (X₂+X₃)) = C (A*2)*uPoly := by
      rw [homogeneousComponent_pderiv,map_add,homogeneousComponent_eq_self hX₂,
        (vanishesBelow_of_homogeneous hX₃).homogeneousComponent_eq_zero (by decide),add_zero]
      simp [X₂,uPoly,vPoly,pderiv_X,pow_two,map_mul,map_ofNat] <;> ring
    have hDY : homogeneousComponent 1 (pderiv 1 Y₂) = C Q*uPoly := by
      rw [homogeneousComponent_pderiv,homogeneousComponent_eq_self hY₂]
      simp [Y₂,uPoly,vPoly,pderiv_X]
    rw [hFlat,map_sub (homogeneousComponent (R:=K) 1),map_add (homogeneousComponent (R:=K) 1),
      map_add (homogeneousComponent (R:=K) 1),homogeneousComponent_mul_of_order (hDYOrd 1),
      homogeneousComponent_mul_of_order (hDXOrd 0),homogeneousComponent_mul_of_order (hDXOrd 1),
      homogeneousComponent_mul_of_order (hDYOrd 0),hUa,hVb,hUb,hVa]
    simp only [hDX,hDY,map_zero,zero_mul,add_zero,sub_zero]
    have he : a*Q+b*(A*2) = 0 := by
      dsimp [A,Q,a,b]
      field_simp [ha,h2]
      ring
    have H := congrArg (C (σ:=Fin 2)) he
    simp only [map_add,map_mul,map_ofNat,map_zero] at H ⊢
    linear_combination uPoly*H
  have hFlat₂ : VanishesBelow 2 (E Flat) := vanishesBelow_succ_of_component_eq_zero hFlat₁ hFlatZero
  have hJac := diskFrequencyLinear_jacobian_two_of_planar 2 U V Φ (hBOrd 0) (hBOrd 1) hEU hEV (hZU 0) (hZU 1)
    hΦB hΦE (by rw [hF2pred]; exact hΦ₂) (hΦAxis 2) hFlat₂
  let J := homogeneousComponent 2 (((q₂+rz)+rx).rawJacobian 1 κ τ P.jacobian)
  have hJ : E J = homogeneousComponent 2 (E Flat) := by
    have hQswap : (q₂+rz)+rx = qX+rz := by
      apply congrArg₂ DiskJetData.mk <;> exact add_right_comm _ _ _
    change E (homogeneousComponent 2 (((q₂+rz)+rx).rawJacobian 1 κ τ P.jacobian)) = _
    rw [hQswap,rawJacobian_ignore_longitudinal hqXord hZord rfl rfl]
    have hR : E P.jacobian = 0 := by
      have hb := congrArg CircularTargets.jacobian (circularTargets_map x y (RingHom.id K) constantBaseFrequencyOfScalar)
      rw [RingHom.comp_id] at hb
      change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id K)).jacobian = P.jacobian at hb
      rw [← hb]
      exact diskScalar_zero_of_map 2 _
    change E (homogeneousComponent 2 ((U ⨯₃ V) ⬝ᵥ Φ-P.jacobian)) = _
    rw [map_sub,E.map_sub,show E (homogeneousComponent 2 P.jacobian) = 0 from by
      rw [show E = diskFrequencyLinear (K:=K) 2 from rfl,diskFrequencyLinear_component,hR,map_zero],sub_zero]
    exact hJac
  have hJform : E J = C b*pderiv 0 X₃+pderiv 0 BX*pderiv 1 Y₂+pderiv 0 X₂*pderiv 1 BY-
      (pderiv 0 BY*pderiv 1 X₂+pderiv 0 Y₂*pderiv 1 BX) := by
    have hOrderQ (j : Fin 2) : (pderiv j Y₂).coeff 0 = 0 := hDYOrd j 0 (by simp)
    have hOrderX (j : Fin 2) : (pderiv j (X₂+X₃)).coeff 0 = 0 := hDXOrd j 0 (by simp)
    have hX₂drop : homogeneousComponent 3 X₂ = 0 := homogeneousComponent_eq_zero 3 _ (hX₂.totalDegree_le.trans_lt (by decide))
    have hY₂drop : homogeneousComponent 3 Y₂ = 0 := homogeneousComponent_eq_zero 3 _ (hY₂.totalDegree_le.trans_lt (by decide))
    have hX₃drop : homogeneousComponent 2 X₃ = 0 := (vanishesBelow_of_homogeneous hX₃).homogeneousComponent_eq_zero (by decide)
    have hX₃self : homogeneousComponent 3 X₃ = X₃ := homogeneousComponent_eq_self hX₃
    rw [hJ,hFlat,map_sub (homogeneousComponent (R:=K) 2),map_add (homogeneousComponent (R:=K) 2),
      map_add (homogeneousComponent (R:=K) 2)]
    simp only [homogeneousComponent_two_mul,hUa,hUb,hVa,hVb,hOrderQ,hOrderX,
      map_zero,mul_zero,zero_mul,add_zero,zero_add]
    simp only [homogeneousComponent_pderiv,
      Nat.reduceAdd,map_add,homogeneousComponent_eq_self hX₂,homogeneousComponent_eq_self hY₂,
      hX₃self,hX₂drop,hY₂drop,hX₃drop,map_zero,mul_zero,zero_mul,add_zero,zero_add]
    rw [hBComp 0 0,hBComp 0 1,hBComp 1 0,hBComp 1 1]
    ring
  let f := constantBaseFrequencyOfScalar ∘ (fun j : ℕ => (((j : K)+1)⁻¹))
  let F := -J*C c
  have hCoeff : frequencyLinear 2 c = 0 := by simp [c,κ,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar]
  have hBase : frequencyBase c = b := by
    change frequencyBaseHom c = _
    rw [show c = κ*constantBaseFrequencyOfScalar b from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase κ*frequencyBase (constantBaseFrequencyOfScalar b) = _
    rw [hκ₀,frequencyBase_ofScalar,one_mul]
  change pderiv 1 (diskFrequencyLinear 2 (primitiveVWith f F+monomial (Finsupp.single 0 3) 0)) = _
  rw [monomial_zero,add_zero,← diskFrequencyLinear_pderiv,pderiv_primitiveVWith]
  · change diskFrequencyLinear 2 (-J*C c) = _
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hCoeff,hBase,map_zero,mul_zero,
      zero_add,map_neg,show diskFrequencyLinear 2 J = _ from hJform]
    ring
  · intro d _
    let ι : K →+* constantBaseFrequencies K := constantBaseFrequencyOfScalar
    have hCast : ι ((d 1 : K)+1) = (d 1 : constantBaseFrequencies K)+1 := by rw [ι.map_add,map_natCast,ι.map_one]
    have hNe : ((d 1 : K)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d 1)
    change ((d 1 : constantBaseFrequencies K)+1)*ι (((d 1 : K)+1)⁻¹) = 1
    rw [← hCast,← ι.map_mul,mul_inv_cancel₀ hNe,ι.map_one]

end

end GarrenBoozer.Generic
