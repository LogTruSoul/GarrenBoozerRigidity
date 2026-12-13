import GarrenBoozer.Generic.LinearFirstRowRange

/-! Retained input for the cubic linear-frequency calculation. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K]

theorem circularFrequencyQuadraticCompleted_extension
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    ∃ r : DiskJetData (constantBaseFrequencies K), r.VanishesBelow 2 ∧
      circularFrequencyQuadraticCompleted x y s k t = principalEllipse x s k t+r := by
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let z := circularFrequencyQuadraticTangent x y s k t
  let X := circularFrequencyQuadraticNormal x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let h := circularFrequencyQuadraticFree x y s k t
  let rz := singleShapeTerm θ 2 z
  let rx := singleShapeTerm θ 0 X
  let ry := singleShapeTerm θ 1 Y
  let rf := freeBinormalData 0 h (constantBaseFrequencyAngle s h)
  refine ⟨rz+rx+ry+rf, ?_, ?_⟩
  · exact (((circularFrequency_single_order s 2 z (circularFrequencyQuadraticTangent_degree x y s k t)).add
      (circularFrequency_single_order s 0 X (circularFrequencyQuadraticNormal_degree x y s k t))).add
      (circularFrequency_single_order s 1 Y (circularFrequencyQuadraticBinormal_degree x y s k t))).add
      (freeBinormalData_order 0 h _)
  · change principalEllipse x s k t+rz+rx+ry+rf = _
    simp only [DiskJetData.add_assoc]

theorem circularFrequencyQuadraticCompleted_axisPartials
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    let q := circularFrequencyQuadraticCompleted x y s k t
    (∀ i, (diskFrequencyBase (q.partial 0 i)).coeff 0 = (![x.eta,0,0] : Fin 3 → K) i) ∧
    (∀ i, (diskFrequencyBase (q.partial 1 i)).coeff 0 = (![0,x.eta⁻¹,0] : Fin 3 → K) i) := by
  intro q
  let q₁ := principalEllipse x s k t
  obtain ⟨r,hr,he⟩ := circularFrequencyQuadraticCompleted_extension x y s k t
  have he' : q = q₁+r := he
  obtain ⟨hu,hv,hz⟩ := principalEllipse_base x s k t
  change diskFrequencyBase (q₁.shape 0) = _ at hu
  change diskFrequencyBase (q₁.shape 1) = _ at hv
  change diskFrequencyBase (q₁.shape 2) = _ at hz
  have h (j : Fin 2) (i : Fin 3) : (diskFrequencyBase (q.partial j i)).coeff 0 =
      (pderiv j (diskFrequencyBase (q₁.shape i))).coeff 0 := by
    rw [coeff_diskFrequencyBase,he',DiskJetData.partial_axis_add hr,← coeff_diskFrequencyBase]
    exact congrArg (fun p : DiskPolynomial K => p.coeff 0) (diskFrequencyBase_pderiv _ _)
  constructor <;> intro i <;> rw [h] <;> fin_cases i
  · change ((pderiv 0) (diskFrequencyBase (q₁.shape 0))).coeff 0 = x.eta
    rw [hu]
    simp [uPoly,pderiv_X]
  · change ((pderiv 0) (diskFrequencyBase (q₁.shape 1))).coeff 0 = 0
    rw [hv]
    simp [vPoly,pderiv_X]
  · change ((pderiv 0) (diskFrequencyBase (q₁.shape 2))).coeff 0 = 0
    rw [hz,(pderiv (R:=K) 0).map_zero]
    rfl
  · change ((pderiv 1) (diskFrequencyBase (q₁.shape 0))).coeff 0 = 0
    rw [hu]
    simp [uPoly,pderiv_X]
  · change ((pderiv 1) (diskFrequencyBase (q₁.shape 1))).coeff 0 = x.eta⁻¹
    rw [hv]
    simp [vPoly,pderiv_X]
  · change ((pderiv 1) (diskFrequencyBase (q₁.shape 2))).coeff 0 = 0
    rw [hz,(pderiv (R:=K) 1).map_zero]
    rfl

set_option maxHeartbeats 650000 in
/-- The cubic input has only a planar angular velocity at the highest
retained frequency. Its free quadratic binormal term has degree at most one,
so it cannot contribute to this velocity. -/
theorem circularFrequencyQuadraticCompleted_trace_high
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (e : ℤ) (he : 3 ≤ e) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    let q := circularFrequencyQuadraticCompleted x y s k t
    (∀ i, diskFrequencyLinear e (q.shape i) = 0) ∧
      diskFrequencyLinear e (q.toroidal 0) =
        C s*(C (if e-1 = 2 then s^2*k*x.eta^2/2 else 0)*uPoly^2-
          C (if e-1 = 2 then s^2*k*(x.eta⁻¹)^2/2 else 0)*vPoly^2) ∧
      diskFrequencyLinear e (q.toroidal 1) =
        C s*(C (if e-1 = 2 then -s^2*k else 0)*uPoly*vPoly) ∧
      diskFrequencyLinear e (q.toroidal 2) = 0 := by
  intro q
  let q₁ := principalEllipse x s k t
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let z := circularFrequencyQuadraticTangent x y s k t
  let X := circularFrequencyQuadraticNormal x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let h := circularFrequencyQuadraticFree x y s k t
  let h' := constantBaseFrequencyAngle s h
  let rz := singleShapeTerm θ 2 z
  let rx := singleShapeTerm θ 0 X
  let ry := singleShapeTerm θ 1 Y
  let rf := freeBinormalData 0 h h'
  let E := diskFrequencyLinear (K:=K) e
  have he₁ : e ≠ 1 := by omega
  obtain ⟨h₁,h₂,h₃,h₄⟩ := principalEllipse_trace x s k t e (by omega)
  have hAxis (i : Fin 3) : E (q₁.toroidal i) = 0 := by
    fin_cases i
    · change diskFrequencyLinear e (q₁.toroidal 0) = 0
      simpa [he₁] using h₂
    · change diskFrequencyLinear e (q₁.toroidal 1) = 0
      simpa [he₁] using h₃
    · exact h₄
  have hf : LinearDegreeLE 1 h := circularFrequencyQuadraticFree_degree x y s k t hs ha h2
  have hf₁ : frequencyLinear e h = 0 := hf e (by omega)
  have hf₂ : frequencyLinear e h' = 0 := (hf.angle s) e (by omega)
  have hLX : E (uPoly : DiskPolynomial (constantBaseFrequencies K)) = 0 :=
    diskFrequencyLinear_X e 0
  have hfZero (g : constantBaseFrequencies K) (hg : frequencyLinear e g = 0) :
      E (C g*uPoly^2) = 0 := by
    have hPower : E (uPoly^2 : DiskPolynomial (constantBaseFrequencies K)) = 0 := by
      change diskFrequencyLinear e (uPoly^2) = 0
      rw [pow_two,diskFrequencyLinear_mul]
      simp only [show diskFrequencyLinear e (uPoly : DiskPolynomial (constantBaseFrequencies K)) = 0 from hLX,
        mul_zero,zero_mul,zero_add,add_zero]
    change diskFrequencyLinear e (C g*uPoly^2) = 0
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,hg,map_zero,hPower,mul_zero,zero_mul,add_zero]
  have hfS (i : Fin 3) : E (rf.shape i) = 0 := by
    fin_cases i
    · exact E.map_zero
    · exact hfZero h hf₁
    · exact E.map_zero
  have hfD (i : Fin 3) : E (rf.toroidal i) = 0 := by
    fin_cases i
    · exact E.map_zero
    · exact hfZero h' hf₂
    · exact E.map_zero
  have hZ (j : ℤ) (hj : 2 ≤ j) : diskFrequencyLinear j z = 0 := by
    have hh := circularFrequencyQuadraticTangent_trace x y s k t j (by omega)
    change diskFrequencyLinear j z = _ at hh
    rw [hh]
    first | simp [show j ≠ 1 by omega] | simp
  have hX (j : ℤ) (hj : 2 ≤ j) := circularFrequencyQuadraticNormal_trace x y s k t j hj
  have hY (j : ℤ) (hj : 2 ≤ j) := circularFrequencyQuadraticBinormal_trace x y s k t j hj ha h2
  have hi : e ≠ 2 := by omega
  have hx0 : diskFrequencyLinear e X = 0 := by
    have h := hX e (by omega)
    change diskFrequencyLinear e X = _ at h
    simpa only [hi,ite_false,map_zero,zero_mul,sub_self] using h
  have hy0 : diskFrequencyLinear e Y = 0 := by
    have h := hY e (by omega)
    change diskFrequencyLinear e Y = _ at h
    simpa only [hi,ite_false,map_zero,zero_mul] using h
  have hS : q.shape = q₁.shape+rz.shape+rx.shape+ry.shape+rf.shape := rfl
  have hT : q.toroidal = q₁.toroidal+rz.toroidal+rx.toroidal+ry.toroidal+rf.toroidal := rfl
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · rw [hS,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,E.map_add,hfS]
    have h0 : E (q₁.shape i) = 0 := h₁ i
    rw [h0,zero_add,add_zero]
    fin_cases i
    · change E 0+diskFrequencyLinear e X+E 0 = _
      rw [E.map_zero,hx0,add_zero,add_zero]
    · change E 0+E 0+diskFrequencyLinear e Y = _
      rw [E.map_zero,hy0,add_zero,add_zero]
    · change diskFrequencyLinear e z+E 0+E 0 = _
      simp only [E.map_zero,hZ e (by omega),add_zero]
  · rw [hT,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,E.map_add,hAxis,hfD,zero_add,add_zero]
    change E 0+diskFrequencyLinear e (θ X)+E 0 = _
    rw [E.map_zero,zero_add,add_zero,diskFrequencyLinear_angle,hX (e-1) (by omega)]
  · rw [hT,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,E.map_add,hAxis,hfD,zero_add,add_zero]
    change E 0+E 0+diskFrequencyLinear e (θ Y) = _
    rw [E.map_zero,zero_add,zero_add,diskFrequencyLinear_angle,hY (e-1) (by omega)]
  · rw [hT,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,E.map_add,hAxis,hfD,zero_add,add_zero]
    change diskFrequencyLinear e (θ z)+E 0+E 0 = _
    rw [E.map_zero,add_zero,add_zero,diskFrequencyLinear_angle,hZ (e-1) (by omega),mul_zero]

end

end GarrenBoozer.Generic
