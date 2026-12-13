import GarrenBoozer.Generic.LinearCubicRowRange

/-! Subprincipal traces entering the cubic mixed curl coefficient. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K]

private theorem diskFrequencyLinear_fieldLine_order {n : ℕ} (e : ℤ)
    (q : DiskJetData (constantBaseFrequencies K)) (κ τ : constantBaseFrequencies K)
    (p : DiskPolynomial (constantBaseFrequencies K)) (hκ : frequencyLinear e κ = 0)
    (hτ : frequencyLinear e τ = 0) (hp : diskFrequencyLinear e p = 0)
    (hS : ∀ i, VanishesBelow n (diskFrequencyLinear e (q.shape i)))
    (hT : ∀ i, VanishesBelow n (diskFrequencyLinear e (q.toroidal i))) (i : Fin 3) :
    VanishesBelow n (diskFrequencyLinear e (q.fieldLine 1 κ τ p i)) := by
  obtain ⟨hD₀,hD₁,hD₂⟩ := diskFrequencyLinear_fieldLine_components e q κ τ p hκ hτ hp
  have hR (j : Fin 3) := (frequencyDiskRotation_order (hS j)).mul_left (diskFrequencyBase p)
  fin_cases i
  · change VanishesBelow n (diskFrequencyLinear e (q.fieldLine 1 κ τ p 0))
    rw [hD₀]
    exact (((hT 0).sub ((hS 1).mul_left _)).add ((hS 2).mul_left _)).add (hR 0)
  · change VanishesBelow n (diskFrequencyLinear e (q.fieldLine 1 κ τ p 1))
    rw [hD₁]
    exact ((hT 1).add ((hS 0).mul_left _)).add (hR 1)
  · change VanishesBelow n (diskFrequencyLinear e (q.fieldLine 1 κ τ p 2))
    rw [hD₂]
    exact ((hT 2).sub ((hS 0).mul_left _)).add (hR 2)

/-- A shape with zero position trace and a retained angular velocity
changes the linear covariant projection only through its angular velocity
paired with the axis partial derivatives. -/
private theorem diskFrequencyLinear_rawCovariant_add_angular (e : ℤ) (n : ℕ)
    (q r : DiskJetData (constantBaseFrequencies K)) (κ τ : constantBaseFrequencies K)
    (p rhs : DiskPolynomial (constantBaseFrequencies K)) (j : Fin 2)
    (hκ : frequencyLinear e κ = 0) (hτ : frequencyLinear e τ = 0) (hp : diskFrequencyLinear e p = 0)
    (hqS : ∀ i, VanishesBelow (n+1) (diskFrequencyLinear e (q.shape i)))
    (hqD : ∀ i, VanishesBelow (n+1) (diskFrequencyLinear e (q.fieldLine 1 κ τ p i)))
    (hr : r.VanishesBelow (n+1)) (hrS : ∀ i, diskFrequencyLinear e (r.shape i) = 0)
    (hrT : ∀ i, (diskFrequencyLinear e (r.toroidal i)).IsHomogeneous (n+1)) (hn : 0 < n) :
    diskFrequencyLinear e (homogeneousComponent (n+1) ((q+r).rawCovariant 1 κ τ p rhs j)) =
      diskFrequencyLinear e (homogeneousComponent (n+1) (q.rawCovariant 1 κ τ p rhs j))+
        ∑ i, C ((diskFrequencyBase (q.partial j i)).coeff 0)*diskFrequencyLinear e (r.toroidal i) := by
  let E := diskFrequencyLinear (K:=K) e
  let B := diskFrequencyBase (K:=K)
  let D := q.fieldLine 1 κ τ p
  let Δ := r.fieldLineChange 1 κ τ p
  have hRT (i : Fin 3) : E (Δ i) = E (r.toroidal i) := by
    have h := diskFrequencyLinear_fieldLine_of_zeroTrace e r κ τ p hκ hτ hp hrS i
    have h0 : E ((![0,0,C 1] : ShapeVector (constantBaseFrequencies K)) i) = 0 := by
      fin_cases i
      · exact E.map_zero
      · exact E.map_zero
      · change diskFrequencyLinear e (C 1 : DiskPolynomial (constantBaseFrequencies K)) = 0
        rw [diskFrequencyLinear_scalar,LinearDegreeLE.one (e-1) e (by omega),map_zero]
    have hEq : r.fieldLine 1 κ τ p = ![0,0,C 1]+Δ := rfl
    rw [hEq,Pi.add_apply,E.map_add,h0,zero_add] at h
    exact h
  have hRd (i : Fin 3) : E (r.partial j i) = 0 := by
    change diskFrequencyLinear e (pderiv j (r.shape i)) = 0
    rw [diskFrequencyLinear_pderiv,hrS,map_zero]
  have hQd (i : Fin 3) : VanishesBelow n (E (q.partial j i)) := by
    change VanishesBelow n (diskFrequencyLinear e (pderiv j (q.shape i)))
    rw [diskFrequencyLinear_pderiv]
    exact (hqS i).pderiv _
  have hBaseR (i : Fin 3) : VanishesBelow n (B (r.partial j i)) :=
    diskFrequencyBase_order ((hr i).1.pderiv _)
  have hBaseΔ (i : Fin 3) : VanishesBelow (n+1) (B (Δ i)) :=
    diskFrequencyBase_order (hr.fieldLineChange 1 κ τ p i)
  have hCov : (q+r).rawCovariant 1 κ τ p rhs j =
      q.rawCovariant 1 κ τ p rhs j+q.partial j ⬝ᵥ Δ+D ⬝ᵥ r.partial j+r.partial j ⬝ᵥ Δ := by
    simp [DiskJetData.rawCovariant,DiskJetData.fieldLine_add,DiskJetData.partial_add,D,Δ,
      dotProduct,Fin.sum_univ_three]
    ring
  rw [diskFrequencyLinear_component,diskFrequencyLinear_component,hCov,E.map_add,E.map_add,E.map_add,
    map_add,map_add,map_add]
  have hA : homogeneousComponent (n+1) (E (q.partial j ⬝ᵥ Δ)) =
      ∑ i, C ((B (q.partial j i)).coeff 0)*diskFrequencyLinear e (r.toroidal i) := by
    simp only [dotProduct,E,map_sum,diskFrequencyLinear_mul,map_add,hRT]
    apply Finset.sum_congr rfl
    intro i _
    rw [homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous (hrT i)),homogeneousComponent_eq_self (hrT i),
      ((hQd i).mul (hBaseΔ i)).homogeneousComponent_eq_zero (by omega),add_zero]
  have hB : homogeneousComponent (n+1) (E (D ⬝ᵥ r.partial j)) = 0 := by
    simp only [dotProduct,E,map_sum,diskFrequencyLinear_mul,hRd,mul_zero,zero_add]
    apply Finset.sum_eq_zero
    intro i _
    exact ((hqD i).mul (hBaseR i)).homogeneousComponent_eq_zero (by omega)
  have hC : homogeneousComponent (n+1) (E (r.partial j ⬝ᵥ Δ)) = 0 := by
    simp only [dotProduct,E,map_sum,diskFrequencyLinear_mul,hRd,hRT,zero_mul,add_zero]
    apply Finset.sum_eq_zero
    intro i _
    exact ((hBaseR i).mul (vanishesBelow_of_homogeneous (hrT i))).homogeneousComponent_eq_zero (by omega)
  rw [hA,hB,hC,add_zero,add_zero]

private theorem circularFrequencyQuadratic_trace_order
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (e : ℤ) (he : 2 ≤ e) :
    let q := circularFrequencyQuadraticParticular x y s k t
    (∀ i, VanishesBelow 2 (diskFrequencyLinear e (q.shape i))) ∧
      (∀ i, VanishesBelow 2 (diskFrequencyLinear e (q.toroidal i))) := by
  intro q
  let q₁ := principalEllipse x s k t
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let z := circularFrequencyQuadraticTangent x y s k t
  let X := circularFrequencyQuadraticNormal x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let rz := singleShapeTerm θ 2 z
  let rx := singleShapeTerm θ 0 X
  let ry := singleShapeTerm θ 1 Y
  let E := diskFrequencyLinear (K:=K) e
  obtain ⟨hS,hU,hV,hZ⟩ := principalEllipse_trace x s k t e (by omega)
  have hT (i : Fin 3) : E (q₁.toroidal i) = 0 := by
    have hne : e ≠ 1 := by omega
    fin_cases i
    · change diskFrequencyLinear e (q₁.toroidal 0) = _
      simpa only [hne,ite_false,map_zero,zero_mul] using hU
    · change diskFrequencyLinear e (q₁.toroidal 1) = _
      simpa only [hne,ite_false,map_zero,zero_mul] using hV
    · exact hZ
  have hrz := circularFrequency_single_order s 2 z (circularFrequencyQuadraticTangent_degree x y s k t)
  have hrx := circularFrequency_single_order s 0 X (circularFrequencyQuadraticNormal_degree x y s k t)
  have hry := circularFrequency_single_order s 1 Y (circularFrequencyQuadraticBinormal_degree x y s k t)
  constructor <;> intro i
  · change VanishesBelow 2 (E (q₁.shape i+rz.shape i+rx.shape i+ry.shape i))
    rw [E.map_add,E.map_add,E.map_add,show E (q₁.shape i) = 0 from hS i,zero_add]
    exact (((diskFrequencyLinear_order (hrz i).1 e).add (diskFrequencyLinear_order (hrx i).1 e)).add
      (diskFrequencyLinear_order (hry i).1 e))
  · change VanishesBelow 2 (E (q₁.toroidal i+rz.toroidal i+rx.toroidal i+ry.toroidal i))
    rw [E.map_add,E.map_add,E.map_add,hT,zero_add]
    exact (((diskFrequencyLinear_order (hrz i).2 e).add (diskFrequencyLinear_order (hrx i).2 e)).add
      (diskFrequencyLinear_order (hry i).2 e))

set_option maxHeartbeats 700000 in
theorem circularFrequencyQuadraticCompleted_rawCovariant_trace_two
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let q := circularFrequencyQuadraticCompleted x y s k t
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    let A := s^2*k*a^2/2
    let B := s^2*k*b^2/2
    let Q := -s^2*k
    let M := s*(t-2*a^2*w*k)
    let N := -b^2*M/2
    let R := frequencyLinear 1 (circularFrequencyQuadraticFree x y s k t)
    diskFrequencyLinear 2 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)) =
      C (a*s*M-4*w*a*A-2*w*a*B+w*b*Q)*uPoly*vPoly ∧
    diskFrequencyLinear 2 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)) =
      C (2*w*b*Q+b*s*R)*uPoly^2+C (b*s*N-w*b*Q+2*w*a*B)*vPoly^2 := by
  intro P κ τ q a b w A B Q M N R
  let q₂ := circularFrequencyQuadraticParticular x y s k t
  let h := circularFrequencyQuadraticFree x y s k t
  let h' := constantBaseFrequencyAngle s h
  let r := freeBinormalData 0 h h'
  let E := diskFrequencyLinear (K:=K) 2
  have hκ : frequencyLinear 2 κ = 0 := (baseFrequencyInput_degree 1 k 0 (by decide)) 2 (by decide)
  have hτ : frequencyLinear 2 τ = 0 := (baseFrequencyInput_degree 0 t 0 (by decide)) 2 (by decide)
  have hp : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map 2 (circularTargets x y (RingHom.id K)).pitch
  obtain ⟨hqS,hqT⟩ := circularFrequencyQuadratic_trace_order x y s k t 2 (by decide)
  have hqD := diskFrequencyLinear_fieldLine_order 2 q₂ κ τ P.pitch hκ hτ hp hqS hqT
  have hr : r.VanishesBelow 2 := freeBinormalData_order 0 h h'
  have hPower : E (uPoly^2 : DiskPolynomial (constantBaseFrequencies K)) = 0 := by
    change diskFrequencyLinear 2 (uPoly^2) = 0
    rw [pow_two,diskFrequencyLinear_mul]
    simp only [uPoly,diskFrequencyLinear_X,zero_mul,mul_zero,zero_add]
  have hForm (g : constantBaseFrequencies K) :
      E (C g*uPoly^2) = C (frequencyLinear 2 g)*uPoly^2 := by
    change diskFrequencyLinear 2 (C g*uPoly^2) = _
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,show diskFrequencyLinear 2 (uPoly^2) = 0 from hPower,
      mul_zero,zero_add,map_pow (diskFrequencyBase (K:=K)),show diskFrequencyBase uPoly = uPoly from diskFrequencyBase_X 0]
  have hrS (i : Fin 3) : E (r.shape i) = 0 := by
    fin_cases i
    · exact E.map_zero
    · change E (C h*uPoly^2) = 0
      rw [hForm,circularFrequencyQuadraticFree_degree x y s k t hs ha h2 2 (by decide),map_zero,zero_mul]
    · exact E.map_zero
  have hrTF (i : Fin 3) : E (r.toroidal i) = ![0,C (s*R)*uPoly^2,0] i := by
    fin_cases i
    · exact E.map_zero
    · change E (C h'*uPoly^2) = _
      rw [hForm]
      exact congrArg (fun k : K => C k*(uPoly : DiskPolynomial K)^2)
        (congrArg TrivSqZeroExt.snd (frequencyTrace_angle s h 2))
    · exact E.map_zero
  have hrT (i : Fin 3) : (E (r.toroidal i)).IsHomogeneous 2 := by
    rw [hrTF]
    fin_cases i
    · exact isHomogeneous_zero _ _ _
    · exact ((isHomogeneous_X _ (0:Fin 2)).pow 2).C_mul _
    · exact isHomogeneous_zero _ _ _
  obtain ⟨hU,hV⟩ := circularFrequencyQuadraticCompleted_axisPartials x y s k t
  have hAxis (j : Fin 2) (i : Fin 3) : (diskFrequencyBase (q₂.partial j i)).coeff 0 =
      (diskFrequencyBase (q.partial j i)).coeff 0 := by
    rw [coeff_diskFrequencyBase,coeff_diskFrequencyBase,show q = q₂+r from rfl,DiskJetData.partial_axis_add hr]
  have hAxisU (i : Fin 3) : (diskFrequencyBase (q₂.partial 0 i)).coeff 0 = (![a,0,0] : Fin 3 → K) i :=
    (hAxis 0 i).trans (hU i)
  have hAxisV (i : Fin 3) : (diskFrequencyBase (q₂.partial 1 i)).coeff 0 = (![0,b,0] : Fin 3 → K) i :=
    (hAxis 1 i).trans (hV i)
  have ht₀ : diskFrequencyLinear 2 (r.toroidal 0) = 0 := hrTF 0
  have ht₁ : diskFrequencyLinear 2 (r.toroidal 1) = C (s*R)*uPoly^2 := hrTF 1
  have ht₂ : diskFrequencyLinear 2 (r.toroidal 2) = 0 := hrTF 2
  obtain ⟨hA,hC⟩ := circularFrequencyQuadraticRawCovariant_trace_two x y s k t hs ha h2
  change diskFrequencyLinear 2 (homogeneousComponent 2 (q₂.rawCovariant 1 κ τ P.pitch P.covariantU 0)) =
    C (a*s*M-4*w*a*A-2*w*a*B+w*b*Q)*uPoly*vPoly at hA
  change diskFrequencyLinear 2 (homogeneousComponent 2 (q₂.rawCovariant 1 κ τ P.pitch P.covariantV 1)) =
    C (2*w*b*Q)*uPoly^2+C (b*s*N-w*b*Q+2*w*a*B)*vPoly^2 at hC
  rw [show q = q₂+r from rfl,
    diskFrequencyLinear_rawCovariant_add_angular 2 1 q₂ r κ τ P.pitch P.covariantU 0
      hκ hτ hp hqS hqD hr hrS hrT (by decide),
    diskFrequencyLinear_rawCovariant_add_angular 2 1 q₂ r κ τ P.pitch P.covariantV 1
      hκ hτ hp hqS hqD hr hrS hrT (by decide),hA,hC]
  simp only [Fin.sum_univ_three,hAxisU,hAxisV,ht₀,ht₁,ht₂,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,vecHead,vecTail,map_zero,zero_mul,mul_zero,zero_add,add_zero,map_add,map_mul,map_pow,map_ofNat]
  exact ⟨trivial,by ring⟩

def circularCubicTangentTwoScalars (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) : K × K :=
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let A := s^2*k*a^2/2
  let B := s^2*k*b^2/2
  let Q := -s^2*k
  let M := s*(t-2*a^2*w*k)
  let N := -b^2*M/2
  let R := frequencyLinear 1 (circularFrequencyQuadraticFree x y s k t)
  let L := a*s*M-4*w*a*A-2*w*a*B+w*b*Q
  let U := 2*w*b*Q+b*s*R
  let V := b*s*N-w*b*Q+2*w*a*B
  (-(L+U)*(1/3),-V*(1/3))

theorem circularFrequencyCubicTangent_trace_two_exact
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    let z := circularCubicTangentTwoScalars x y s k t
    diskFrequencyLinear 2 (circularFrequencyCubicTangent x y s k t) =
      C z.1*uPoly^2*vPoly+C z.2*vPoly^3 := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let q := circularFrequencyQuadraticCompleted x y s k t
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let A := s^2*k*a^2/2
  let B := s^2*k*b^2/2
  let Q := -s^2*k
  let M := s*(t-2*a^2*w*k)
  let N := -b^2*M/2
  let R := frequencyLinear 1 (circularFrequencyQuadraticFree x y s k t)
  let L := a*s*M-4*w*a*A-2*w*a*B+w*b*Q
  let U := 2*w*b*Q+b*s*R
  let V := b*s*N-w*b*Q+2*w*a*B
  let f := constantBaseFrequencyOfScalar (1/3:K)
  let E := diskFrequencyLinear (K:=K) 2
  obtain ⟨hA,hC⟩ := circularFrequencyQuadraticCompleted_rawCovariant_trace_two x y s k t hs ha h2
  change diskFrequencyLinear 2 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)) =
    C L*uPoly*vPoly at hA
  change diskFrequencyLinear 2 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)) =
    C U*uPoly^2+C V*vPoly^2 at hC
  have hf : diskFrequencyLinear 2 (C f : DiskPolynomial (constantBaseFrequencies K)) = 0 :=
    diskFrequencyLinear_const 2 _
  have hbase : diskFrequencyBase (C f : DiskPolynomial (constantBaseFrequencies K)) = C (1/3:K) := by
    rw [diskFrequencyBase_C,frequencyBase_ofScalar]
  change diskFrequencyLinear 2 (circularFrequencyCubicTangent x y s k t) =
    C (-(L+U)*(1/3))*uPoly^2*vPoly+C (-V*(1/3))*vPoly^3
  change E (-(uPoly*homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)+
    vPoly*homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1))*C f) = _
  rw [diskFrequencyLinear_mul,hf,hbase,mul_zero,zero_add,E.map_neg,E.map_add,
    diskFrequencyLinear_mul,diskFrequencyLinear_mul,diskFrequencyBase_X,diskFrequencyBase_X,
    diskFrequencyLinear_X,diskFrequencyLinear_X,zero_mul,zero_mul,add_zero,add_zero,hA,hC]
  simp only [map_mul,map_neg,map_add]
  ring

theorem circularFrequencyCubicTangent_trace_two
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    ∃ A B : K, diskFrequencyLinear 2 (circularFrequencyCubicTangent x y s k t) =
      C A*uPoly^2*vPoly+C B*vPoly^3 := by
  let z := circularCubicTangentTwoScalars x y s k t
  exact ⟨z.1,z.2,circularFrequencyCubicTangent_trace_two_exact x y s k t hs ha h2⟩

def circularCubicNormalThreeScalars (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) : K × K :=
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let A := s^2*k*a^2/2
  let Z := s^2*k*b^2/2
  let Q := -s^2*k
  let C₀ := -s^3*k*a^3/6
  let C₁ := s^3*k*b/2
  let z := circularCubicTangentTwoScalars x y s k t
  ((-w*a)*s*A+w*b*s*Q+s*z.1+w*(2*C₁-3*C₀),w*a*s*Z+s*z.2-w*C₁)

set_option maxHeartbeats 1100000 in
theorem circularFrequencyCubicNormal_trace_three_exact
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    let n := circularCubicNormalThreeScalars x y s k t
    diskFrequencyLinear 3 (circularFrequencyCubicNormal x y s k t) =
      C n.1*uPoly^2*vPoly+C n.2*vPoly^3 := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let q := circularFrequencyQuadraticCompleted x y s k t
  let z := circularFrequencyCubicTangent x y s k t
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let rz := singleShapeTerm θ 2 z
  let qZ := q+rz
  let D := qZ.fieldLine 1 κ τ P.pitch
  let E := diskFrequencyLinear (K:=K) 3
  let B := diskFrequencyBase (K:=K)
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let A := s^2*k*a^2/2
  let Z := s^2*k*b^2/2
  let Q := -s^2*k
  let C₀ := -s^3*k*a^3/6
  let C₁ := s^3*k*b/2
  let U : DiskPolynomial K := C s*(C A*uPoly^2-C Z*vPoly^2)
  let V : DiskPolynomial K := C s*(C Q*uPoly*vPoly)
  let ZP : DiskPolynomial K := C C₀*uPoly^3+C C₁*uPoly*vPoly^2
  let ZZ := circularCubicTangentTwoScalars x y s k t
  let Z₀ := ZZ.1
  let Z₁ := ZZ.2
  let ZQ : DiskPolynomial K := C Z₀*uPoly^2*vPoly+C Z₁*vPoly^3
  have hz₂ : diskFrequencyLinear 2 z = ZQ := circularFrequencyCubicTangent_trace_two_exact x y s k t hs ha h2
  have hz₃ : diskFrequencyLinear 3 z = ZP := by
    simpa only [z,ZP,C₀,C₁,a,b,ite_true] using
      circularFrequencyCubicTangent_trace x y s k t 3 (by decide) hs ha h2 h3
  have hκ : frequencyLinear 3 κ = 0 := (baseFrequencyInput_degree 1 k 0 (by decide)) 3 (by decide)
  have hτ : frequencyLinear 3 τ = 0 := (baseFrequencyInput_degree 0 t 0 (by decide)) 3 (by decide)
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input 1 k 0 (by decide)
  have hτ₀ : frequencyBase τ = 0 := frequencyBase_input 0 t 0 (by decide)
  have hp : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map 3 (circularTargets x y (RingHom.id K)).pitch
  obtain ⟨hS,hU,hV,hZ⟩ := circularFrequencyQuadraticCompleted_trace_high x y s k t 3 (by decide) hs ha h2
  have ht₀ : E (q.toroidal 0) = U := by
    simpa only [E,U,A,Z,a,b,show (3:ℤ)-1 = 2 by decide,ite_true] using hU
  have ht₁ : E (q.toroidal 1) = V := by
    simpa only [E,V,Q,show (3:ℤ)-1 = 2 by decide,ite_true] using hV
  have hShape (i : Fin 3) : E (qZ.shape i) = ![0,0,ZP] i := by
    change E (q.shape i+rz.shape i) = _
    rw [E.map_add,show E (q.shape i) = 0 from hS i,zero_add]
    fin_cases i
    · exact E.map_zero
    · exact E.map_zero
    · exact hz₃
  have hTor (i : Fin 3) : E (qZ.toroidal i) = ![U,V,C s*ZQ] i := by
    change E (q.toroidal i+rz.toroidal i) = _
    rw [E.map_add]
    fin_cases i
    · change E (q.toroidal 0)+E 0 = U
      rw [E.map_zero,add_zero,ht₀]
    · change E (q.toroidal 1)+E 0 = V
      rw [E.map_zero,add_zero,ht₁]
    · change E (q.toroidal 2)+diskFrequencyLinear 3 (θ z) = C s*ZQ
      rw [show E (q.toroidal 2) = 0 from hZ,zero_add,diskFrequencyLinear_angle]
      exact congrArg (C s*·) hz₂
  have hS₀ : diskFrequencyLinear 3 (qZ.shape 0) = 0 := hShape 0
  have hS₁ : diskFrequencyLinear 3 (qZ.shape 1) = 0 := hShape 1
  have hS₂ : diskFrequencyLinear 3 (qZ.shape 2) = ZP := hShape 2
  have hT₀ : diskFrequencyLinear 3 (qZ.toroidal 0) = U := hTor 0
  have hT₁ : diskFrequencyLinear 3 (qZ.toroidal 1) = V := hTor 1
  have hT₂ : diskFrequencyLinear 3 (qZ.toroidal 2) = C s*ZQ := hTor 2
  obtain ⟨hD₀,hD₁,hD₂⟩ := diskFrequencyLinear_fieldLine_components 3 qZ κ τ P.pitch hκ hτ hp
  have hRotZero : frequencyDiskRotation (0 : DiskPolynomial K) = 0 := by
    simp only [frequencyDiskRotation,map_zero,mul_zero,sub_self]
  have hf₀ : diskFrequencyLinear 3 (D 0) = U+ZP := by
    simpa only [hS₀,hS₁,hS₂,hT₀,hκ₀,hτ₀,hRotZero,map_zero,map_one,zero_mul,mul_zero,one_mul,sub_zero,add_zero] using hD₀
  have hf₁ : diskFrequencyLinear 3 (D 1) = V := by
    simpa only [hS₀,hS₁,hT₁,hτ₀,hRotZero,map_zero,zero_mul,mul_zero,add_zero] using hD₁
  have hf₂ : diskFrequencyLinear 3 (D 2) = C s*ZQ+B P.pitch*frequencyDiskRotation ZP := by
    simpa only [hS₀,hS₂,hT₂,mul_zero,sub_zero] using hD₂
  obtain ⟨r,hr,hqr⟩ := circularFrequencyQuadraticCompleted_extension x y s k t
  let q₁ := principalEllipse x s k t
  have hrz := circularFrequency_singleShape_order s 2 z (circularFrequencyCubicTangent_degree x y s k t)
  have hExtend : qZ = q₁+(r+rz) := by
    change q+rz = _
    rw [show q = q₁+r from hqr,DiskJetData.add_assoc]
  have hrExt : (r+rz).VanishesBelow 2 := hr.add (hrz.mono (by decide))
  have hQorder : qZ.VanishesBelow 1 := (circularFrequencyQuadraticCompleted_order x y s k t).add
    (hrz.mono (by decide))
  have hAxis (i : Fin 3) : (B (D i)).coeff 0 = (![0,0,1] : Fin 3 → K) i := by
    change (diskFrequencyBase (qZ.fieldLine 1 κ τ P.pitch i)).coeff 0 = _
    rw [coeff_diskFrequencyBase,qZ.fieldLine_coeff_axis hQorder 1 κ τ P.pitch]
    fin_cases i
    · exact (frequencyBaseHom (K:=K)).map_zero
    · exact (frequencyBaseHom (K:=K)).map_zero
    · change frequencyBase ((C 1 : DiskPolynomial (constantBaseFrequencies K)).coeff 0) = 1
      rw [coeff_C,ite_eq_left rfl]
      exact (frequencyBaseHom (K:=K)).map_one
  have hBase₁ (i : Fin 3) : homogeneousComponent 1 (B (D i)) =
      homogeneousComponent 1 (B (q₁.fieldLine 1 κ τ P.pitch i)) := by
    change homogeneousComponent 1 (B (qZ.fieldLine 1 κ τ P.pitch i)) = _
    rw [hExtend,DiskJetData.fieldLine_add,Pi.add_apply,B.map_add,map_add,
      (diskFrequencyBase_order (hrExt.fieldLineChange 1 κ τ P.pitch i)).homogeneousComponent_eq_zero (by decide),add_zero]
  obtain ⟨hu,hv⟩ := principalEllipse_base_velocity x y s k t
  have hBase0 : homogeneousComponent 1 (B (D 0)) = C (-w*a)*vPoly := (hBase₁ 0).trans hu
  have hBase1 : homogeneousComponent 1 (B (D 1)) = C (w*b)*uPoly := (hBase₁ 1).trans hv
  have hUb := isHomogeneous_X (R:=K) (0:Fin 2)
  have hVb := isHomogeneous_X (R:=K) (1:Fin 2)
  have hUt : U.IsHomogeneous 2 := (((hUb.pow 2).C_mul _).sub ((hVb.pow 2).C_mul _)).C_mul _
  have hVt : V.IsHomogeneous 2 := ((hUb.C_mul _).mul hVb).C_mul _
  have hZP : ZP.IsHomogeneous 3 := ((hUb.pow 3).C_mul _).add ((hUb.C_mul _).mul (hVb.pow 2))
  have hZQ : ZQ.IsHomogeneous 3 := (((hUb.pow 2).C_mul _).mul hVb).add ((hVb.pow 3).C_mul _)
  have hRot : frequencyDiskRotation ZP = C (2*C₁-3*C₀)*uPoly^2*vPoly-C C₁*vPoly^3 := by
    simp only [ZP,frequencyDiskRotation,uPoly,vPoly,pderiv_X,pderiv_pow,pderiv_C,pderiv_mul,map_add,
      Pi.single_apply,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      ite_true,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,map_sub,map_mul,map_ofNat]
    ring
  have hRotHom : (frequencyDiskRotation ZP).IsHomogeneous 3 := by
    rw [hRot]
    exact (((hUb.pow 2).C_mul _).mul hVb).sub ((hVb.pow 3).C_mul _)
  have hP₀ : (B P.pitch).coeff 0 = w := by
    rw [coeff_diskFrequencyBase]
    have h : P.pitch.coeff 0 = constantBaseFrequencyOfScalar w := by
      let c0 : DiskPolynomial (constantBaseFrequencies K) →+* constantBaseFrequencies K := constantCoeff
      change c0 (C (constantBaseFrequencyOfScalar w)+C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2)) = _
      have hu₀ : c0 uPoly = 0 := constantCoeff_X _ 0
      have hv₀ : c0 vPoly = 0 := constantCoeff_X _ 1
      rw [c0.map_add,c0.map_mul,c0.map_add,map_pow c0,map_pow c0,hu₀,hv₀,zero_pow (by decide),
        zero_add,mul_zero,add_zero]
      exact constantCoeff_C (Fin 2) _
    rw [h,frequencyBase_ofScalar]
  have hI₀ : homogeneousComponent 3 (B (D 0)*diskFrequencyLinear 3 (D 0)) = C (-w*a)*vPoly*U := by
    have hProd : homogeneousComponent 3 (B (D 0)*U) = C (-w*a)*vPoly*U := by
      change homogeneousComponent (1+2) (B (D 0)*U) = _
      rw [homogeneousComponent_mul_of_homogeneous hUt,hBase0]
    rw [hf₀,mul_add,map_add,hProd,homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hZP),
      show (B (D 0)).coeff 0 = 0 from hAxis 0,map_zero,zero_mul,add_zero]
  have hI₁ : homogeneousComponent 3 (B (D 1)*diskFrequencyLinear 3 (D 1)) = C (w*b)*uPoly*V := by
    change homogeneousComponent (1+2) (B (D 1)*diskFrequencyLinear 3 (D 1)) = _
    rw [hf₁,homogeneousComponent_mul_of_homogeneous hVt,hBase1]
  have hI₂ : homogeneousComponent 3 (B (D 2)*diskFrequencyLinear 3 (D 2)) =
      C s*ZQ+C w*frequencyDiskRotation ZP := by
    rw [hf₂,mul_add,map_add,homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous (hZQ.C_mul s)),
      ← mul_assoc,homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hRotHom),
      show (B (D 2)).coeff 0 = 1 from hAxis 2,show (B (D 2)*B P.pitch).coeff 0 = w by
        change constantCoeff (B (D 2)*B P.pitch) = w
        rw [map_mul]
        change (B (D 2)).coeff 0*(B P.pitch).coeff 0 = w
        rw [show (B (D 2)).coeff 0 = 1 from hAxis 2,hP₀,one_mul],
      homogeneousComponent_eq_self (hZQ.C_mul s),homogeneousComponent_eq_self hRotHom,map_one,one_mul]
  have hm : E P.metric = 0 := by
    have hh := congrArg CircularTargets.metric (circularTargets_map x y (RingHom.id K) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at hh
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id K)).metric = P.metric at hh
    rw [← hh]
    exact diskScalar_zero_of_map _ _
  have hMetric : diskFrequencyLinear 3 (homogeneousComponent 3 (qZ.rawMetric 1 κ τ P.pitch P.metric)) =
      2*(C (-w*a)*vPoly*U+C (w*b)*uPoly*V+(C s*ZQ+C w*frequencyDiskRotation ZP)) := by
    rw [diskFrequencyLinear_component]
    change homogeneousComponent 3 (E (D ⬝ᵥ D-P.metric)) = _
    rw [E.map_sub,hm,sub_zero]
    simp only [E,dotProduct,Fin.sum_univ_three,map_add,diskFrequencyLinear_mul,B]
    rw [mul_comm (diskFrequencyLinear 3 (D 0)) (diskFrequencyBase (D 0)),
      mul_comm (diskFrequencyLinear 3 (D 1)) (diskFrequencyBase (D 1)),
      mul_comm (diskFrequencyLinear 3 (D 2)) (diskFrequencyBase (D 2))]
    change homogeneousComponent 3 (diskFrequencyBase (D 0)*diskFrequencyLinear 3 (D 0)) = _ at hI₀
    change homogeneousComponent 3 (diskFrequencyBase (D 1)*diskFrequencyLinear 3 (D 1)) = _ at hI₁
    change homogeneousComponent 3 (diskFrequencyBase (D 2)*diskFrequencyLinear 3 (D 2)) = _ at hI₂
    rw [hI₀,hI₁,hI₂]
    ring
  let f := constantBaseFrequencyOfScalar (1/2:K)*κInv
  have hf : frequencyLinear 3 f = 0 :=
    ((LinearDegreeLE.scalar 0 _).mul (baseFrequencyInput_degree 1 (-k) 0 (by decide))) 3 (by decide)
  have hf₀ : frequencyBase f = 1/2 := by
    change frequencyBaseHom f = _
    rw [show f = constantBaseFrequencyOfScalar (1/2:K)*κInv from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase (constantBaseFrequencyOfScalar (1/2:K))*frequencyBase κInv = _
    simp [κInv,frequencyBase_ofScalar,frequencyBase_input]
  change diskFrequencyLinear 3 (circularFrequencyCubicNormal x y s k t) =
    C ((-w*a)*s*A+w*b*s*Q+s*Z₀+w*(2*C₁-3*C₀))*uPoly^2*vPoly+
    C (w*a*s*Z+s*Z₁-w*C₁)*vPoly^3
  change diskFrequencyLinear 3 (homogeneousComponent 3 (qZ.rawMetric 1 κ τ P.pitch P.metric)*C f) = _
  rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hf,hf₀,map_zero,mul_zero,zero_add,hMetric,
    mul_comm 2 _,mul_assoc,show (2:DiskPolynomial K)*C (1/2:K) = 1 by
      rw [← map_ofNat C 2,← map_mul,mul_div_cancel₀ _ h2,map_one],mul_one,hRot]
  simp only [U,V,ZQ,map_mul,map_add,map_neg,map_sub,map_ofNat]
  ring

theorem circularFrequencyCubicNormal_trace_three
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∃ A B : K, diskFrequencyLinear 3 (circularFrequencyCubicNormal x y s k t) =
      C A*uPoly^2*vPoly+C B*vPoly^3 := by
  let n := circularCubicNormalThreeScalars x y s k t
  exact ⟨n.1,n.2,circularFrequencyCubicNormal_trace_three_exact x y s k t hs ha h2 h3⟩

set_option maxHeartbeats 1000000 in
theorem circularFrequencyCubicBinormal_trace_three_primitive
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    let X := diskFrequencyLinear 3 (circularFrequencyCubicNormal x y s k t)
    diskFrequencyLinear 3 (circularFrequencyCubicBinormal x y s k t) =
      primitiveVWith (fun j : ℕ => (((j : K)+1)⁻¹)) (C (-(x.eta⁻¹)^2)*pderiv 0 X) := by
  intro X
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let b := x.eta⁻¹
  let c := κ*constantBaseFrequencyOfScalar b
  let q := circularFrequencyQuadraticCompleted x y s k t
  let z := circularFrequencyCubicTangent x y s k t
  let u := circularFrequencyCubicNormal x y s k t
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let rz := singleShapeTerm θ 2 z
  let ru := singleShapeTerm θ 0 u
  let qX := q+ru
  let qZX := q+rz+ru
  let E := diskFrequencyLinear (K:=K) 3
  let B := diskFrequencyBase (K:=K)
  have hκ : frequencyLinear 3 κ = 0 := (baseFrequencyInput_degree 1 k 0 (by decide)) 3 (by decide)
  have hτ : frequencyLinear 3 τ = 0 := (baseFrequencyInput_degree 0 t 0 (by decide)) 3 (by decide)
  have hL : frequencyLinear 3 (1:constantBaseFrequencies K) = 0 := LinearDegreeLE.one 0 3 (by decide)
  have hc : frequencyLinear 3 c = 0 := by simp [c,frequencyLinear_mul,hκ,frequencyLinear_ofScalar]
  have hc₀ : frequencyBase c = b := by
    change frequencyBaseHom c = _
    rw [show c = κ*constantBaseFrequencyOfScalar b from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase κ*frequencyBase (constantBaseFrequencyOfScalar b) = _
    simp [κ,frequencyBase_input,frequencyBase_ofScalar]
  obtain ⟨hS,hU,hV,hT⟩ := circularFrequencyQuadraticCompleted_trace_high x y s k t 3 (by decide) hs ha h2
  have hTor (i : Fin 3) : VanishesBelow 2 (E (q.toroidal i)) := by
    fin_cases i
    · change VanishesBelow 2 (diskFrequencyLinear 3 (q.toroidal 0))
      rw [hU]
      exact vanishesBelow_of_homogeneous (((((isHomogeneous_X _ (0:Fin 2)).pow 2).C_mul _).sub
        (((isHomogeneous_X _ (1:Fin 2)).pow 2).C_mul _)).C_mul _)
    · change VanishesBelow 2 (diskFrequencyLinear 3 (q.toroidal 1))
      rw [hV]
      exact vanishesBelow_of_homogeneous ((((isHomogeneous_X _ (0:Fin 2)).C_mul _).mul
        (isHomogeneous_X _ (1:Fin 2))).C_mul _)
    · change VanishesBelow 2 (diskFrequencyLinear 3 (q.toroidal 2))
      rw [hT]
      exact VanishesBelow.zero _
  have hShape (i : Fin 3) : E (qX.shape i) = ![X,0,0] i := by
    change E (q.shape i+ru.shape i) = _
    rw [E.map_add,show E (q.shape i) = 0 from hS i,zero_add]
    fin_cases i
    · rfl
    · exact E.map_zero
    · exact E.map_zero
  have hXd : X.IsHomogeneous 3 :=
    diskFrequencyLinear_homogeneous (circularFrequencyCubicNormal_degree x y s k t) 3
  have hXord := vanishesBelow_of_homogeneous hXd
  have hShapeOrder (i : Fin 3) : VanishesBelow 2 (E (qX.shape i)) := by
    rw [hShape]
    fin_cases i
    · exact hXord.mono (by decide)
    · exact VanishesBelow.zero _
    · exact VanishesBelow.zero _
  have hrz : rz.VanishesBelow 3 := circularFrequency_singleShape_order s 2 z (circularFrequencyCubicTangent_degree x y s k t)
  have hru : ru.VanishesBelow 3 := circularFrequency_singleShape_order s 0 u (circularFrequencyCubicNormal_degree x y s k t)
  have hTorOrder (i : Fin 3) : VanishesBelow 2 (E (qX.toroidal i)) := by
    change VanishesBelow 2 (E (q.toroidal i+ru.toroidal i))
    rw [E.map_add]
    exact (hTor i).add ((diskFrequencyLinear_order (hru i).2 3).mono (by decide))
  have hΦOrder (i : Fin 3) : VanishesBelow 2 (E (qX.toroidalTangent 1 κ τ i)) :=
    diskFrequencyLinear_toroidalTangent_order 3 qX 1 κ τ hL hκ hτ hShapeOrder hTorOrder i
  have hΦ2Order : VanishesBelow 3 (E (qX.toroidalTangent 1 κ τ 2)) := by
    have hNull : E (qX.toroidal 2) = 0 := by
      change E (q.toroidal 2+ru.toroidal 2) = _
      rw [E.map_add,show ru.toroidal 2 = 0 from rfl,E.map_zero,add_zero]
      exact hT
    unfold DiskJetData.toroidalTangent DiskJetData.toroidalChange
    rw [Pi.add_apply]
    change VanishesBelow 3 (E (C 1+(qX.toroidal 2-C (1*κ)*qX.shape 0)))
    have h1E : E (C 1) = 0 := by
      change diskFrequencyLinear 3 (C 1) = 0
      rw [diskFrequencyLinear_scalar,hL,map_zero]
    rw [one_mul,E.map_add,E.map_sub,hNull,zero_sub,h1E,zero_add]
    change VanishesBelow 3 (-diskFrequencyLinear 3 (C κ*qX.shape 0))
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,hκ,map_zero,zero_mul,add_zero,
      show diskFrequencyLinear 3 (qX.shape 0) = X from hShape 0,← neg_mul]
    exact hXord.mul_left _
  obtain ⟨hAxisU,hAxisV⟩ := circularFrequencyQuadraticCompleted_axisPartials x y s k t
  have hPartial (j : Fin 2) (i : Fin 3) : (B (qX.partial j i)).coeff 0 = (B (q.partial j i)).coeff 0 := by
    rw [coeff_diskFrequencyBase,show qX = q+ru from rfl,
      DiskJetData.partial_axis_add (hru.mono (by decide)),← coeff_diskFrequencyBase]
  have hxU : (B (qX.partial 0 1)).coeff 0 = 0 := (hPartial 0 1).trans (hAxisU 1)
  have hxV : (B (qX.partial 1 1)).coeff 0 = b := (hPartial 1 1).trans (hAxisV 1)
  have hu₂ : (B (qX.partial 0 2)).coeff 0 = 0 := (hPartial 0 2).trans (hAxisU 2)
  have hv₂ : (B (qX.partial 1 2)).coeff 0 = 0 := (hPartial 1 2).trans (hAxisV 2)
  let U : ShapeVector K := fun i => B (qX.partial 0 i)
  let V : ShapeVector K := fun i => B (qX.partial 1 i)
  have hL₁ (p : DiskPolynomial K) (hp : p.coeff 0 = 0) : VanishesBelow 1 p := by
    intro d hd
    rwa [(Finsupp.degree_eq_zero_iff d).mp (by omega)]
  have hRight (p q : DiskPolynomial K) (hp : VanishesBelow 1 p) : VanishesBelow 1 (p*q) := by
    rw [mul_comm]
    exact hp.mul_left _
  have hCross₀ : VanishesBelow 1 ((U ⨯₃ V) 0) := by
    change VanishesBelow 1 (U 1*V 2-U 2*V 1)
    exact ((hL₁ _ hv₂).mul_left _).sub (hRight _ _ (hL₁ _ hu₂))
  have hCross₁ : VanishesBelow 1 ((U ⨯₃ V) 1) := by
    change VanishesBelow 1 (U 2*V 0-U 0*V 2)
    exact (hRight _ _ (hL₁ _ hu₂)).sub ((hL₁ _ hv₂).mul_left _)
  have hΦDot : VanishesBelow 3 ((U ⨯₃ V) ⬝ᵥ (fun i => E (qX.toroidalTangent 1 κ τ i))) := by
    simp only [dotProduct,Fin.sum_univ_three]
    exact (((hCross₀.mul (hΦOrder 0)).add (hCross₁.mul (hΦOrder 1))).add (hΦ2Order.mul_left _))
  have hQorder : qX.VanishesBelow 1 := (circularFrequencyQuadraticCompleted_order x y s k t).add
    (hru.mono (by decide))
  have hAxisT (i : Fin 3) : (qX.toroidalTangent 1 κ τ i).coeff 0 =
      ((![0,0,C 1] : ShapeVector (constantBaseFrequencies K)) i).coeff 0 := by
    have hh := hQorder.toroidalChange 1 κ τ i 0 (by simp)
    rw [DiskJetData.toroidalTangent,Pi.add_apply,MvPolynomial.coeff_add,hh,add_zero]
  have hφ₁ : (B (qX.toroidalTangent 1 κ τ 1)).coeff 0 = 0 := by
    rw [coeff_diskFrequencyBase,hAxisT]
    exact (frequencyBaseHom (K:=K)).map_zero
  have hφ₂ : (B (qX.toroidalTangent 1 κ τ 2)).coeff 0 = 1 := by
    rw [coeff_diskFrequencyBase,hAxisT]
    change frequencyBase ((C 1 : DiskPolynomial (constantBaseFrequencies K)).coeff 0) = _
    rw [coeff_C,ite_eq_left rfl]
    exact (frequencyBaseHom (K:=K)).map_one
  have hJ : E P.jacobian = 0 := by
    have hh := congrArg CircularTargets.jacobian (circularTargets_map x y (RingHom.id K) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at hh
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id K)).jacobian = P.jacobian at hh
    rw [← hh]
    exact diskScalar_zero_of_map _ _
  have hEq : homogeneousComponent 2 (qZX.rawJacobian 1 κ τ P.jacobian) =
      homogeneousComponent 2 (qX.rawJacobian 1 κ τ P.jacobian) := by
    have hh : qZX = qX+rz := by
      change q+rz+ru = q+ru+rz
      apply congrArg₂ DiskJetData.mk <;> exact add_right_comm _ _ _
    rw [hh]
    exact rawJacobian_ignore_longitudinal hQorder hrz rfl rfl 1 κ τ P.jacobian
  have hProj := diskFrequencyLinear_jacobian_normal_of_toroidal_order 3 qX 1 κ τ P.jacobian X hXord
    (hShape 0) (hShape 1) (hShape 2) hΦDot hxU b hxV hφ₁ hφ₂
  have hPder : homogeneousComponent 2 (pderiv 0 X) = pderiv 0 X := by
    rw [homogeneousComponent_pderiv,homogeneousComponent_eq_self hXd]
  rw [← hEq,show diskFrequencyLinear 3 P.jacobian = 0 from hJ,map_zero,sub_zero,hPder] at hProj
  let p := -homogeneousComponent 2 (qZX.rawJacobian 1 κ τ P.jacobian)*C c
  have hp : diskFrequencyLinear 3 p = C (-b^2)*pderiv 0 X := by
    change diskFrequencyLinear 3 (-homogeneousComponent 2 (qZX.rawJacobian 1 κ τ P.jacobian)*C c) = _
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,hc,map_zero,mul_zero,zero_add,diskFrequencyBase_C,hc₀,
      map_neg E,hProj]
    simp only [map_neg,map_pow]
    ring
  change E (primitiveVWith (constantBaseFrequencyOfScalar ∘ fun j : ℕ => (((j:K)+1)⁻¹)) p+
    monomial (Finsupp.single 0 3) 0) = _
  rw [monomial_zero,add_zero,show E _ = _ from diskFrequencyLinear_primitive 3 _ p,hp]

theorem circularFrequencyCubicBinormal_trace_three_exact
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    diskFrequencyLinear 3 (circularFrequencyCubicBinormal x y s k t) =
      C (-(x.eta⁻¹)^2*(circularCubicNormalThreeScalars x y s k t).1)*uPoly*vPoly^2 := by
  let A := (circularCubicNormalThreeScalars x y s k t).1
  let B := (circularCubicNormalThreeScalars x y s k t).2
  have hX : diskFrequencyLinear 3 (circularFrequencyCubicNormal x y s k t) =
      C A*uPoly^2*vPoly+C B*vPoly^3 := circularFrequencyCubicNormal_trace_three_exact x y s k t hs ha h2 h3
  let a := -(x.eta⁻¹)^2*A
  rw [circularFrequencyCubicBinormal_trace_three_primitive x y s k t hs ha h2,hX]
  have he : C (-(x.eta⁻¹)^2)*pderiv 0 (C A*uPoly^2*vPoly+C B*vPoly^3) =
      C (2*a)*uPoly*vPoly := by
    simp only [a,uPoly,vPoly,pderiv_X,pderiv_pow,pderiv_C,pderiv_mul,map_add,Pi.single_apply,ite_true,
      ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,map_mul,map_neg,map_pow,map_ofNat]
    ring
  rw [he]
  classical
  let du : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let dv : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hdv : (du+dv) 1 = 1 := by simp [du,dv]
  have hdd : du+dv+dv = du+Finsupp.single 1 2 := by
    rw [add_assoc,show dv+dv = Finsupp.single 1 2 by rw [← Finsupp.single_add]]
  change primitiveVWith (fun j : ℕ => (((j:K)+1)⁻¹)) (C (2*a)*uPoly*vPoly) = (C a*uPoly)*vPoly^2
  rw [uPoly,vPoly,C_mul_X_eq_monomial,C_mul_X_eq_monomial,MvPolynomial.X,
    monomial_mul_monomial,mul_one,monomial_pow,monomial_mul_monomial,one_pow,mul_one,
    primitiveVWith,support_monomial]
  by_cases hA : a = 0
  · simp [hA]
  · rw [ite_eq_right (mul_ne_zero h2 hA),Finset.sum_singleton,coeff_monomial,ite_eq_left rfl,hdv,hdd]
    rw [Nat.cast_one,show (1:K)+1 = 2 by norm_num]
    simp [du,dv,show (2:K)*a*2⁻¹ = a by rw [mul_comm 2 a,mul_assoc,mul_inv_cancel₀ h2,mul_one]]

theorem circularFrequencyCubicBinormal_trace_three
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∃ R : K, diskFrequencyLinear 3 (circularFrequencyCubicBinormal x y s k t) =
      C R*uPoly*vPoly^2 := by
  exact ⟨_,circularFrequencyCubicBinormal_trace_three_exact x y s k t hs ha h2 h3⟩

def circularCubicCurlFourScalars (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) : K × K :=
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let A := -s^4*k*a^3/6
  let B := s^4*k*b/2
  let U := s^4*k*a/2
  let V := -s^4*k*b^3/6
  let M := (circularCubicNormalThreeScalars x y s k t).1
  let N := (circularCubicNormalThreeScalars x y s k t).2
  let R := -b^2*M
  let A₁ := a*s*M+2*w*a*B-6*w*a*A+2*w*b*U
  let A₂ := a*s*N-2*w*a*B
  let C₁ := 2*w*b*U
  let C₂ := b*s*R+6*w*b*V-2*w*b*U-2*w*a*B
  (3*C₁-A₁,C₂-3*A₂)

set_option maxHeartbeats 1400000 in
/-- At degree four the raw cubic curl has no mixed monomial. -/
theorem circularFrequencyCubicCurl_trace_four_exact [NeZero (2 : K)] [NeZero (3 : K)]
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let f := circularCubicCurlFourScalars x y s k t
    diskFrequencyLinear 4 (circularFrequencyCubicCurl x y s k t) =
      C f.1*uPoly^2+C f.2*vPoly^2 := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let q₂ := circularFrequencyQuadraticCompleted x y s k t
  let q := circularFrequencyCubicParticular x y s k t
  let z := circularFrequencyCubicTangent x y s k t
  let X := circularFrequencyCubicNormal x y s k t
  let Y := circularFrequencyCubicBinormal x y s k t
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let rz := singleShapeTerm θ 2 z
  let rx := singleShapeTerm θ 0 X
  let ry := singleShapeTerm θ 1 Y
  let D := q.fieldLine 1 κ τ P.pitch
  let E := diskFrequencyLinear (K:=K) 4
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let A := -s^4*k*a^3/6
  let B := s^4*k*b/2
  let U := s^4*k*a/2
  let V := -s^4*k*b^3/6
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  have h3 : (3 : K) ≠ 0 := NeZero.ne _
  let M := (circularCubicNormalThreeScalars x y s k t).1
  let N := (circularCubicNormalThreeScalars x y s k t).2
  let R := -b^2*M
  have hX₃ : diskFrequencyLinear 3 X = C M*uPoly^2*vPoly+C N*vPoly^3 :=
    circularFrequencyCubicNormal_trace_three_exact x y s k t hs ha h2 h3
  have hY₃ : diskFrequencyLinear 3 Y = C R*uPoly*vPoly^2 :=
    circularFrequencyCubicBinormal_trace_three_exact x y s k t hs ha h2 h3
  have hκ : frequencyLinear 4 κ = 0 := (baseFrequencyInput_degree 1 k 0 (by decide)) 4 (by decide)
  have hτ : frequencyLinear 4 τ = 0 := (baseFrequencyInput_degree 0 t 0 (by decide)) 4 (by decide)
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input 1 k 0 (by decide)
  have hτ₀ : frequencyBase τ = 0 := frequencyBase_input 0 t 0 (by decide)
  obtain ⟨hQS,hQU,hQV,hQZ⟩ := circularFrequencyQuadraticCompleted_trace_high x y s k t 4 (by decide) hs ha h2
  have hQTor (i : Fin 3) : E (q₂.toroidal i) = 0 := by
    have hj : (4 : ℤ)-1 ≠ 2 := by decide
    fin_cases i
    · change diskFrequencyLinear 4 (q₂.toroidal 0) = _
      simpa only [hj,ite_false,map_zero,zero_mul,mul_zero,sub_self] using hQU
    · change diskFrequencyLinear 4 (q₂.toroidal 1) = _
      simpa only [hj,ite_false,map_zero,zero_mul,mul_zero] using hQV
    · exact hQZ
  let X₄ : DiskPolynomial K := C A*uPoly^3+C B*uPoly*vPoly^2
  let Y₄ : DiskPolynomial K := C U*uPoly^2*vPoly+C V*vPoly^3
  let X₃ : DiskPolynomial K := C M*uPoly^2*vPoly+C N*vPoly^3
  let Y₃ : DiskPolynomial K := C R*uPoly*vPoly^2
  have hz : E z = 0 := by
    simpa only [E,z,show (4:ℤ) ≠ 3 by decide,ite_false,map_zero,zero_mul,zero_add] using
      circularFrequencyCubicTangent_trace x y s k t 4 (by decide) hs ha h2 h3
  have hx : E X = X₄ := by
    change diskFrequencyLinear 4 (circularFrequencyCubicNormal x y s k t) = _
    rw [circularFrequencyCubicNormal_trace x y s k t 4 (by decide) hs ha h2 h3,
      circularFrequencyCubicTangent_trace x y s k t (4-1) (by decide) hs ha h2 h3]
    simp only [X₄,A,B,a,b,show (4:ℤ)-1 = 3 by decide,ite_true,div_eq_mul_inv,map_add,map_mul,map_neg,map_pow]
    ring
  have hy : E Y = Y₄ := by
    simpa only [E,Y,Y₄,U,V,a,b,ite_true] using
      circularFrequencyCubicBinormal_trace x y s k t 4 (by decide) hs ha
  have hS : q.shape = q₂.shape+rz.shape+rx.shape+ry.shape := rfl
  have hT : q.toroidal = q₂.toroidal+rz.toroidal+rx.toroidal+ry.toroidal := rfl
  have hShape (i : Fin 3) : E (q.shape i) = ![X₄,Y₄,0] i := by
    rw [hS,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,show E (q₂.shape i) = 0 from hQS i,
      zero_add]
    fin_cases i
    · change E 0+E X+E 0 = X₄
      rw [E.map_zero,hx,zero_add,add_zero]
    · change E 0+E 0+E Y = Y₄
      rw [E.map_zero,hy,zero_add,zero_add]
    · change E z+E 0+E 0 = 0
      rw [E.map_zero,hz,add_zero,add_zero]
  have hTor (i : Fin 3) : E (q.toroidal i) = ![C s*X₃,C s*Y₃,C s*diskFrequencyLinear 3 z] i := by
    rw [hT,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,hQTor,zero_add]
    fin_cases i
    · change E 0+diskFrequencyLinear 4 (θ X)+E 0 = _
      rw [E.map_zero,zero_add,add_zero,diskFrequencyLinear_angle]
      exact congrArg (C s*·) hX₃
    · change E 0+E 0+diskFrequencyLinear 4 (θ Y) = _
      rw [E.map_zero,zero_add,zero_add,diskFrequencyLinear_angle]
      exact congrArg (C s*·) hY₃
    · change diskFrequencyLinear 4 (θ z)+E 0+E 0 = _
      rw [E.map_zero,add_zero,add_zero,diskFrequencyLinear_angle]
      rfl
  have hUb := isHomogeneous_X (R:=K) (0:Fin 2)
  have hVb := isHomogeneous_X (R:=K) (1:Fin 2)
  have hSh (i : Fin 3) : (E (q.shape i)).IsHomogeneous 3 := by
    rw [hShape]
    fin_cases i
    · exact ((hUb.pow 3).C_mul _).add ((hUb.C_mul _).mul (hVb.pow 2))
    · exact (((hUb.pow 2).C_mul _).mul hVb).add ((hVb.pow 3).C_mul _)
    · exact isHomogeneous_zero _ _ _
  have hTorD (i : Fin 3) : (E (q.toroidal i)).IsHomogeneous 3 := by
    rw [hTor]
    fin_cases i
    · exact ((((hUb.pow 2).C_mul _).mul hVb).add ((hVb.pow 3).C_mul _)).C_mul _
    · exact ((hUb.C_mul _).mul (hVb.pow 2)).C_mul _
    · exact (diskFrequencyLinear_homogeneous (circularFrequencyCubicTangent_degree x y s k t) 3).C_mul _
  have hPitch : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map 4 (circularTargets x y (RingHom.id K)).pitch
  have hDOrd := diskFrequencyLinear_fieldLine_order 4 q κ τ P.pitch hκ hτ hPitch
    (fun i => vanishesBelow_of_homogeneous (hSh i)) (fun i => vanishesBelow_of_homogeneous (hTorD i))
  have hs₀ : diskFrequencyLinear 4 (q.shape 0) = X₄ := hShape 0
  have hs₁ : diskFrequencyLinear 4 (q.shape 1) = Y₄ := hShape 1
  have hs₂ : diskFrequencyLinear 4 (q.shape 2) = 0 := hShape 2
  have ht₀ : diskFrequencyLinear 4 (q.toroidal 0) = C s*X₃ := hTor 0
  have ht₁ : diskFrequencyLinear 4 (q.toroidal 1) = C s*Y₃ := hTor 1
  have hP₀ : (diskFrequencyBase P.pitch).coeff 0 = w := by
    rw [coeff_diskFrequencyBase]
    have h : P.pitch.coeff 0 = constantBaseFrequencyOfScalar w := by
      let c0 : DiskPolynomial (constantBaseFrequencies K) →+* constantBaseFrequencies K := constantCoeff
      change c0 (C (constantBaseFrequencyOfScalar w)+C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2)) = _
      have hu : c0 uPoly = 0 := constantCoeff_X _ 0
      have hv : c0 vPoly = 0 := constantCoeff_X _ 1
      rw [c0.map_add,c0.map_mul,c0.map_add,map_pow c0,map_pow c0,hu,hv,zero_pow (by decide),
        zero_add,mul_zero,add_zero]
      exact constantCoeff_C (Fin 2) _
    rw [h,frequencyBase_ofScalar]
  have hRX : frequencyDiskRotation X₄ = C (2*B-3*A)*uPoly^2*vPoly-C B*vPoly^3 := by
    simp only [X₄,frequencyDiskRotation,uPoly,vPoly,pderiv_X,pderiv_pow,pderiv_C,pderiv_mul,map_add,
      Pi.single_apply,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      ite_true,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,map_sub,map_mul,map_ofNat]
    ring
  have hRY : frequencyDiskRotation Y₄ = C U*uPoly^3+C (3*V-2*U)*uPoly*vPoly^2 := by
    simp only [Y₄,frequencyDiskRotation,uPoly,vPoly,pderiv_X,pderiv_pow,pderiv_C,pderiv_mul,map_add,
      Pi.single_apply,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      ite_true,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,map_sub,map_mul,map_ofNat]
    ring
  have hRXh : (frequencyDiskRotation X₄).IsHomogeneous 3 := by
    rw [hRX]
    exact (((hUb.pow 2).C_mul _).mul hVb).sub ((hVb.pow 3).C_mul _)
  have hRYh : (frequencyDiskRotation Y₄).IsHomogeneous 3 := by
    rw [hRY]
    exact ((hUb.pow 3).C_mul _).add ((hUb.C_mul _).mul (hVb.pow 2))
  obtain ⟨hL₀,hL₁,_⟩ := diskFrequencyLinear_fieldLine_components 4 q κ τ P.pitch hκ hτ hPitch
  have hTX : (C s*X₃).IsHomogeneous 3 :=
    ((((hUb.pow 2).C_mul _).mul hVb).add ((hVb.pow 3).C_mul _)).C_mul _
  have hTY : (C s*Y₃).IsHomogeneous 3 := ((hUb.C_mul _).mul (hVb.pow 2)).C_mul _
  have hD₀ : homogeneousComponent (2+1) (diskFrequencyLinear 4 (D 0)) =
      C (s*M+w*(2*B-3*A))*uPoly^2*vPoly+C (s*N-w*B)*vPoly^3 := by
    change diskFrequencyLinear 4 (D 0) = _ at hL₀
    simp only [hs₀,hs₁,hs₂,ht₀,hκ₀,hτ₀,map_zero,map_one,mul_zero,zero_mul,sub_zero,add_zero] at hL₀
    rw [hL₀,map_add,homogeneousComponent_eq_self hTX,
      homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hRXh),hP₀,homogeneousComponent_eq_self hRXh,hRX]
    simp only [X₃,map_mul,map_add,map_sub,map_ofNat]
    ring
  have hD₁ : homogeneousComponent (2+1) (diskFrequencyLinear 4 (D 1)) =
      C (w*U)*uPoly^3+C (s*R+w*(3*V-2*U))*uPoly*vPoly^2 := by
    change diskFrequencyLinear 4 (D 1) = _ at hL₁
    simp only [hs₀,hs₁,ht₁,hτ₀,map_zero,mul_zero,zero_mul,add_zero] at hL₁
    rw [hL₁,map_add,homogeneousComponent_eq_self hTY,
      homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hRYh),hP₀,homogeneousComponent_eq_self hRYh,hRY]
    simp only [Y₃,map_mul,map_add,map_sub,map_ofNat]
    ring
  have hzOrd := circularFrequency_singleShape_order s 2 z (circularFrequencyCubicTangent_degree x y s k t)
  have hxOrd := circularFrequency_singleShape_order s 0 X (circularFrequencyCubicNormal_degree x y s k t)
  have hyOrd := circularFrequency_singleShape_order s 1 Y (circularFrequencyCubicBinormal_degree x y s k t)
  obtain ⟨hU,hV⟩ := circularFrequencyQuadraticCompleted_axisPartials x y s k t
  have hAxis (j : Fin 2) (i : Fin 3) : (diskFrequencyBase (q.partial j i)).coeff 0 =
      (diskFrequencyBase (q₂.partial j i)).coeff 0 := by
    rw [coeff_diskFrequencyBase,show q = q₂+rz+rx+ry from rfl,DiskJetData.partial_axis_add (hyOrd.mono (by decide)),
      DiskJetData.partial_axis_add (hxOrd.mono (by decide)),DiskJetData.partial_axis_add (hzOrd.mono (by decide)),
      ← coeff_diskFrequencyBase]
  have hAU (i : Fin 3) : (diskFrequencyBase (q.partial 0 i)).coeff 0 = (![a,0,0] : Fin 3 → K) i :=
    (hAxis 0 i).trans (hU i)
  have hAV (i : Fin 3) : (diskFrequencyBase (q.partial 1 i)).coeff 0 = (![0,b,0] : Fin 3 → K) i :=
    (hAxis 1 i).trans (hV i)
  obtain ⟨r,hr,hqr⟩ := circularFrequencyQuadraticCompleted_extension x y s k t
  let q₁ := principalEllipse x s k t
  have hq : q = q₁+(r+rz+rx+ry) := by
    change q₂+rz+rx+ry = _
    rw [show q₂ = q₁+r from hqr]
    simp only [DiskJetData.add_assoc]
  have hOrd : (r+rz+rx+ry).VanishesBelow 2 :=
    (((hr.add (hzOrd.mono (by decide))).add (hxOrd.mono (by decide))).add (hyOrd.mono (by decide)))
  have hBase (i : Fin 3) : homogeneousComponent 1 (diskFrequencyBase (D i)) =
      homogeneousComponent 1 (diskFrequencyBase (q₁.fieldLine 1 κ τ P.pitch i)) := by
    change homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ P.pitch i)) = _
    rw [hq,DiskJetData.fieldLine_add,Pi.add_apply,(diskFrequencyBase (K:=K)).map_add,map_add,
      (diskFrequencyBase_order (hOrd.fieldLineChange 1 κ τ P.pitch i)).homogeneousComponent_eq_zero (by decide),add_zero]
  obtain ⟨hB₀,hB₁⟩ := principalEllipse_base_velocity x y s k t
  have hb₀ : homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ P.pitch 0)) = C (-w*a)*vPoly :=
    (hBase 0).trans hB₀
  have hb₁ : homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ P.pitch 1)) = C (w*b)*uPoly :=
    (hBase 1).trans hB₁
  have hUA : E P.covariantU = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantU] using
      diskScalar_zero_of_map 4 (circularTargets x y (RingHom.id K)).covariantU
  have hVC : E P.covariantV = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantV] using
      diskScalar_zero_of_map 4 (circularTargets x y (RingHom.id K)).covariantV
  let A₁ := a*s*M+2*w*a*B-6*w*a*A+2*w*b*U
  let A₂ := a*s*N-2*w*a*B
  let C₁ := 2*w*b*U
  let C₂ := b*s*R+6*w*b*V-2*w*b*U-2*w*a*B
  have hAU₂ : (diskFrequencyBase (q.partial 0 2)).coeff 0 = 0 := hAU 2
  have hAV₂ : (diskFrequencyBase (q.partial 1 2)).coeff 0 = 0 := hAV 2
  have hCovU : diskFrequencyLinear 4 (homogeneousComponent 3 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)) =
      C A₁*uPoly^2*vPoly+C A₂*vPoly^3 := by
    rw [diskFrequencyLinear_covariant_degree (n:=2) 4 q κ τ _ _ 0 hSh hs₂ hDOrd hUA]
    change _ = _
    change homogeneousComponent (2+1) (diskFrequencyLinear 4 (q.fieldLine 1 κ τ P.pitch 0)) = _ at hD₀
    simp only [hAU₂,hAU,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,vecHead,vecTail,
      hD₀,hb₀,hb₁,hs₀,hs₁,map_zero,zero_mul,add_zero]
    simp only [A₁,A₂,X₄,Y₄,uPoly,vPoly,pderiv_X,pderiv_pow,pderiv_C,pderiv_mul,map_add,map_sub,map_mul,map_neg,
      Pi.single_apply,ite_true,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,map_ofNat]
    ring
  have hCovV : diskFrequencyLinear 4 (homogeneousComponent 3 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)) =
      C C₁*uPoly^3+C C₂*uPoly*vPoly^2 := by
    rw [diskFrequencyLinear_covariant_degree (n:=2) 4 q κ τ _ _ 1 hSh hs₂ hDOrd hVC]
    change homogeneousComponent (2+1) (diskFrequencyLinear 4 (q.fieldLine 1 κ τ P.pitch 1)) = _ at hD₁
    simp only [hAV₂,hAV,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,vecHead,vecTail,
      hD₁,hb₀,hb₁,hs₀,hs₁,map_zero,zero_mul,add_zero]
    simp only [C₁,C₂,X₄,Y₄,uPoly,vPoly,pderiv_X,pderiv_pow,pderiv_C,pderiv_mul,map_add,map_sub,map_mul,map_neg,
      Pi.single_apply,ite_true,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,map_ofNat]
    ring
  change diskFrequencyLinear 4 (circularFrequencyCubicCurl x y s k t) =
    C (3*C₁-A₁)*uPoly^2+C (C₂-3*A₂)*vPoly^2
  change diskFrequencyLinear 4 (q.curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV) = _
  rw [DiskJetData.curlRow,transverseCurl,map_sub (diskFrequencyLinear (K:=K) 4),diskFrequencyLinear_pderiv,
    diskFrequencyLinear_pderiv,hCovU,hCovV]
  simp only [uPoly,vPoly,pderiv_X,pderiv_pow,pderiv_C,pderiv_mul,map_add,map_sub,map_mul,map_neg,
    Pi.single_apply,ite_true,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
    zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,map_ofNat]
  ring

theorem circularFrequencyCubicCurl_trace_four [NeZero (2 : K)] [NeZero (3 : K)]
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    ∃ A B : K, diskFrequencyLinear 4 (circularFrequencyCubicCurl x y s k t) =
      C A*uPoly^2+C B*vPoly^2 := by
  let f := circularCubicCurlFourScalars x y s k t
  exact ⟨f.1,f.2,circularFrequencyCubicCurl_trace_four_exact x y s k t hs ha⟩

theorem circularFrequencyCubicCurl_mixed_degree [NeZero (2 : K)] [NeZero (3 : K)]
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    LinearDegreeLE 3 (transverseCoefficient (circularFrequencyCubicCurl x y s k t) 1 1) := by
  intro e he
  by_cases h : e = 4
  · subst e
    obtain ⟨A,B,hF⟩ := circularFrequencyCubicCurl_trace_four x y s k t hs ha
    have hCoeff := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 1 1) hF
    simp only [transverseCoefficient,coeff_diskFrequencyLinear] at hCoeff ⊢
    rw [hCoeff]
    have h₀ : Finsupp.single (0:Fin 2) 2 ≠ Finsupp.single 0 1+Finsupp.single 1 1 := by
      intro h
      have h' := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      simp at h'
    have h₁ : Finsupp.single (1:Fin 2) 2 ≠ Finsupp.single 0 1+Finsupp.single 1 1 := by
      intro h
      have h' := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
      simp at h'
    rw [uPoly,vPoly,MvPolynomial.coeff_add,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
      coeff_monomial,ite_eq_right h₀,coeff_monomial,ite_eq_right h₁,add_zero]
  · exact circularFrequencyCubicCurl_degree x y s k t hs ha _ e (by omega)

theorem circularLinearFrequencyDifferentialRow_range [NeZero (2 : K)] [NeZero (3 : K)]
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    LaurentRange (-1) 4 (circularLinearFrequencyRows x y s k t 1) :=
  circularLinearFrequencyDifferentialRow_range_of_mixed x y s k t 3 (by decide) (by decide) hs ha
    (circularFrequencyCubicCurl_mixed_degree x y s k t hs ha)

end

end GarrenBoozer.Generic
