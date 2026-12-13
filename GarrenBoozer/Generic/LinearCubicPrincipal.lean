import GarrenBoozer.Generic.LinearCubicInput
import GarrenBoozer.Generic.BoundedHomogeneousPrimitive

/-! Highest traces of the exact cubic triangle. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K]

private def circularFrequencyCubicTriangle (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) :=
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let q := circularFrequencyQuadraticCompleted x y s k t
  triangularShapeCoefficients (n := 2) q (AddMonoidAlgebra.map (constantBaseFrequencyAngle s)) 1 κ τ
    (constantBaseFrequencyOfScalar (1/3:K)) (constantBaseFrequencyOfScalar (1/2:K)*κInv) c 0
    (constantBaseFrequencyOfScalar ∘ fun j : ℕ => (((j : K)+1)⁻¹)) P.pitch P.covariantU P.covariantV P.metric P.jacobian

def circularFrequencyCubicTangent (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :=
  (circularFrequencyCubicTriangle x y s k t).1

def circularFrequencyCubicNormal (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :=
  (circularFrequencyCubicTriangle x y s k t).2.1

def circularFrequencyCubicBinormal (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :=
  (circularFrequencyCubicTriangle x y s k t).2.2

def circularFrequencyCubicParticular (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :=
  let q := circularFrequencyQuadraticCompleted x y s k t
  let θ := AddMonoidAlgebra.map (constantBaseFrequencyAngle s) (M := Fin 2 →₀ ℕ)
  ((q+singleShapeTerm θ 2 (circularFrequencyCubicTangent x y s k t))+
    singleShapeTerm θ 0 (circularFrequencyCubicNormal x y s k t))+
    singleShapeTerm θ 1 (circularFrequencyCubicBinormal x y s k t)

theorem circularFrequencyCubicParticular_eq (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
    let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
    circularFrequencyCubicParticular x y s k t =
      circularParticularStep 2 constantBaseFrequencyOfScalar (circularFrequencyQuadraticCompleted x y s k t)
        (AddMonoidAlgebra.map (constantBaseFrequencyAngle s)) κ τ κInv c P := by
  intro P κ τ κInv c
  have hh : ((2 : K)+1)⁻¹ = 1/3 := by rw [show (2:K)+1 = 3 by norm_num,one_div]
  simp only [circularFrequencyCubicParticular,circularFrequencyCubicTangent,circularFrequencyCubicNormal,
    circularFrequencyCubicBinormal,circularFrequencyCubicTriangle,circularParticularStep,Nat.cast_ofNat,hh]
  rfl

theorem circularFrequencyCubicTangent_degree (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    (circularFrequencyCubicTangent x y s k t).IsHomogeneous 3 := by
  change ((-(uPoly*homogeneousComponent 2 _+vPoly*homogeneousComponent 2 _))*C _).IsHomogeneous 3
  rw [mul_comm]
  exact (((isHomogeneous_X _ (0:Fin 2)).mul (homogeneousComponent_isHomogeneous _ _)).add
    ((isHomogeneous_X _ (1:Fin 2)).mul (homogeneousComponent_isHomogeneous _ _))).neg.C_mul _

theorem circularFrequencyCubicNormal_degree (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    (circularFrequencyCubicNormal x y s k t).IsHomogeneous 3 := by
  change (homogeneousComponent 3 _*C _).IsHomogeneous 3
  rw [mul_comm]
  exact (homogeneousComponent_isHomogeneous _ _).C_mul _

theorem circularFrequencyCubicBinormal_degree (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    (circularFrequencyCubicBinormal x y s k t).IsHomogeneous 3 := by
  change (primitiveVWith (K := constantBaseFrequencies K) _ (-homogeneousComponent 2 _*C _)+
    monomial (Finsupp.single 0 3) 0).IsHomogeneous 3
  rw [monomial_zero,add_zero]
  apply primitiveVWith_homogeneous
  rw [mul_comm]
  exact (homogeneousComponent_isHomogeneous _ _).neg.C_mul _

set_option maxHeartbeats 650000 in
theorem circularFrequencyCubicTangent_trace (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (e : ℤ) (he : 3 ≤ e) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) :
    diskFrequencyLinear e (circularFrequencyCubicTangent x y s k t) =
      C (if e = 3 then -s^3*k*x.eta^3/6 else 0)*uPoly^3+
      C (if e = 3 then s^3*k*x.eta⁻¹/2 else 0)*uPoly*vPoly^2 := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let q := circularFrequencyQuadraticCompleted x y s k t
  let E := diskFrequencyLinear (K:=K) e
  have hκ : frequencyLinear e κ = 0 := (baseFrequencyInput_degree 1 k 0 (by decide)) e (by omega)
  have hτ : frequencyLinear e τ = 0 := (baseFrequencyInput_degree 0 t 0 (by decide)) e (by omega)
  obtain ⟨hS,hU,hV,hZ⟩ := circularFrequencyQuadraticCompleted_trace_high x y s k t e he hs ha h2
  obtain ⟨hAxisU,hAxisV⟩ := circularFrequencyQuadraticCompleted_axisPartials x y s k t
  have hT (i : Fin 3) : (E (q.toroidal i)).IsHomogeneous 2 := by
    fin_cases i
    · change (diskFrequencyLinear e (q.toroidal 0)).IsHomogeneous 2
      rw [hU]
      exact ((((isHomogeneous_X _ (0:Fin 2)).pow 2).C_mul _).sub
        (((isHomogeneous_X _ (1:Fin 2)).pow 2).C_mul _)).C_mul _
    · change (diskFrequencyLinear e (q.toroidal 1)).IsHomogeneous 2
      rw [hV]
      exact (((isHomogeneous_X _ (0:Fin 2)).C_mul _).mul (isHomogeneous_X _ (1:Fin 2))).C_mul _
    · change (diskFrequencyLinear e (q.toroidal 2)).IsHomogeneous 2
      rw [hZ]
      exact isHomogeneous_zero _ _ _
  have hPitch : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id K)).pitch
  have hAU : E P.covariantU = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantU] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id K)).covariantU
  have hCV : E P.covariantV = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantV] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id K)).covariantV
  have hA := diskFrequencyLinear_rawCovariant_component_of_zeroTrace e 2 q κ τ _ _ hκ hτ hPitch hAU hS hT 0
  have hC := diskFrequencyLinear_rawCovariant_component_of_zeroTrace e 2 q κ τ _ _ hκ hτ hPitch hCV hS hT 1
  change (∀ i, (diskFrequencyBase (q.partial 0 i)).coeff 0 = (![x.eta,0,0] : Fin 3 → K) i) at hAxisU
  change (∀ i, (diskFrequencyBase (q.partial 1 i)).coeff 0 = (![0,x.eta⁻¹,0] : Fin 3 → K) i) at hAxisV
  change diskFrequencyLinear e (q.toroidal 0) = _ at hU
  change diskFrequencyLinear e (q.toroidal 1) = _ at hV
  change diskFrequencyLinear e (q.toroidal 2) = _ at hZ
  simp only [Fin.sum_univ_three,hAxisU,hAxisV,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,vecHead,vecTail,map_zero,zero_mul,zero_add,add_zero,hU,hV,hZ,mul_zero] at hA hC
  let A := homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)
  let B := homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)
  let f := constantBaseFrequencyOfScalar (1/3:K)
  have hf : diskFrequencyLinear e (C f : DiskPolynomial (constantBaseFrequencies K)) = 0 :=
    diskFrequencyLinear_const e _
  have hbase : diskFrequencyBase (C f : DiskPolynomial (constantBaseFrequencies K)) = C (1/3:K) := by
    rw [diskFrequencyBase_C,frequencyBase_ofScalar]
  change E (-(uPoly*A+vPoly*B)*C f) = _
  rw [diskFrequencyLinear_mul,hf,hbase,mul_zero,zero_add,E.map_neg,E.map_add,
    diskFrequencyLinear_mul,diskFrequencyLinear_mul,diskFrequencyBase_X,diskFrequencyBase_X,
    diskFrequencyLinear_X,diskFrequencyLinear_X,zero_mul,zero_mul,add_zero,add_zero]
  change -((uPoly : DiskPolynomial K)*diskFrequencyLinear e A+vPoly*diskFrequencyLinear e B)*C (1/3:K) = _
  change diskFrequencyLinear e A = _ at hA
  change diskFrequencyLinear e B = _ at hC
  rw [hA,hC]
  have hei : e-1 = 2 ↔ e = 3 := by omega
  by_cases he₃ : e = 3
  · have hj : (3 : ℤ)-1 = 2 := by decide
    simp only [he₃,hj,ite_true]
    have hA₀ : -(x.eta*s*(s^2*k*x.eta^2/2))*(1/3) = -s^3*k*x.eta^3/6 := by
      have h6 : (6 : K) = 2*3 := by norm_num
      rw [h6]
      field_simp [h2,h3]
    have hA₁ : (x.eta*s*(s^2*k*(x.eta⁻¹)^2/2)+x.eta⁻¹*s*(s^2*k))*(1/3) =
        s^3*k*x.eta⁻¹/2 := by
      field_simp [ha,h2,h3]
      ring
    have HA₀ := congrArg (C (σ:=Fin 2)) hA₀
    have HA₁ := congrArg (C (σ:=Fin 2)) hA₁
    simp only [map_add,map_mul,map_neg,map_sub,map_pow] at HA₀ HA₁ ⊢
    linear_combination uPoly^3*HA₀+uPoly*vPoly^2*HA₁
  · simp [he₃,mt hei.mp he₃]

theorem circularFrequency_singleShape_order {n : ℕ} (s : K) (i : Fin 3)
    (p : DiskPolynomial (constantBaseFrequencies K)) (hp : p.IsHomogeneous n) :
    (singleShapeTerm (AddMonoidAlgebra.map (constantBaseFrequencyAngle s)) i p).VanishesBelow n := by
  have h := vanishesBelow_of_homogeneous hp
  have hD : VanishesBelow n (AddMonoidAlgebra.map (constantBaseFrequencyAngle s) p) := by
    intro d hd
    simp only [AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply,h d hd,map_zero]
  intro j
  fin_cases i <;> fin_cases j <;> first | exact ⟨h,hD⟩ | exact ⟨VanishesBelow.zero _,VanishesBelow.zero _⟩

theorem circularFrequencyQuadraticCompleted_order
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    (circularFrequencyQuadraticCompleted x y s k t).VanishesBelow 1 := by
  obtain ⟨r,hr,he⟩ := circularFrequencyQuadraticCompleted_extension x y s k t
  rw [he]
  exact (leadingPlanarEllipse_order _ _ _ _ _ _).add (hr.mono (by decide))

set_option maxHeartbeats 850000 in
/-- The highest radial cubic trace is the angular derivative of the
highest longitudinal trace. All contributions from the quadratic input
have already disappeared at these exponents. -/
theorem circularFrequencyCubicNormal_trace (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (e : ℤ) (he : 4 ≤ e) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) :
    diskFrequencyLinear e (circularFrequencyCubicNormal x y s k t) =
      C s*diskFrequencyLinear (e-1) (circularFrequencyCubicTangent x y s k t) := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let q := circularFrequencyQuadraticCompleted x y s k t
  let z := circularFrequencyCubicTangent x y s k t
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let r := singleShapeTerm θ 2 z
  let qZ := q+r
  let D := qZ.fieldLine 1 κ τ P.pitch
  let E := diskFrequencyLinear (K:=K) e
  let W := C s*diskFrequencyLinear (e-1) z
  have hκ : frequencyLinear e κ = 0 := (baseFrequencyInput_degree 1 k 0 (by decide)) e (by omega)
  have hτ : frequencyLinear e τ = 0 := (baseFrequencyInput_degree 0 t 0 (by decide)) e (by omega)
  obtain ⟨hS,hU,hV,hZ⟩ := circularFrequencyQuadraticCompleted_trace_high x y s k t e (by omega) hs ha h2
  have hTor (i : Fin 3) : E (q.toroidal i) = 0 := by
    have hj : e-1 ≠ 2 := by omega
    fin_cases i
    · change diskFrequencyLinear e (q.toroidal 0) = _
      simpa only [hj,ite_false,map_zero,zero_mul,mul_zero,sub_self] using hU
    · change diskFrequencyLinear e (q.toroidal 1) = _
      simpa only [hj,ite_false,map_zero,zero_mul,mul_zero] using hV
    · exact hZ
  have hZ₀ : E z = 0 := by
    simpa only [E,z,show e ≠ 3 by omega,ite_false,map_zero,zero_mul,zero_add] using
      circularFrequencyCubicTangent_trace x y s k t e (by omega) hs ha h2 h3
  have hqS (i : Fin 3) : E (qZ.shape i) = 0 := by
    change E (q.shape i+r.shape i) = 0
    rw [E.map_add,show E (q.shape i) = 0 from hS i,zero_add]
    fin_cases i
    · exact E.map_zero
    · exact E.map_zero
    · exact hZ₀
  have hqT (i : Fin 3) : E (qZ.toroidal i) = ![0,0,W] i := by
    change E (q.toroidal i+r.toroidal i) = _
    rw [E.map_add,hTor,zero_add]
    fin_cases i
    · exact E.map_zero
    · exact E.map_zero
    · exact diskFrequencyLinear_angle _ _ _
  have hPitch : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id K)).pitch
  have hMetric : E P.metric = 0 := by
    have hh := congrArg CircularTargets.metric (circularTargets_map x y (RingHom.id K) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at hh
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id K)).metric = P.metric at hh
    rw [← hh]
    exact diskScalar_zero_of_map _ _
  have hD (i : Fin 3) : diskFrequencyLinear e (D i) = ![0,0,W] i :=
    (diskFrequencyLinear_fieldLine_of_zeroTrace e qZ κ τ _ hκ hτ hPitch hqS i).trans (hqT i)
  have hD0 : diskFrequencyLinear e (D 0) = 0 := hD 0
  have hD1 : diskFrequencyLinear e (D 1) = 0 := hD 1
  have hD2 : diskFrequencyLinear e (D 2) = W := hD 2
  have hDot : E (qZ.rawMetric 1 κ τ P.pitch P.metric) = diskFrequencyBase (D 2)*W+W*diskFrequencyBase (D 2) := by
    change E (D ⬝ᵥ D-P.metric) = _
    rw [E.map_sub,hMetric,sub_zero]
    simp only [E,dotProduct,map_sum,map_add (diskFrequencyLinear (K:=K) e),diskFrequencyLinear_mul,
      Fin.sum_univ_three,hD0,hD1,hD2,mul_zero,zero_mul,zero_add]
  have hOrder : qZ.VanishesBelow 1 :=
    (circularFrequencyQuadraticCompleted_order x y s k t).add
      ((circularFrequency_singleShape_order s 2 z (circularFrequencyCubicTangent_degree x y s k t)).mono (by decide))
  have hAxis : (diskFrequencyBase (D 2)).coeff 0 = 1 := by
    rw [coeff_diskFrequencyBase,qZ.fieldLine_coeff_axis hOrder 1 κ τ P.pitch 2]
    change frequencyBase ((C (1:constantBaseFrequencies K) : DiskPolynomial _).coeff 0) = _
    rw [coeff_C,ite_eq_left rfl]
    exact (frequencyBaseHom (K:=K)).map_one
  have hW : W.IsHomogeneous 3 :=
    (diskFrequencyLinear_homogeneous (circularFrequencyCubicTangent_degree x y s k t) (e-1)).C_mul _
  have hProj : diskFrequencyLinear e (homogeneousComponent 3 (qZ.rawMetric 1 κ τ P.pitch P.metric)) = W+W := by
    rw [diskFrequencyLinear_component,show diskFrequencyLinear e (qZ.rawMetric 1 κ τ P.pitch P.metric) = _ from hDot,
      map_add,mul_comm W (diskFrequencyBase (D 2)),
      homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hW),hAxis,map_one,one_mul,
      homogeneousComponent_eq_self hW]
  let f := constantBaseFrequencyOfScalar (1/2:K)*κInv
  have hf : frequencyLinear e f = 0 :=
    ((LinearDegreeLE.scalar 0 _).mul (baseFrequencyInput_degree 1 (-k) 0 (by decide))) e (by omega)
  have hf₀ : frequencyBase f = 1/2 := by
    change frequencyBaseHom f = _
    rw [show f = constantBaseFrequencyOfScalar (1/2:K)*κInv from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase (constantBaseFrequencyOfScalar (1/2:K))*frequencyBase κInv = _
    simp [κInv,frequencyBase_ofScalar,frequencyBase_input]
  change diskFrequencyLinear e (homogeneousComponent 3 (qZ.rawMetric 1 κ τ P.pitch P.metric)*C f) = W
  rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hf,hf₀,map_zero,mul_zero,zero_add,hProj]
  have hhalf : (C (1/2:K) : DiskPolynomial K)*(1+1) = 1 := by
    rw [show (1+1:DiskPolynomial K) = 2 by ring,← map_ofNat C 2,← map_mul,div_mul_cancel₀ _ h2,map_one]
  linear_combination W*hhalf

set_option maxHeartbeats 900000 in
/-- The top cubic binormal response is obtained by integrating the
Jacobian response to the top normal cubic term. -/
theorem circularFrequencyCubicBinormal_trace_primitive (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (e : ℤ) (he : 4 ≤ e) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) :
    let X := diskFrequencyLinear e (circularFrequencyCubicNormal x y s k t)
    diskFrequencyLinear e (circularFrequencyCubicBinormal x y s k t) =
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
  let qX := q+rz+ru
  let E := diskFrequencyLinear (K:=K) e
  have hκ : frequencyLinear e κ = 0 := (baseFrequencyInput_degree 1 k 0 (by decide)) e (by omega)
  have hτ : frequencyLinear e τ = 0 := (baseFrequencyInput_degree 0 t 0 (by decide)) e (by omega)
  have hL : frequencyLinear e (1:constantBaseFrequencies K) = 0 := LinearDegreeLE.one 0 e (by omega)
  have hc : frequencyLinear e c = 0 := by
    simp [c,frequencyLinear_mul,hκ,frequencyLinear_ofScalar]
  have hc₀ : frequencyBase c = b := by
    change frequencyBaseHom c = _
    rw [show c = κ*constantBaseFrequencyOfScalar b from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase κ*frequencyBase (constantBaseFrequencyOfScalar b) = _
    simp [κ,frequencyBase_input,frequencyBase_ofScalar]
  obtain ⟨hS,hU,hV,hT⟩ := circularFrequencyQuadraticCompleted_trace_high x y s k t e (by omega) hs ha h2
  have hTor (i : Fin 3) : E (q.toroidal i) = 0 := by
    have hj : e-1 ≠ 2 := by omega
    fin_cases i
    · change diskFrequencyLinear e (q.toroidal 0) = _
      simpa only [hj,ite_false,map_zero,zero_mul,mul_zero,sub_self] using hU
    · change diskFrequencyLinear e (q.toroidal 1) = _
      simpa only [hj,ite_false,map_zero,zero_mul,mul_zero] using hV
    · exact hT
  have hZ₀ : E z = 0 := by
    simpa only [E,z,show e ≠ 3 by omega,ite_false,map_zero,zero_mul,zero_add] using
      circularFrequencyCubicTangent_trace x y s k t e (by omega) hs ha h2 h3
  have hShape (i : Fin 3) : E (qX.shape i) = ![X,0,0] i := by
    change E (q.shape i+rz.shape i+ru.shape i) = _
    rw [E.map_add,E.map_add,show E (q.shape i) = 0 from hS i,zero_add]
    fin_cases i
    · change E 0+E u = X
      rw [E.map_zero,zero_add]
    · change E 0+E 0 = 0
      rw [E.map_zero,add_zero]
    · change E z+E 0 = 0
      rw [hZ₀,E.map_zero,add_zero]
  have hXd : X.IsHomogeneous 3 :=
    diskFrequencyLinear_homogeneous (circularFrequencyCubicNormal_degree x y s k t) e
  have hXord := vanishesBelow_of_homogeneous hXd
  have hShapeOrder (i : Fin 3) : VanishesBelow 3 (E (qX.shape i)) := by
    rw [hShape]
    fin_cases i
    · exact hXord
    · exact VanishesBelow.zero _
    · exact VanishesBelow.zero _
  have hrz : rz.VanishesBelow 3 := circularFrequency_singleShape_order s 2 z (circularFrequencyCubicTangent_degree x y s k t)
  have hru : ru.VanishesBelow 3 := circularFrequency_singleShape_order s 0 u (circularFrequencyCubicNormal_degree x y s k t)
  have hTorOrder (i : Fin 3) : VanishesBelow 3 (E (qX.toroidal i)) := by
    change VanishesBelow 3 (E (q.toroidal i+rz.toroidal i+ru.toroidal i))
    rw [E.map_add,E.map_add,hTor,zero_add]
    exact (diskFrequencyLinear_order (hrz i).2 e).add (diskFrequencyLinear_order (hru i).2 e)
  obtain ⟨hAxisU,hAxisV⟩ := circularFrequencyQuadraticCompleted_axisPartials x y s k t
  have hPartial (j : Fin 2) (i : Fin 3) : (diskFrequencyBase (qX.partial j i)).coeff 0 =
      (diskFrequencyBase (q.partial j i)).coeff 0 := by
    rw [coeff_diskFrequencyBase,show qX = q+rz+ru from rfl,
      DiskJetData.partial_axis_add (hru.mono (by decide)),DiskJetData.partial_axis_add (hrz.mono (by decide)),
      ← coeff_diskFrequencyBase]
  have hxU : (diskFrequencyBase (qX.partial 0 1)).coeff 0 = 0 := (hPartial 0 1).trans (hAxisU 1)
  have hxV : (diskFrequencyBase (qX.partial 1 1)).coeff 0 = b := (hPartial 1 1).trans (hAxisV 1)
  have hQorder : qX.VanishesBelow 1 := ((circularFrequencyQuadraticCompleted_order x y s k t).add
    (hrz.mono (by decide))).add (hru.mono (by decide))
  have hAxisT (i : Fin 3) : (qX.toroidalTangent 1 κ τ i).coeff 0 =
      ((![0,0,C 1] : ShapeVector (constantBaseFrequencies K)) i).coeff 0 := by
    have hh := hQorder.toroidalChange 1 κ τ i 0 (by simp)
    rw [DiskJetData.toroidalTangent,Pi.add_apply,MvPolynomial.coeff_add,hh,add_zero]
  have hφ₁ : (diskFrequencyBase (qX.toroidalTangent 1 κ τ 1)).coeff 0 = 0 := by
    rw [coeff_diskFrequencyBase,hAxisT]
    exact (frequencyBaseHom (K:=K)).map_zero
  have hφ₂ : (diskFrequencyBase (qX.toroidalTangent 1 κ τ 2)).coeff 0 = 1 := by
    rw [coeff_diskFrequencyBase,hAxisT]
    change frequencyBase ((C (1:constantBaseFrequencies K) : DiskPolynomial _).coeff 0) = _
    rw [coeff_C,ite_eq_left rfl]
    exact (frequencyBaseHom (K:=K)).map_one
  have hJ : E P.jacobian = 0 := by
    have hh := congrArg CircularTargets.jacobian (circularTargets_map x y (RingHom.id K) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at hh
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id K)).jacobian = P.jacobian at hh
    rw [← hh]
    exact diskScalar_zero_of_map _ _
  have hProj := diskFrequencyLinear_jacobian_normal e qX 1 κ τ P.jacobian X hXord (hShape 0) (hShape 1)
    (hShape 2) (diskFrequencyLinear_toroidalTangent_order e qX 1 κ τ hL hκ hτ hShapeOrder hTorOrder)
    hxU b hxV hφ₁ hφ₂
  have hPder : homogeneousComponent 2 (pderiv 0 X) = pderiv 0 X := by
    rw [homogeneousComponent_pderiv,homogeneousComponent_eq_self hXd]
  rw [show diskFrequencyLinear e P.jacobian = 0 from hJ,map_zero,sub_zero,hPder] at hProj
  let p := -homogeneousComponent 2 (qX.rawJacobian 1 κ τ P.jacobian)*C c
  have hp : diskFrequencyLinear e p = C (-b^2)*pderiv 0 X := by
    change diskFrequencyLinear e (-homogeneousComponent 2 (qX.rawJacobian 1 κ τ P.jacobian)*C c) = _
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,hc,map_zero,mul_zero,zero_add,diskFrequencyBase_C,hc₀,
      map_neg E,hProj]
    simp only [map_neg,map_pow]
    ring
  change E (primitiveVWith (constantBaseFrequencyOfScalar ∘ fun j : ℕ => (((j:K)+1)⁻¹)) p+
    monomial (Finsupp.single 0 3) 0) = _
  rw [monomial_zero,add_zero,show E _ = _ from diskFrequencyLinear_primitive e _ p,hp]

private theorem circularPrimitive_cubic [NeZero (2 : K)] [NeZero (3 : K)] (a b c : K) :
    primitiveVWith (fun j : ℕ => (((j : K)+1)⁻¹)) (C c*pderiv 0 (C a*uPoly^3+C b*uPoly*vPoly^2)) =
      C (c*(3*a))*uPoly^2*vPoly+C (c*b/3)*vPoly^3 := by
  let Y : DiskPolynomial K := C (c*(3*a))*uPoly^2*vPoly+C (c*b/3)*vPoly^3
  let p : DiskPolynomial K := C c*pderiv 0 (C a*uPoly^3+C b*uPoly*vPoly^2)
  have hu := isHomogeneous_X (R:=K) (0:Fin 2)
  have hv := isHomogeneous_X (R:=K) (1:Fin 2)
  have hy : Y.IsHomogeneous 3 := (((hu.pow 2).C_mul _).mul hv).add ((hv.pow 3).C_mul _)
  have he : pderiv 1 Y = p := by
    dsimp only [Y,p]
    have h : (c*b/3)*3 = c*b := div_mul_cancel₀ _ (NeZero.ne (3 : K))
    have H := congrArg (C (σ:=Fin 2)) h
    simp only [map_mul,map_ofNat] at H
    have hPD (i : Fin 2) : pderiv i (3 : DiskPolynomial K) = 0 := by
      rw [← map_ofNat C 3,pderiv_C]
    simp only [uPoly,vPoly,pderiv_X,pderiv_mul,pderiv_pow,pderiv_C,map_add,Pi.single_apply,ite_true,
      ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat,map_mul,map_ofNat,hPD]
    linear_combination (vPoly : DiskPolynomial K)^2*H
  have hp : p.IsHomogeneous 2 := by
    have hc : homogeneousComponent 2 (pderiv 1 Y) = pderiv 1 Y := by
      rw [homogeneousComponent_pderiv,homogeneousComponent_eq_self hy]
    rw [← he,← hc]
    exact homogeneousComponent_isHomogeneous _ _
  have hUnits (k : ℕ) (hk : k < 3) : IsUnit (((k:K)+1)) := by
    rw [isUnit_iff_ne_zero]
    have hs : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hs with rfl | rfl | rfl
    · simpa using (one_ne_zero : (1 : K) ≠ 0)
    · simpa [show (1 : K)+1 = 2 by norm_num] using (NeZero.ne (2 : K))
    · simpa [show (2 : K)+1 = 3 by norm_num] using (NeZero.ne (3 : K))
  have hInv (d : Fin 2 →₀ ℕ) (hd : d ∈ p.support) : ((d 1 : K)+1)*((d 1 : K)+1)⁻¹ = 1 := by
    have hdeg : d.degree = 2 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hd)
    have hsum : d 0 + d 1 = 2 := by simpa [Finsupp.degree_eq_sum,Fin.sum_univ_two] using hdeg
    exact mul_inv_cancel₀ (isUnit_iff_ne_zero.mp (hUnits (d 1) (by omega)))
  have hh := primitiveVWith_of_homogeneous_of_bounded_units (n:=2)
    (fun j : ℕ => (((j : K)+1)⁻¹)) hUnits hInv hy hp he
  have hconst : Y.coeff (Finsupp.single 0 3) = 0 := by
    have h₁ : Finsupp.single (0:Fin 2) 2+Finsupp.single 1 1 ≠ Finsupp.single 0 3 := by
      intro h
      have h' := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      simp at h'
    have h₂ : Finsupp.single (1:Fin 2) 3 ≠ Finsupp.single 0 3 := by
      intro h
      have h' := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      simp at h'
    dsimp only [Y,uPoly,vPoly]
    rw [MvPolynomial.coeff_add,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
      MvPolynomial.X,monomial_mul_monomial,mul_one,coeff_monomial,ite_eq_right h₁,
      coeff_monomial,ite_eq_right h₂,add_zero]
  rw [hconst,monomial_zero,add_zero] at hh
  exact hh.symm

theorem circularFrequencyCubicBinormal_trace [NeZero (2 : K)] [NeZero (3 : K)]
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (e : ℤ) (he : 4 ≤ e)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    diskFrequencyLinear e (circularFrequencyCubicBinormal x y s k t) =
      C (if e = 4 then s^4*k*x.eta/2 else 0)*uPoly^2*vPoly+
      C (if e = 4 then -s^4*k*(x.eta⁻¹)^3/6 else 0)*vPoly^3 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  have h3 : (3 : K) ≠ 0 := NeZero.ne _
  rw [circularFrequencyCubicBinormal_trace_primitive x y s k t e he hs ha h2 h3]
  rw [circularFrequencyCubicNormal_trace x y s k t e he hs ha h2 h3,
    circularFrequencyCubicTangent_trace x y s k t (e-1) (by omega) hs ha h2 h3]
  by_cases hh : e = 4
  · have hhe : (4 : ℤ)-1 = 3 := by decide
    simp only [hh,hhe,ite_true]
    have hX : C s*(C (-s^3*k*x.eta^3/6)*uPoly^3+C (s^3*k*x.eta⁻¹/2)*uPoly*vPoly^2) =
        C (s*(-s^3*k*x.eta^3/6))*uPoly^3+C (s*(s^3*k*x.eta⁻¹/2))*uPoly*vPoly^2 := by
      simp only [map_mul]
      ring
    rw [hX,circularPrimitive_cubic]
    have h6 : (6 : K) = 2*3 := by norm_num
    have hA : -(x.eta⁻¹)^2*(3*(s*(-s^3*k*x.eta^3/6))) = s^4*k*x.eta/2 := by
      field_simp [ha,h6,h2,h3]
      ring
    have hB : -(x.eta⁻¹)^2*(s*(s^3*k*x.eta⁻¹/2))/3 = -s^4*k*(x.eta⁻¹)^3/6 := by
      field_simp [ha,h6,h2,h3]
      ring
    rw [hA,hB]
  · have hhe : e-1 ≠ 3 := by omega
    simp only [hh,hhe,ite_false,map_zero,zero_mul,mul_zero,zero_add,add_zero,
      primitiveVWith,support_zero,Finset.sum_empty]

set_option maxHeartbeats 950000 in
/-- The candidate degree-five cubic curl cancels in the retained
covariant rows. Every higher positive coefficient is zero as well. -/
theorem circularFrequencyCubicRawCurl_trace_high [NeZero (2 : K)] [NeZero (3 : K)]
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (e : ℤ) (he : 5 ≤ e)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let q := circularFrequencyCubicParticular x y s k t
    diskFrequencyLinear e (q.curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV) = 0 := by
  intro P κ τ q
  let q₂ := circularFrequencyQuadraticCompleted x y s k t
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let z := circularFrequencyCubicTangent x y s k t
  let X := circularFrequencyCubicNormal x y s k t
  let Y := circularFrequencyCubicBinormal x y s k t
  let rz := singleShapeTerm θ 2 z
  let rx := singleShapeTerm θ 0 X
  let ry := singleShapeTerm θ 1 Y
  let E := diskFrequencyLinear (K:=K) e
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  have h3 : (3 : K) ≠ 0 := NeZero.ne _
  have hκ : frequencyLinear e κ = 0 := (baseFrequencyInput_degree 1 k 0 (by decide)) e (by omega)
  have hτ : frequencyLinear e τ = 0 := (baseFrequencyInput_degree 0 t 0 (by decide)) e (by omega)
  obtain ⟨hQS,hQU,hQV,hQZ⟩ := circularFrequencyQuadraticCompleted_trace_high x y s k t e (by omega) hs ha h2
  have hQTor (i : Fin 3) : E (q₂.toroidal i) = 0 := by
    have hj : e-1 ≠ 2 := by omega
    fin_cases i
    · change diskFrequencyLinear e (q₂.toroidal 0) = _
      simpa only [hj,ite_false,map_zero,zero_mul,mul_zero,sub_self] using hQU
    · change diskFrequencyLinear e (q₂.toroidal 1) = _
      simpa only [hj,ite_false,map_zero,zero_mul,mul_zero] using hQV
    · exact hQZ
  have hz (j : ℤ) (hj : 4 ≤ j) : diskFrequencyLinear j z = 0 := by
    simpa only [z,show j ≠ 3 by omega,ite_false,map_zero,zero_mul,zero_add] using
      circularFrequencyCubicTangent_trace x y s k t j (by omega) hs ha h2 h3
  have hx : E X = 0 := by
    change diskFrequencyLinear e (circularFrequencyCubicNormal x y s k t) = 0
    rw [circularFrequencyCubicNormal_trace x y s k t e (by omega) hs ha h2 h3,hz (e-1) (by omega),mul_zero]
  have hy : E Y = 0 := by
    simpa only [E,Y,show e ≠ 4 by omega,ite_false,map_zero,zero_mul,zero_add] using
      circularFrequencyCubicBinormal_trace x y s k t e (by omega) hs ha
  have hS : q.shape = q₂.shape+rz.shape+rx.shape+ry.shape := rfl
  have hT : q.toroidal = q₂.toroidal+rz.toroidal+rx.toroidal+ry.toroidal := rfl
  have hShape (i : Fin 3) : E (q.shape i) = 0 := by
    rw [hS,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,show E (q₂.shape i) = 0 from hQS i,
      zero_add]
    fin_cases i
    · change E 0+E X+E 0 = 0
      rw [E.map_zero,hx,add_zero,add_zero]
    · change E 0+E 0+E Y = 0
      rw [E.map_zero,hy,add_zero,add_zero]
    · change diskFrequencyLinear e z+E 0+E 0 = 0
      rw [E.map_zero,hz e (by omega),add_zero,add_zero]
  have hTor (i : Fin 3) : E (q.toroidal i) =
      ![C s*diskFrequencyLinear (e-1) X,C s*diskFrequencyLinear (e-1) Y,0] i := by
    rw [hT,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,hQTor,zero_add]
    fin_cases i
    · change E 0+diskFrequencyLinear e (θ X)+E 0 = _
      rw [E.map_zero,zero_add,add_zero,diskFrequencyLinear_angle]
      rfl
    · change E 0+E 0+diskFrequencyLinear e (θ Y) = _
      rw [E.map_zero,zero_add,zero_add,diskFrequencyLinear_angle]
      rfl
    · change diskFrequencyLinear e (θ z)+E 0+E 0 = 0
      rw [E.map_zero,add_zero,add_zero,diskFrequencyLinear_angle,hz (e-1) (by omega),mul_zero]
  have hTorD (i : Fin 3) : (E (q.toroidal i)).IsHomogeneous 3 := by
    rw [hTor]
    fin_cases i
    · exact (diskFrequencyLinear_homogeneous (circularFrequencyCubicNormal_degree x y s k t) (e-1)).C_mul _
    · exact (diskFrequencyLinear_homogeneous (circularFrequencyCubicBinormal_degree x y s k t) (e-1)).C_mul _
    · exact isHomogeneous_zero _ _ _
  have hPitch : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id K)).pitch
  have hU : E P.covariantU = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantU] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id K)).covariantU
  have hV : E P.covariantV = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantV] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id K)).covariantV
  have hzOrd := (circularFrequency_singleShape_order s 2 z (circularFrequencyCubicTangent_degree x y s k t)).mono
    (show 2 ≤ 3 by decide)
  have hxOrd := (circularFrequency_singleShape_order s 0 X (circularFrequencyCubicNormal_degree x y s k t)).mono
    (show 2 ≤ 3 by decide)
  have hyOrd := (circularFrequency_singleShape_order s 1 Y (circularFrequencyCubicBinormal_degree x y s k t)).mono
    (show 2 ≤ 3 by decide)
  obtain ⟨hAU,hAV⟩ := circularFrequencyQuadraticCompleted_axisPartials x y s k t
  have hAxis (j : Fin 2) (i : Fin 3) : (diskFrequencyBase (q.partial j i)).coeff 0 =
      (diskFrequencyBase (q₂.partial j i)).coeff 0 := by
    rw [coeff_diskFrequencyBase,show q = q₂+rz+rx+ry from rfl,DiskJetData.partial_axis_add hyOrd,
      DiskJetData.partial_axis_add hxOrd,DiskJetData.partial_axis_add hzOrd,← coeff_diskFrequencyBase]
  have hAxisU (i : Fin 3) : (diskFrequencyBase (q.partial 0 i)).coeff 0 = (![x.eta,0,0] : Fin 3 → K) i :=
    (hAxis 0 i).trans (hAU i)
  have hAxisV (i : Fin 3) : (diskFrequencyBase (q.partial 1 i)).coeff 0 = (![0,x.eta⁻¹,0] : Fin 3 → K) i :=
    (hAxis 1 i).trans (hAV i)
  have ht₀ : diskFrequencyLinear e (q.toroidal 0) = C s*diskFrequencyLinear (e-1) X := hTor 0
  have ht₁ : diskFrequencyLinear e (q.toroidal 1) = C s*diskFrequencyLinear (e-1) Y := hTor 1
  have ht₂ : diskFrequencyLinear e (q.toroidal 2) = 0 := hTor 2
  rw [DiskJetData.curlRow,transverseCurl,map_sub (diskFrequencyLinear (K:=K) e),diskFrequencyLinear_pderiv,
    diskFrequencyLinear_pderiv,diskFrequencyLinear_rawCovariant_component_of_zeroTrace e 3 q κ τ _ _
      hκ hτ hPitch hV hShape hTorD 1,diskFrequencyLinear_rawCovariant_component_of_zeroTrace e 3 q κ τ _ _
      hκ hτ hPitch hU hShape hTorD 0]
  simp only [Fin.sum_univ_three,hAxisU,hAxisV,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    vecHead,vecTail,map_zero,zero_mul,mul_zero,zero_add,add_zero,ht₀,ht₁,ht₂]
  change pderiv 0 (C x.eta⁻¹*(C s*diskFrequencyLinear (e-1) (circularFrequencyCubicBinormal x y s k t)))-
    pderiv 1 (C x.eta*(C s*diskFrequencyLinear (e-1) (circularFrequencyCubicNormal x y s k t))) = 0
  rw [circularFrequencyCubicBinormal_trace x y s k t (e-1) (by omega) hs ha,
    circularFrequencyCubicNormal_trace x y s k t (e-1) (by omega) hs ha h2 h3,
    circularFrequencyCubicTangent_trace x y s k t (e-1-1) (by omega) hs ha h2 h3]
  by_cases hh : e-1 = 4
  · have hh' : (4 : ℤ)-1 = 3 := by decide
    simp only [hh,hh',ite_true,pderiv_X,uPoly,vPoly,pderiv_mul,pderiv_pow,pderiv_C,map_add,Pi.single_apply,
      ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Nat.cast_ofNat]
    have h : x.eta⁻¹*(s*(s^4*k*x.eta/2*2)) = x.eta*(s*(s*(s^3*k*x.eta⁻¹/2*2))) := by
      field_simp [ha]
    have H := congrArg (C (σ:=Fin 2)) h
    simp only [map_mul,map_ofNat,map_pow] at H
    linear_combination (uPoly : DiskPolynomial K)*vPoly*H
  · have hh' : e-1-1 ≠ 3 := by omega
    simp only [hh,hh',ite_false,map_zero,mul_zero,zero_mul,zero_add,sub_self]

theorem circularFrequencyCubicRawCurl_range [NeZero (2 : K)] [NeZero (3 : K)]
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0)
    (i j : ℕ) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let q := circularFrequencyCubicParticular x y s k t
    LaurentRange (-1) 4 (transverseCoefficient (q.curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV) i j).1.1.snd := by
  intro P κ τ q
  apply LinearDegreeLE.range
  intro e he
  let F := q.curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV
  have h := circularFrequencyCubicRawCurl_trace_high x y s k t e (by omega) hs ha
  change diskFrequencyLinear e F = 0 at h
  have hh := congrArg (fun p : DiskPolynomial K => transverseCoefficient p i j) h
  simpa only [transverseCoefficient,coeff_diskFrequencyLinear,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using hh

end

end GarrenBoozer.Generic
