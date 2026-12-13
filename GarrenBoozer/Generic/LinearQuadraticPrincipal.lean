import GarrenBoozer.Generic.LinearPoloidalTrace
import GarrenBoozer.Generic.LinearJacobianTrace

/-! The highest-frequency longitudinal quadratic correction in the shared
circular recurrence. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [CommRing K]

set_option maxHeartbeats 400000 in
theorem diskFrequencyLinear_fieldLine_of_zeroTrace (e : ℤ)
    (q : DiskJetData (constantBaseFrequencies K)) (κ τ : constantBaseFrequencies K)
    (pitch : DiskPolynomial (constantBaseFrequencies K))
    (hκ : frequencyLinear e κ = 0) (hτ : frequencyLinear e τ = 0)
    (hp : diskFrequencyLinear e pitch = 0) (hq : ∀ i, diskFrequencyLinear e (q.shape i) = 0)
    (j : Fin 3) :
    diskFrequencyLinear e (q.fieldLine 1 κ τ pitch j) = diskFrequencyLinear e (q.toroidal j) := by
  have h1 : frequencyLinear e (1 : constantBaseFrequencies K) = 0 :=
    LinearDegreeLE.one (K := K) (e-1) e (by omega)
  have hf (i : Fin 3) : diskFrequencyLinear e (q.toroidalChange 1 κ τ i) =
      diskFrequencyLinear e (q.toroidal i) := by
    fin_cases i <;> simp [DiskJetData.toroidalChange, diskFrequencyLinear_mul, diskFrequencyLinear_scalar,
      hq, hκ, hτ]
  have hT (i : Fin 3) : diskFrequencyLinear e ((![0,0,MvPolynomial.C 1] : ShapeVector (constantBaseFrequencies K)) i) = 0 := by
    fin_cases i
    · exact (diskFrequencyLinear e).map_zero
    · exact (diskFrequencyLinear e).map_zero
    · change diskFrequencyLinear e (MvPolynomial.C 1) = 0
      rw [diskFrequencyLinear_scalar, h1, map_zero]
  have hP (i : Fin 3) : diskFrequencyLinear e (pitch*(uPoly*q.partial 1 i-vPoly*q.partial 0 i)) = 0 := by
    rw [diskFrequencyLinear_mul,hp,zero_mul,add_zero]
    have ha : (uPoly*q.partial 1 i-vPoly*q.partial 0 i) =
        uPoly*pderiv 1 (q.shape i)-vPoly*pderiv 0 (q.shape i) := rfl
    rw [ha,diskFrequencyLinear_angular,hq i]
    simp
  have hu (i : Fin 3) : diskFrequencyLinear e (q.fieldLineChange 1 κ τ pitch i) =
      diskFrequencyLinear e (q.toroidal i) := by
    rw [DiskJetData.fieldLineChange, map_add, hf, hP, add_zero]
  rw [DiskJetData.fieldLine, Pi.add_apply, map_add, hT, hu, zero_add]

private theorem diskFrequencyLinear_rawCovariant_of_zeroTrace (e : ℤ)
    (q : DiskJetData (constantBaseFrequencies K)) (κ τ : constantBaseFrequencies K)
    (pitch rhs : DiskPolynomial (constantBaseFrequencies K))
    (hκ : frequencyLinear e κ = 0) (hτ : frequencyLinear e τ = 0)
    (hp : diskFrequencyLinear e pitch = 0) (hr : diskFrequencyLinear e rhs = 0)
    (hq : ∀ i, diskFrequencyLinear e (q.shape i) = 0) (j : Fin 2) :
    diskFrequencyLinear e (q.rawCovariant 1 κ τ pitch rhs j) =
      ∑ i, diskFrequencyLinear e (q.toroidal i)*diskFrequencyBase (q.partial j i) := by
  have hD (i : Fin 3) : diskFrequencyLinear e (q.partial j i) = 0 := by
    change diskFrequencyLinear e (pderiv j (q.shape i)) = _
    rw [diskFrequencyLinear_pderiv,hq i,map_zero]
  rw [DiskJetData.rawCovariant, map_sub,hr,sub_zero]
  unfold dotProduct
  simp only [map_sum, diskFrequencyLinear_mul,hD,mul_zero,zero_add,
    diskFrequencyLinear_fieldLine_of_zeroTrace e q κ τ pitch hκ hτ hp hq]

theorem diskFrequencyLinear_rawCovariant_component_of_zeroTrace (e : ℤ) (n : ℕ)
    (q : DiskJetData (constantBaseFrequencies K)) (κ τ : constantBaseFrequencies K)
    (pitch rhs : DiskPolynomial (constantBaseFrequencies K))
    (hκ : frequencyLinear e κ = 0) (hτ : frequencyLinear e τ = 0)
    (hp : diskFrequencyLinear e pitch = 0) (hr : diskFrequencyLinear e rhs = 0)
    (hq : ∀ i, diskFrequencyLinear e (q.shape i) = 0)
    (hD : ∀ i, (diskFrequencyLinear e (q.toroidal i)).IsHomogeneous n) (j : Fin 2) :
    diskFrequencyLinear e (homogeneousComponent n (q.rawCovariant 1 κ τ pitch rhs j)) =
      ∑ i, MvPolynomial.C ((diskFrequencyBase (q.partial j i)).coeff 0)*diskFrequencyLinear e (q.toroidal i) := by
  rw [diskFrequencyLinear_component,
    diskFrequencyLinear_rawCovariant_of_zeroTrace e q κ τ pitch rhs hκ hτ hp hr hq j, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous (hD i)),
    homogeneousComponent_eq_self (hD i)]

theorem diskScalar_zero_of_map (e : ℤ) (p : DiskPolynomial K) :
    diskFrequencyLinear e (MvPolynomial.map constantBaseFrequencyOfScalar p) = 0 := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_diskFrequencyLinear,MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  exact congrArg TrivSqZeroExt.snd (frequencyTrace_scalar (p.coeff d) e)

section Circular

variable {F : Type*} [Field F]

def principalEllipse (x : CircularParameters F) (s k t : F) : DiskJetData (constantBaseFrequencies F) :=
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let σ := baseFrequencyInput 0 (-(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s) (-1) (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let b := σ*c
  let d := constantBaseFrequencyAngle s
  leadingPlanarEllipse a b c (d a) (d b) (d c)

private def circularFrequencyQuadraticTriangle (x : CircularParameters F) (y : CircularCompletion F) (s k t : F) :=
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let P := circularTargets x y constantBaseFrequencyOfScalar
  triangularShapeCoefficients (n := 1) (principalEllipse x s k t)
    (AddMonoidAlgebra.map (constantBaseFrequencyAngle s)) 1 κ τ
    (constantBaseFrequencyOfScalar ((1+1:F)⁻¹)) (constantBaseFrequencyOfScalar (1/2:F)*κInv)
    (κ*constantBaseFrequencyOfScalar x.eta⁻¹) 0 (fun j => constantBaseFrequencyOfScalar (((j:F)+1)⁻¹))
    P.pitch P.covariantU P.covariantV P.metric P.jacobian

def circularFrequencyQuadraticTangent (x : CircularParameters F) (y : CircularCompletion F) (s k t : F) :=
  (circularFrequencyQuadraticTriangle x y s k t).1

def circularFrequencyQuadraticNormal (x : CircularParameters F) (y : CircularCompletion F) (s k t : F) :=
  (circularFrequencyQuadraticTriangle x y s k t).2.1

def circularFrequencyQuadraticBinormal (x : CircularParameters F) (y : CircularCompletion F) (s k t : F) :=
  (circularFrequencyQuadraticTriangle x y s k t).2.2

theorem frequencyBase_ofScalar (a : F) : frequencyBase (constantBaseFrequencyOfScalar a) = a :=
  congrArg TrivSqZeroExt.fst (frequencyTrace_scalar a (0:ℤ))

theorem frequencyBase_input (a b : F) (e : ℤ) (he : -1 ≤ e) :
    frequencyBase (baseFrequencyInput a b e he) = a :=
  congrArg TrivSqZeroExt.fst (baseFrequencyInput_trace a b e 0 he)

theorem frequencyLinear_input (a b : F) (e j : ℤ) (he : -1 ≤ e) :
    frequencyLinear j (baseFrequencyInput a b e he) = if j = e then b else 0 :=
  congrArg TrivSqZeroExt.snd (baseFrequencyInput_trace a b e j he)

theorem frequencyLinear_ofScalar (a : F) (e : ℤ) : frequencyLinear e (constantBaseFrequencyOfScalar a) = 0 :=
  congrArg TrivSqZeroExt.snd (frequencyTrace_scalar a e)

theorem frequencyLinear_angle_trace (s : F) (a : constantBaseFrequencies F) (e : ℤ) :
    frequencyLinear e (constantBaseFrequencyAngle s a) = s*frequencyLinear (e-1) a :=
  congrArg TrivSqZeroExt.snd (frequencyTrace_angle s a e)

theorem principalEllipse_trace (x : CircularParameters F) (s k t : F) (e : ℤ) (he : 1 ≤ e) :
    let q := principalEllipse x s k t
    (∀ i, diskFrequencyLinear e (q.shape i) = 0) ∧
    (diskFrequencyLinear e (q.toroidal 0) = C (if e = 1 then -s*x.eta*k else 0)*uPoly) ∧
    (diskFrequencyLinear e (q.toroidal 1) = C (if e = 1 then s*x.eta⁻¹*k else 0)*vPoly) ∧
    (diskFrequencyLinear e (q.toroidal 2) = 0) := by
  intro q
  have h0 : e ≠ 0 := by omega
  have h1 : e ≠ -1 := by omega
  have h2 : e-1 ≠ -1 := by omega
  have h3 : e-1 = 0 ↔ e = 1 := by omega
  have huv : diskFrequencyLinear e (uPoly : DiskPolynomial (constantBaseFrequencies F)) = 0 :=
    diskFrequencyLinear_X e 0
  have hvv : diskFrequencyLinear e (vPoly : DiskPolynomial (constantBaseFrequencies F)) = 0 :=
    diskFrequencyLinear_X e 1
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [q, principalEllipse, leadingPlanarEllipse, diskFrequencyLinear_mul,
      diskFrequencyLinear_scalar, frequencyLinear_mul, frequencyLinear_ofScalar, frequencyBase_ofScalar,
      frequencyBase_input, frequencyLinear_input, huv, hvv, h0, h1]
  · simp [q, principalEllipse, leadingPlanarEllipse, diskFrequencyLinear_mul, diskFrequencyLinear_scalar,
      frequencyLinear_angle_trace, frequencyLinear_mul, frequencyLinear_ofScalar, frequencyBase_ofScalar,
      frequencyBase_input, frequencyLinear_input, huv, h3, diskFrequencyBase_X, uPoly]
    split <;> try simp <;> ring
  · simp [q, principalEllipse, leadingPlanarEllipse, diskFrequencyLinear_mul, diskFrequencyLinear_scalar,
      frequencyLinear_angle_trace, frequencyLinear_mul, frequencyLinear_ofScalar, frequencyBase_ofScalar,
      frequencyBase_input, frequencyLinear_input, huv, hvv, h2, h3, diskFrequencyBase_X, vPoly, mul_assoc]
  · simp [q, principalEllipse, leadingPlanarEllipse]

theorem principalEllipse_base (x : CircularParameters F) (s k t : F) :
    let q := principalEllipse x s k t
    diskFrequencyBase (q.shape 0) = C x.eta*uPoly ∧
    diskFrequencyBase (q.shape 1) = C x.eta⁻¹*vPoly ∧ diskFrequencyBase (q.shape 2) = 0 := by
  intro q
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let σ := baseFrequencyInput 0 (-(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s) (-1) (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let b := σ*c
  have hMul (a b : constantBaseFrequencies F) : frequencyBase (a*b) = frequencyBase a*frequencyBase b :=
    (frequencyBaseHom (K := F)).map_mul a b
  have ha : frequencyBase a = x.eta := by simp [a,κInv,hMul,frequencyBase_ofScalar,frequencyBase_input]
  have hc : frequencyBase c = x.eta⁻¹ := by simp [c,κ,hMul,frequencyBase_ofScalar,frequencyBase_input]
  have hb : frequencyBase b = 0 := by simp [b,σ,hMul,frequencyBase_input]
  refine ⟨?_,?_,?_⟩
  · change diskFrequencyBase (C a*uPoly) = _
    simp only [map_mul,diskFrequencyBase_C,ha,show diskFrequencyBase uPoly = uPoly from diskFrequencyBase_X 0]
  · change diskFrequencyBase (C b*uPoly+C c*vPoly) = _
    have hf := (diskFrequencyBase (K := F)).map_add (C b*uPoly) (C c*vPoly)
    rw [hf,(diskFrequencyBase (K := F)).map_mul (C b) uPoly,(diskFrequencyBase (K := F)).map_mul (C c) vPoly]
    simp only [diskFrequencyBase_C,hb,hc,map_zero,zero_mul,zero_add,
      show diskFrequencyBase vPoly = vPoly from diskFrequencyBase_X 1]
  · exact diskFrequencyBase.map_zero

set_option maxHeartbeats 350000 in
/-- At positive frequency degrees the longitudinal quadratic step consists
only of its degree-one curvature contribution. -/
theorem circularFrequencyQuadraticTangent_trace (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) (e : ℤ) (he : 1 ≤ e) :
    diskFrequencyLinear e (circularFrequencyQuadraticTangent x y s k t) =
      C (if e = 1 then s*k*x.eta^2/2 else 0)*uPoly^2-
        C (if e = 1 then s*k*(x.eta⁻¹)^2/2 else 0)*vPoly^2 := by
  let q := principalEllipse x s k t
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let Au := homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)
  let Cv := homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)
  have hκ : frequencyLinear e κ = 0 := by simp [κ,frequencyLinear_input,show e ≠ 0 by omega]
  have hτ : frequencyLinear e τ = 0 := by simp [τ,frequencyLinear_input,show e ≠ 0 by omega]
  obtain ⟨hX,hY,hZ⟩ := principalEllipse_base x s k t
  obtain ⟨hS,hD₀,hD₁,hD₂⟩ := principalEllipse_trace x s k t e he
  change diskFrequencyBase (q.shape 0) = _ at hX
  change diskFrequencyBase (q.shape 1) = _ at hY
  change diskFrequencyBase (q.shape 2) = _ at hZ
  change diskFrequencyLinear e (q.toroidal 0) = _ at hD₀
  change diskFrequencyLinear e (q.toroidal 1) = _ at hD₁
  change diskFrequencyLinear e (q.toroidal 2) = _ at hD₂
  have hP : diskFrequencyLinear e P.pitch = 0 := by
    simpa only [P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id F)).pitch
  have hU : diskFrequencyLinear e P.covariantU = 0 := by
    simpa only [P,RingHom.comp_id,circularTargets_map_covariantU] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id F)).covariantU
  have hV : diskFrequencyLinear e P.covariantV = 0 := by
    simpa only [P,RingHom.comp_id,circularTargets_map_covariantV] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id F)).covariantV
  have hPart (j : Fin 2) (i : Fin 3) : diskFrequencyBase (q.partial j i) =
      pderiv j (diskFrequencyBase (q.shape i)) := diskFrequencyBase_pderiv _ _
  have hDomU : diskFrequencyLinear e Au = C (x.eta*(if e = 1 then -s*x.eta*k else 0))*uPoly := by
    dsimp only [Au]
    rw [diskFrequencyLinear_component,diskFrequencyLinear_rawCovariant_of_zeroTrace e q κ τ _ _ hκ hτ hP hU hS]
    simp only [Fin.sum_univ_three,hPart,hX,hY,hZ,hD₀,hD₁,hD₂,map_zero,zero_mul,add_zero]
    have hd₀ : pderiv 0 (C x.eta*uPoly : DiskPolynomial F) = C x.eta := by simp [uPoly,pderiv_X]
    have hd₁ : pderiv 0 (C x.eta⁻¹*vPoly : DiskPolynomial F) = 0 := by simp [vPoly,pderiv_X]
    rw [hd₀,hd₁,mul_zero,add_zero]
    have hh : C (if e = 1 then -s*x.eta*k else 0)*uPoly*C x.eta =
        (C (x.eta*(if e = 1 then -s*x.eta*k else 0))*uPoly : DiskPolynomial F) := by
      simp only [map_mul]
      ring
    rw [hh]
    exact homogeneousComponent_eq_self ((isHomogeneous_X _ (0:Fin 2)).C_mul _)
  have hDomV : diskFrequencyLinear e Cv = C (x.eta⁻¹*(if e = 1 then s*x.eta⁻¹*k else 0))*vPoly := by
    dsimp only [Cv]
    rw [diskFrequencyLinear_component,diskFrequencyLinear_rawCovariant_of_zeroTrace e q κ τ _ _ hκ hτ hP hV hS]
    simp only [Fin.sum_univ_three,hPart,hX,hY,hZ,hD₀,hD₁,hD₂,map_zero,zero_mul,add_zero]
    have hd₀ : pderiv 1 (C x.eta*uPoly : DiskPolynomial F) = 0 := by simp [uPoly,pderiv_X]
    have hd₁ : pderiv 1 (C x.eta⁻¹*vPoly : DiskPolynomial F) = C x.eta⁻¹ := by simp [vPoly,pderiv_X]
    rw [hd₀,hd₁,mul_zero,zero_add]
    have hh : C (if e = 1 then s*x.eta⁻¹*k else 0)*vPoly*C x.eta⁻¹ =
        (C (x.eta⁻¹*(if e = 1 then s*x.eta⁻¹*k else 0))*vPoly : DiskPolynomial F) := by
      simp only [map_mul]
      ring
    rw [hh]
    exact homogeneousComponent_eq_self ((isHomogeneous_X _ (1:Fin 2)).C_mul _)
  change diskFrequencyLinear e (-(uPoly*Au+vPoly*Cv)*C (constantBaseFrequencyOfScalar ((1+1:F)⁻¹))) = _
  rw [diskFrequencyLinear_mul,diskFrequencyLinear_const,mul_zero,zero_add,
    diskFrequencyBase_C,frequencyBase_ofScalar,map_neg,map_add,diskFrequencyLinear_mul,diskFrequencyLinear_mul]
  rw [show diskFrequencyLinear e uPoly = 0 from diskFrequencyLinear_X e 0,
    show diskFrequencyLinear e vPoly = 0 from diskFrequencyLinear_X e 1]
  simp only [zero_mul,add_zero,hDomU,hDomV]
  rw [show diskFrequencyBase uPoly = uPoly from diskFrequencyBase_X 0,
    show diskFrequencyBase vPoly = vPoly from diskFrequencyBase_X 1]
  rw [show 1+1 = (2 : F) by norm_num]
  by_cases h : e = 1
  · simp only [h,↓reduceIte,div_eq_mul_inv,map_pow,map_mul,map_neg]
    ring
  · simp only [h,↓reduceIte,mul_zero,map_zero,zero_mul,add_zero,neg_zero,sub_self]

theorem circularFrequencyQuadraticTangent_degree (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) : (circularFrequencyQuadraticTangent x y s k t).IsHomogeneous 2 := by
  change ((-(uPoly*homogeneousComponent 1 _+vPoly*homogeneousComponent 1 _))*C _).IsHomogeneous 2
  rw [mul_comm]
  exact (((isHomogeneous_X _ (0:Fin 2)).mul (homogeneousComponent_isHomogeneous _ _)).add
    ((isHomogeneous_X _ (1:Fin 2)).mul (homogeneousComponent_isHomogeneous _ _))).neg.C_mul _

theorem circularFrequency_single_order (s : F) (i : Fin 3)
    (p : DiskPolynomial (constantBaseFrequencies F)) (hp : p.IsHomogeneous 2) :
    (singleShapeTerm (AddMonoidAlgebra.map (constantBaseFrequencyAngle s)) i p).VanishesBelow 2 := by
  have h := vanishesBelow_of_homogeneous hp
  have hD : VanishesBelow 2 (AddMonoidAlgebra.map (constantBaseFrequencyAngle s) p) := by
    intro d hd
    simp only [AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply,h d hd,map_zero]
  intro j
  fin_cases i <;> fin_cases j <;> first | exact ⟨h,hD⟩ | exact ⟨VanishesBelow.zero _,VanishesBelow.zero _⟩

set_option maxHeartbeats 450000 in
/-- The coefficient of the quadratic normal correction at frequency degrees
at least two is determined by differentiating the longitudinal trace. -/
theorem circularFrequencyQuadraticNormal_trace (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) (e : ℤ) (he : 2 ≤ e) :
    diskFrequencyLinear e (circularFrequencyQuadraticNormal x y s k t) =
      C (if e = 2 then s^2*k*x.eta^2/2 else 0)*uPoly^2-
        C (if e = 2 then s^2*k*(x.eta⁻¹)^2/2 else 0)*vPoly^2 := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let q := principalEllipse x s k t
  let z := circularFrequencyQuadraticTangent x y s k t
  let D : DiskPolynomial (constantBaseFrequencies F) → DiskPolynomial (constantBaseFrequencies F) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let qZ := q+singleShapeTerm D 2 z
  let W : DiskPolynomial F := C s*diskFrequencyLinear (e-1) z
  have he_zero : e ≠ 0 := by omega
  have he_one : e ≠ 1 := by omega
  have hκ : frequencyLinear e κ = 0 := by simp [κ,frequencyLinear_input,he_zero]
  have hτ : frequencyLinear e τ = 0 := by simp [τ,frequencyLinear_input,he_zero]
  obtain ⟨hS,hV₀,hV₁,hV₂⟩ := principalEllipse_trace x s k t e (by omega)
  have hz : diskFrequencyLinear e z = 0 := by
    simpa [z,he_one] using circularFrequencyQuadraticTangent_trace x y s k t e (by omega)
  have hW : W.IsHomogeneous 2 := by
    have h := circularFrequencyQuadraticTangent_trace x y s k t (e-1) (by omega)
    change diskFrequencyLinear (e-1) z = _ at h
    rw [show W = C s*diskFrequencyLinear (e-1) z from rfl,h]
    exact (((isHomogeneous_X (R := F) (0 : Fin 2)).pow 2).C_mul _ |>.sub
      (((isHomogeneous_X (R := F) (1 : Fin 2)).pow 2).C_mul _)).C_mul _
  have hq (i : Fin 3) : diskFrequencyLinear e (qZ.shape i) = 0 := by
    change diskFrequencyLinear e (q.shape i+(singleShapeTerm D 2 z).shape i) = 0
    have h : diskFrequencyLinear e (q.shape i) = 0 := hS i
    rw [map_add,h,zero_add]
    fin_cases i
    · exact (diskFrequencyLinear e).map_zero
    · exact (diskFrequencyLinear e).map_zero
    · exact hz
  have hqZφ : qZ.toroidal = q.toroidal+(singleShapeTerm D 2 z).toroidal := rfl
  have hqD₀ : diskFrequencyLinear e (qZ.toroidal 0) = 0 := by
    rw [hqZφ,Pi.add_apply,show (singleShapeTerm D 2 z).toroidal 0 = 0 from rfl,add_zero]
    simpa [he_one] using hV₀
  have hqD₁ : diskFrequencyLinear e (qZ.toroidal 1) = 0 := by
    rw [hqZφ,Pi.add_apply,show (singleShapeTerm D 2 z).toroidal 1 = 0 from rfl,add_zero]
    simpa [he_one] using hV₁
  have hqD₂ : diskFrequencyLinear e (qZ.toroidal 2) = W := by
    rw [hqZφ,Pi.add_apply,show (singleShapeTerm D 2 z).toroidal 2 = D z from rfl]
    rw [map_add,show diskFrequencyLinear e (q.toroidal 2) = 0 from hV₂,zero_add]
    exact diskFrequencyLinear_angle z e s
  have hP : diskFrequencyLinear e P.pitch = 0 := by
    simpa only [P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id F)).pitch
  have hS₀ : diskFrequencyLinear e P.metric = 0 := by
    have h := congrArg CircularTargets.metric (circularTargets_map x y (RingHom.id F) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at h
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id F)).metric = P.metric at h
    rw [← h]
    exact diskScalar_zero_of_map e _
  let U := qZ.fieldLine 1 κ τ P.pitch
  have hU (i : Fin 3) : diskFrequencyLinear e (U i) = diskFrequencyLinear e (qZ.toroidal i) :=
    diskFrequencyLinear_fieldLine_of_zeroTrace _ _ _ _ _ hκ hτ hP hq i
  have hOrder : qZ.VanishesBelow 1 := by
    have hq0 : q.VanishesBelow 1 := leadingPlanarEllipse_order _ _ _ _ _ _
    exact hq0.add ((circularFrequency_single_order s 2 z (circularFrequencyQuadraticTangent_degree x y s k t)).mono (by decide))
  have hAxis : (diskFrequencyBase (U 2)).coeff 0 = 1 := by
    rw [coeff_diskFrequencyBase, qZ.fieldLine_coeff_axis hOrder 1 κ τ P.pitch 2]
    change frequencyBase ((C (1 : constantBaseFrequencies F) : DiskPolynomial _).coeff 0) = 1
    rw [coeff_C, if_pos rfl]
    exact (frequencyBaseHom (K := F)).map_one
  have hMetric : diskFrequencyLinear e (qZ.rawMetric 1 κ τ P.pitch P.metric) =
      diskFrequencyBase (U 2)*W+W*diskFrequencyBase (U 2) := by
    unfold DiskJetData.rawMetric
    rw [map_sub,hS₀,sub_zero]
    change diskFrequencyLinear e (U ⬝ᵥ U) = _
    simp only [dotProduct, map_sum, map_add (diskFrequencyLinear (K := F) e), diskFrequencyLinear_mul,
      Fin.sum_univ_three, hU, hqD₀,hqD₁,hqD₂,
      mul_zero, zero_mul, zero_add]
  have hHom : diskFrequencyLinear e (homogeneousComponent 2 (qZ.rawMetric 1 κ τ P.pitch P.metric)) = W+W := by
    rw [diskFrequencyLinear_component,hMetric,map_add,mul_comm W (diskFrequencyBase (U 2)),
      homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hW),hAxis,map_one,one_mul,
      homogeneousComponent_eq_self hW]
  let f := constantBaseFrequencyOfScalar (1/2:F)*κInv
  have hf : frequencyLinear e f = 0 := by
    simp [f,κInv,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input,he_zero]
  have hf₀ : frequencyBase f = 1/2 := by
    change frequencyBaseHom f = _
    rw [show f = constantBaseFrequencyOfScalar (1/2:F)*κInv from rfl,(frequencyBaseHom (K:=F)).map_mul]
    change frequencyBase (constantBaseFrequencyOfScalar (1/2:F))*frequencyBase κInv = _
    simp [κInv,frequencyBase_ofScalar,frequencyBase_input]
  change diskFrequencyLinear e (homogeneousComponent 2 (qZ.rawMetric 1 κ τ P.pitch P.metric)*C f) = _
  rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hf,hf₀,map_zero,mul_zero,zero_add,hHom]
  rw [show W = C s*diskFrequencyLinear (e-1) z from rfl]
  have hZ := circularFrequencyQuadraticTangent_trace x y s k t (e-1) (by omega)
  change diskFrequencyLinear (e-1) z = _ at hZ
  rw [hZ]
  by_cases he' : e = 2
  · have he'' : e-1 = 1 := by omega
    simp only [he',he'',if_true]
    by_cases htwo : (2 : F) = 0
    · simp [htwo]
    · have hh : (C (1/2:F)*2 : DiskPolynomial F) = 1 := by
        rw [← map_ofNat C 2,← map_mul,div_mul_cancel₀ _ htwo,map_one]
      let B : DiskPolynomial F := C s*(C (s*k*x.eta^2/2)*uPoly^2-C (s*k*(x.eta⁻¹)^2/2)*vPoly^2)
      calc
        (B+B)*C (1/2:F) = (C (1/2:F)*2)*B := by ring
        _ = B := by rw [hh,one_mul]
        _ = _ := by simp only [B,map_mul,map_pow,div_eq_mul_inv]; ring
  · have he'' : e-1 ≠ 1 := by omega
    simp [he',he'']

theorem circularFrequencyQuadraticNormal_degree (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) : (circularFrequencyQuadraticNormal x y s k t).IsHomogeneous 2 := by
  change (homogeneousComponent 2 _*C _).IsHomogeneous 2
  rw [mul_comm]
  exact (homogeneousComponent_isHomogeneous _ _).C_mul _

theorem circularFrequency_singleOrderTrace (s : F) (e : ℤ) (i : Fin 3)
    (p : DiskPolynomial (constantBaseFrequencies F)) (hp : p.IsHomogeneous 2) (j : Fin 3) :
    let r := singleShapeTerm (AddMonoidAlgebra.map (constantBaseFrequencyAngle s)) i p
    VanishesBelow 2 (diskFrequencyLinear e (r.shape j)) ∧ VanishesBelow 2 (diskFrequencyLinear e (r.toroidal j)) := by
  intro r
  have h : VanishesBelow 2 (diskFrequencyLinear e p) :=
    vanishesBelow_of_homogeneous (diskFrequencyLinear_homogeneous hp e)
  have hD : VanishesBelow 2 (diskFrequencyLinear e (AddMonoidAlgebra.map (constantBaseFrequencyAngle s) p)) := by
    rw [diskFrequencyLinear_angle]
    exact (vanishesBelow_of_homogeneous (diskFrequencyLinear_homogeneous hp (e-1))).mul_left (C s)
  have hZ : VanishesBelow 2 (diskFrequencyLinear e (0 : DiskPolynomial (constantBaseFrequencies F))) := by
    rw [map_zero]
    exact VanishesBelow.zero _
  fin_cases i <;> fin_cases j <;> first | exact ⟨h,hD⟩ | exact ⟨hZ,hZ⟩

private theorem circularPrimitive_u (a : F) :
    primitiveVWith (fun j : ℕ => (((j : F)+1)⁻¹)) (C a*uPoly) = C a*uPoly*vPoly := by
  classical
  rw [uPoly,C_mul_X_eq_monomial,vPoly,X,monomial_mul_monomial,mul_one,primitiveVWith,support_monomial]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha,coeff_monomial]

set_option maxHeartbeats 750000 in
/-- The degree-two frequency part of the cubic input's quadratic binormal
particular correction is fixed by the same projected Jacobian and primitive. -/
theorem circularFrequencyQuadraticBinormal_trace (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) (e : ℤ) (he : 2 ≤ e) (ha : x.eta ≠ 0) (h2 : (2 : F) ≠ 0) :
    diskFrequencyLinear e (circularFrequencyQuadraticBinormal x y s k t) =
      C (if e = 2 then -s^2*k else 0)*uPoly*vPoly := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let q := principalEllipse x s k t
  let z := circularFrequencyQuadraticTangent x y s k t
  let u := circularFrequencyQuadraticNormal x y s k t
  let D : DiskPolynomial (constantBaseFrequencies F) → DiskPolynomial (constantBaseFrequencies F) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let rz := singleShapeTerm D 2 z
  let ru := singleShapeTerm D 0 u
  let qZ := q+rz
  let qX := qZ+ru
  let X := diskFrequencyLinear e u
  let b := x.eta⁻¹
  let c := κ*constantBaseFrequencyOfScalar b
  have he_zero : e ≠ 0 := by omega
  have he_one : e ≠ 1 := by omega
  have hκ : frequencyLinear e κ = 0 := by simp [κ,frequencyLinear_input,he_zero]
  have hτ : frequencyLinear e τ = 0 := by simp [τ,frequencyLinear_input,he_zero]
  have hL : frequencyLinear e (1 : constantBaseFrequencies F) = 0 := LinearDegreeLE.one (e-1) e (by omega)
  have hc : frequencyLinear e c = 0 := by simp [c,frequencyLinear_mul,hκ,frequencyLinear_ofScalar]
  have hc₀ : frequencyBase c = b := by
    change frequencyBaseHom c = _
    rw [show c = κ*constantBaseFrequencyOfScalar b from rfl,(frequencyBaseHom (K:=F)).map_mul]
    change frequencyBase κ*frequencyBase (constantBaseFrequencyOfScalar b) = _
    simp [κ,frequencyBase_input,frequencyBase_ofScalar]
  have hZdeg := circularFrequencyQuadraticTangent_degree x y s k t
  have hUdeg := circularFrequencyQuadraticNormal_degree x y s k t
  have hXord : VanishesBelow 2 X := vanishesBelow_of_homogeneous (diskFrequencyLinear_homogeneous hUdeg e)
  have hZlin : diskFrequencyLinear e z = 0 := by
    simpa [z,he_one] using circularFrequencyQuadraticTangent_trace x y s k t e (by omega)
  obtain ⟨hS,hD₀,hD₁,hD₂⟩ := principalEllipse_trace x s k t e (by omega)
  have hqS (i : Fin 3) : diskFrequencyLinear e (q.shape i) = 0 := hS i
  have hqD (i : Fin 3) : diskFrequencyLinear e (q.toroidal i) = 0 := by
    fin_cases i
    · simpa [he_one] using hD₀
    · simpa [he_one] using hD₁
    · exact hD₂
  have hxShape : qX.shape = q.shape+rz.shape+ru.shape := rfl
  have hxToroid : qX.toroidal = q.toroidal+rz.toroidal+ru.toroidal := rfl
  have hXshape (i : Fin 3) : VanishesBelow 2 (diskFrequencyLinear e (qX.shape i)) := by
    rw [hxShape,Pi.add_apply,Pi.add_apply,map_add (diskFrequencyLinear (K:=F) e),
      map_add (diskFrequencyLinear (K:=F) e),hqS,zero_add]
    exact (circularFrequency_singleOrderTrace s e 2 z hZdeg i).1.add
      (circularFrequency_singleOrderTrace s e 0 u hUdeg i).1
  have hXtoroid (i : Fin 3) : VanishesBelow 2 (diskFrequencyLinear e (qX.toroidal i)) := by
    rw [hxToroid,Pi.add_apply,Pi.add_apply,map_add (diskFrequencyLinear (K:=F) e),
      map_add (diskFrequencyLinear (K:=F) e),hqD,zero_add]
    exact (circularFrequency_singleOrderTrace s e 2 z hZdeg i).2.add
      (circularFrequency_singleOrderTrace s e 0 u hUdeg i).2
  have hNorm : diskFrequencyLinear e (qX.shape 0) = X := by
    rw [hxShape,Pi.add_apply,Pi.add_apply,show rz.shape 0 = 0 from rfl,show ru.shape 0 = u from rfl,add_zero,
      map_add (diskFrequencyLinear (K:=F) e),hqS,zero_add]
  have hBin : diskFrequencyLinear e (qX.shape 1) = 0 := by
    rw [hxShape,Pi.add_apply,Pi.add_apply,show rz.shape 1 = 0 from rfl,show ru.shape 1 = 0 from rfl,add_zero,add_zero,hqS]
  have hTan : diskFrequencyLinear e (qX.shape 2) = 0 := by
    rw [hxShape,Pi.add_apply,Pi.add_apply,show rz.shape 2 = z from rfl,show ru.shape 2 = 0 from rfl,add_zero,
      map_add (diskFrequencyLinear (K:=F) e),hqS,hZlin,add_zero]
  have hOrdZ : rz.VanishesBelow 2 := circularFrequency_single_order s 2 z hZdeg
  have hOrdU : ru.VanishesBelow 2 := circularFrequency_single_order s 0 u hUdeg
  have hOrd : qX.VanishesBelow 1 := by
    have hq₁ : q.VanishesBelow 1 := leadingPlanarEllipse_order _ _ _ _ _ _
    exact (hq₁.add (hOrdZ.mono (by decide))).add (hOrdU.mono (by decide))
  have hBasePartial (j : Fin 2) : (diskFrequencyBase (qX.partial j 1)).coeff 0 =
      (pderiv j (C b*vPoly)).coeff 0 := by
    rw [coeff_diskFrequencyBase,show qX = qZ+ru from rfl,DiskJetData.partial_axis_add hOrdU,
      show qZ = q+rz from rfl,DiskJetData.partial_axis_add hOrdZ,← coeff_diskFrequencyBase]
    change (diskFrequencyBase (pderiv j (q.shape 1))).coeff 0 = _
    rw [diskFrequencyBase_pderiv,show diskFrequencyBase (q.shape 1) = C b*vPoly from (principalEllipse_base x s k t).2.1]
  have hBaseU : (diskFrequencyBase (qX.partial 0 1)).coeff 0 = 0 := by
    rw [hBasePartial]
    simp [vPoly,pderiv_X]
  have hBaseV : (diskFrequencyBase (qX.partial 1 1)).coeff 0 = b := by
    rw [hBasePartial]
    simp [vPoly,pderiv_X]
  have hTangentAxis (i : Fin 3) : (qX.toroidalTangent 1 κ τ i).coeff 0 =
      ((![0,0,C 1] : ShapeVector (constantBaseFrequencies F)) i).coeff 0 := by
    have h0 := hOrd.toroidalChange 1 κ τ i 0 (by simp)
    unfold DiskJetData.toroidalTangent
    rw [Pi.add_apply,MvPolynomial.coeff_add,h0,add_zero]
  have hBaseΦ₁ : (diskFrequencyBase (qX.toroidalTangent 1 κ τ 1)).coeff 0 = 0 := by
    rw [coeff_diskFrequencyBase,hTangentAxis]
    exact (frequencyBaseHom (K:=F)).map_zero
  have hBaseΦ₂ : (diskFrequencyBase (qX.toroidalTangent 1 κ τ 2)).coeff 0 = 1 := by
    rw [coeff_diskFrequencyBase,hTangentAxis]
    change frequencyBase ((C (1 : constantBaseFrequencies F) : DiskPolynomial _).coeff 0) = 1
    rw [coeff_C,if_pos rfl]
    exact (frequencyBaseHom (K:=F)).map_one
  have hj := diskFrequencyLinear_jacobian_normal e qX 1 κ τ P.jacobian X hXord hNorm hBin hTan
    (diskFrequencyLinear_toroidalTangent_order e qX 1 κ τ hL hκ hτ hXshape hXtoroid) hBaseU b hBaseV hBaseΦ₁ hBaseΦ₂
  have hJP : diskFrequencyLinear e P.jacobian = 0 := by
    have h := congrArg CircularTargets.jacobian (circularTargets_map x y (RingHom.id F) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at h
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id F)).jacobian = P.jacobian at h
    rw [← h]
    exact diskScalar_zero_of_map e _
  have hXhom : X.IsHomogeneous 2 := diskFrequencyLinear_homogeneous hUdeg _
  have hder : (pderiv 0 X).IsHomogeneous 1 := by
    have he' : homogeneousComponent 1 (pderiv 0 X) = pderiv 0 X := by
      rw [homogeneousComponent_pderiv,homogeneousComponent_eq_self hXhom]
    rw [← he']
    exact homogeneousComponent_isHomogeneous _ _
  rw [hJP,map_zero,sub_zero,homogeneousComponent_eq_self hder] at hj
  let p := -homogeneousComponent 1 (qX.rawJacobian 1 κ τ P.jacobian)*C c
  have hp : diskFrequencyLinear e p = -(C b*pderiv 0 X)*C b := by
    change diskFrequencyLinear e (-homogeneousComponent 1 (qX.rawJacobian 1 κ τ P.jacobian)*C c) = _
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,hc,map_zero,mul_zero,zero_add,map_neg,hj,diskFrequencyBase_C,hc₀]
  change diskFrequencyLinear e (primitiveVWith (constantBaseFrequencyOfScalar ∘ fun j : ℕ => (((j:F)+1)⁻¹)) p+
    monomial (Finsupp.single 0 2) 0) = _
  rw [monomial_zero,add_zero,diskFrequencyLinear_primitive,hp]
  have hx := circularFrequencyQuadraticNormal_trace x y s k t e he
  change X = _ at hx
  rw [hx]
  by_cases he' : e = 2
  · simp only [he',if_true]
    have h : -(C b*pderiv 0 (C (s^2*k*x.eta^2/2)*uPoly^2-C (s^2*k*b^2/2)*vPoly^2))*C b =
        (C (-s^2*k)*uPoly : DiskPolynomial F) := by
      have ha' : b^2*x.eta^2 = 1 := by dsimp only [b]; field_simp [ha]
      simp only [pderiv_X,uPoly,vPoly,map_sub,map_mul,map_neg,map_pow,pderiv_mul,pderiv_pow,pderiv_C,
        Pi.single_apply,ite_true,if_neg (show (0 : Fin 2) ≠ 1 by decide),
        if_neg (show (1 : Fin 2) ≠ 0 by decide),zero_mul,zero_add,mul_zero,add_zero,one_mul,mul_one,sub_zero]
      have hs : 2*(s^2*k*x.eta^2/2)*b^2 = s^2*k := by
        calc
          _ = s^2*k*(b^2*x.eta^2) := by field_simp [h2]
          _ = _ := by rw [ha',mul_one]
      have H := congrArg (C (σ := Fin 2)) hs
      simp only [map_mul,map_pow,map_ofNat] at H
      linear_combination -uPoly*H
    rw [h]
    exact circularPrimitive_u _
  · simp [he',primitiveVWith]

theorem circularFrequencyQuadraticBinormal_degree (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) : (circularFrequencyQuadraticBinormal x y s k t).IsHomogeneous 2 := by
  change (primitiveVWith (K := constantBaseFrequencies F) _ (-homogeneousComponent 1 _*C _)+
    monomial (Finsupp.single 0 2) 0).IsHomogeneous 2
  rw [monomial_zero,add_zero]
  apply primitiveVWith_homogeneous
  rw [mul_comm]
  exact (homogeneousComponent_isHomogeneous _ _).neg.C_mul _

def circularFrequencyQuadraticParticular (x : CircularParameters F) (y : CircularCompletion F) (s k t : F) :
    DiskJetData (constantBaseFrequencies F) :=
  let A := AddMonoidAlgebra.map (constantBaseFrequencyAngle s) (M := Fin 2 →₀ ℕ)
  let T := circularFrequencyQuadraticTriangle x y s k t
  ((principalEllipse x s k t+singleShapeTerm A 2 T.1)+singleShapeTerm A 0 T.2.1)+singleShapeTerm A 1 T.2.2

theorem circularFrequencyQuadraticParticular_eq (x : CircularParameters F) (y : CircularCompletion F) (s k t : F) :
    circularFrequencyQuadraticParticular x y s k t = circularParticularStep 1 constantBaseFrequencyOfScalar
      (principalEllipse x s k t) (AddMonoidAlgebra.map (constantBaseFrequencyAngle s))
      (baseFrequencyInput 1 k 0 (by decide)) (baseFrequencyInput 0 t 0 (by decide))
      (baseFrequencyInput 1 (-k) 0 (by decide))
      (baseFrequencyInput 1 k 0 (by decide)*constantBaseFrequencyOfScalar x.eta⁻¹)
      (circularTargets x y constantBaseFrequencyOfScalar) := by
  simp only [circularFrequencyQuadraticParticular,circularFrequencyQuadraticTriangle,circularParticularStep,Nat.cast_one]

set_option maxHeartbeats 650000 in
/-- The frequency-degree three candidate in the first raw curl cancels. There
are no higher terms. This is the uncorrected curl, before solving the free
quadratic binormal coefficient. -/
theorem circularFrequencyQuadraticRawCurl_trace_high (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) (e : ℤ) (he : 3 ≤ e) (ha : x.eta ≠ 0) (h2 : (2 : F) ≠ 0) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let q := circularFrequencyQuadraticParticular x y s k t
    diskFrequencyLinear e (q.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV) = 0 := by
  intro P κ τ q
  let q₁ := principalEllipse x s k t
  let z := circularFrequencyQuadraticTangent x y s k t
  let X := circularFrequencyQuadraticNormal x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let A := AddMonoidAlgebra.map (constantBaseFrequencyAngle s) (M := Fin 2 →₀ ℕ)
  let rz := singleShapeTerm A 2 z
  let rx := singleShapeTerm A 0 X
  let ry := singleShapeTerm A 1 Y
  let qZ := q₁+rz
  let qX := qZ+rx
  have hQ : q = qX+ry := rfl
  have he0 : e ≠ 0 := by omega
  have he1 : e ≠ 1 := by omega
  have he2 : e ≠ 2 := by omega
  have he1' : e-1 ≠ 1 := by omega
  have hκ : frequencyLinear e κ = 0 := by simp [κ,frequencyLinear_input,he0]
  have hτ : frequencyLinear e τ = 0 := by simp [τ,frequencyLinear_input,he0]
  obtain ⟨hS,hφx,hφy,hφz⟩ := principalEllipse_trace x s k t e (by omega)
  have hφ (i : Fin 3) : diskFrequencyLinear e (q₁.toroidal i) = 0 := by
    fin_cases i
    · simpa [he1] using hφx
    · simpa [he1] using hφy
    · exact hφz
  have hz : diskFrequencyLinear e z = 0 := by
    simpa [z,he1] using circularFrequencyQuadraticTangent_trace x y s k t e (by omega)
  have hx : diskFrequencyLinear e X = 0 := by
    simpa [X,he2] using circularFrequencyQuadraticNormal_trace x y s k t e (by omega)
  have hy : diskFrequencyLinear e Y = 0 := by
    simpa [Y,he2] using circularFrequencyQuadraticBinormal_trace x y s k t e (by omega) ha h2
  have hz' : diskFrequencyLinear (e-1) z = 0 := by
    simpa [z,he1'] using circularFrequencyQuadraticTangent_trace x y s k t (e-1) (by omega)
  have hx' := circularFrequencyQuadraticNormal_trace x y s k t (e-1) (by omega)
  have hy' := circularFrequencyQuadraticBinormal_trace x y s k t (e-1) (by omega) ha h2
  change diskFrequencyLinear (e-1) X = _ at hx'
  change diskFrequencyLinear (e-1) Y = _ at hy'
  have hshape : q.shape = q₁.shape+rz.shape+rx.shape+ry.shape := rfl
  have htor : q.toroidal = q₁.toroidal+rz.toroidal+rx.toroidal+ry.toroidal := rfl
  have hq (i : Fin 3) : diskFrequencyLinear e (q.shape i) = 0 := by
    rw [hshape, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    simp only [map_add (diskFrequencyLinear (K:=F) e),show diskFrequencyLinear e (q₁.shape i) = 0 from hS i,zero_add]
    fin_cases i
    · change diskFrequencyLinear e 0+diskFrequencyLinear e X+diskFrequencyLinear e 0 = 0
      rw [hx,map_zero,add_zero,add_zero]
    · change diskFrequencyLinear e 0+diskFrequencyLinear e 0+diskFrequencyLinear e Y = 0
      rw [hy,map_zero,add_zero,add_zero]
    · change diskFrequencyLinear e z+diskFrequencyLinear e 0+diskFrequencyLinear e 0 = 0
      rw [hz,map_zero,add_zero,add_zero]
  have hDshape (i : Fin 3) :
      diskFrequencyLinear e (q.toroidal i) = ![C s*diskFrequencyLinear (e-1) X,C s*diskFrequencyLinear (e-1) Y,0] i := by
    rw [htor, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    simp only [map_add (diskFrequencyLinear (K:=F) e),hφ i,zero_add]
    fin_cases i
    · change diskFrequencyLinear e 0+diskFrequencyLinear e (A X)+diskFrequencyLinear e 0 = _
      rw [map_zero,zero_add,add_zero,diskFrequencyLinear_angle]
      rfl
    · change diskFrequencyLinear e 0+diskFrequencyLinear e 0+diskFrequencyLinear e (A Y) = _
      rw [map_zero,zero_add,zero_add,diskFrequencyLinear_angle]
      rfl
    · change diskFrequencyLinear e (A z)+diskFrequencyLinear e 0+diskFrequencyLinear e 0 = 0
      rw [map_zero,add_zero,add_zero,diskFrequencyLinear_angle,hz',mul_zero]
  have hzdeg := circularFrequencyQuadraticTangent_degree x y s k t
  have hxdeg := circularFrequencyQuadraticNormal_degree x y s k t
  have hydeg := circularFrequencyQuadraticBinormal_degree x y s k t
  have hD (i : Fin 3) : (diskFrequencyLinear e (q.toroidal i)).IsHomogeneous 2 := by
    rw [hDshape]
    fin_cases i
    · exact (diskFrequencyLinear_homogeneous hxdeg _).C_mul _
    · exact (diskFrequencyLinear_homogeneous hydeg _).C_mul _
    · exact isHomogeneous_zero _ _ _
  have hP : diskFrequencyLinear e P.pitch = 0 := by
    simpa only [P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id F)).pitch
  have hU : diskFrequencyLinear e P.covariantU = 0 := by
    simpa only [P,RingHom.comp_id,circularTargets_map_covariantU] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id F)).covariantU
  have hV : diskFrequencyLinear e P.covariantV = 0 := by
    simpa only [P,RingHom.comp_id,circularTargets_map_covariantV] using
      diskScalar_zero_of_map e (circularTargets x y (RingHom.id F)).covariantV
  have hrz := circularFrequency_single_order s 2 z hzdeg
  have hrx := circularFrequency_single_order s 0 X hxdeg
  have hry := circularFrequency_single_order s 1 Y hydeg
  have hAxis (j : Fin 2) (i : Fin 3) : (diskFrequencyBase (q.partial j i)).coeff 0 =
      (pderiv j (diskFrequencyBase (q₁.shape i))).coeff 0 := by
    rw [coeff_diskFrequencyBase,hQ,DiskJetData.partial_axis_add hry,
      show qX = qZ+rx from rfl, DiskJetData.partial_axis_add hrx,
      show qZ = q₁+rz from rfl, DiskJetData.partial_axis_add hrz,← coeff_diskFrequencyBase]
    exact congrArg (fun p : DiskPolynomial F => p.coeff 0) (diskFrequencyBase_pderiv (q₁.shape i) j)
  obtain ⟨hQx,hQy,hQz⟩ := principalEllipse_base x s k t
  change diskFrequencyBase (q₁.shape 0) = _ at hQx
  change diskFrequencyBase (q₁.shape 1) = _ at hQy
  change diskFrequencyBase (q₁.shape 2) = _ at hQz
  rw [DiskJetData.curlRow,transverseCurl,map_sub (diskFrequencyLinear (K:=F) e),diskFrequencyLinear_pderiv,
    diskFrequencyLinear_pderiv,diskFrequencyLinear_rawCovariant_component_of_zeroTrace e 2 q κ τ _ _ hκ hτ hP hV hq hD,
    diskFrequencyLinear_rawCovariant_component_of_zeroTrace e 2 q κ τ _ _ hκ hτ hP hU hq hD]
  simp only [Fin.sum_univ_three,hAxis,hQx,hQy,hQz,hDshape, Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,vecHead,vecTail,Function.comp_apply]
  have hu0 : pderiv 0 (C x.eta*uPoly : DiskPolynomial F) = C x.eta := by simp [uPoly,pderiv_X]
  have hu1 : pderiv 1 (C x.eta*uPoly : DiskPolynomial F) = 0 := by simp [uPoly,pderiv_X]
  have hv0 : pderiv 0 (C x.eta⁻¹*vPoly : DiskPolynomial F) = 0 := by simp [vPoly,pderiv_X]
  have hv1 : pderiv 1 (C x.eta⁻¹*vPoly : DiskPolynomial F) = C x.eta⁻¹ := by simp [vPoly,pderiv_X]
  simp only [hu0,hu1,hv0,hv1,coeff_C,map_zero,if_true,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
    zero_mul,mul_zero,zero_add,add_zero,hx',hy']
  by_cases he' : e-1 = 2
  · simp only [he',if_true,pderiv_X,pderiv_pow,pderiv_C,pderiv_mul,map_sub,map_pow,map_neg,map_mul,uPoly,vPoly,
      Pi.single_apply,if_pos rfl,if_neg (show (0 : Fin 2) ≠ 1 by decide),
      if_neg (show (1 : Fin 2) ≠ 0 by decide),zero_mul,zero_add,mul_zero,add_zero,one_mul,mul_one,sub_zero]
    have h : x.eta*(s^2*k*(x.eta⁻¹)^2/2)*2 = x.eta⁻¹*(s^2*k) := by field_simp [ha,h2]
    have H := congrArg (C (σ := Fin 2)) h
    simp only [map_mul,map_pow,map_ofNat] at H
    linear_combination C s*vPoly*H
  · simp [he']

/-- Each coefficient of the quadratic uncorrected curl has support contained
in the interval from frequency exponent `-1` through `2`. -/
theorem circularFrequencyQuadraticRawCurl_range (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) (ha : x.eta ≠ 0) (h2 : (2 : F) ≠ 0) (i j : ℕ) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let q := circularFrequencyQuadraticParticular x y s k t
    LaurentRange (-1) 2 (transverseCoefficient (q.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV) i j).1.1.snd := by
  intro P κ τ q
  apply LinearDegreeLE.range
  intro e he
  have hm : diskFrequencyLinear e (q.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV) = 0 :=
    circularFrequencyQuadraticRawCurl_trace_high x y s k t e (by omega) ha h2
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 i+Finsupp.single 1 j
  have hz := congrArg (fun p : DiskPolynomial F => p.coeff d) hm
  change frequencyLinear e ((q.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV).coeff d) = 0
  rwa [coeff_diskFrequencyLinear,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hz

end Circular

end

end GarrenBoozer.Generic
