import GarrenBoozer.Generic.FiniteModeSupport
import GarrenBoozer.Generic.LinearCoefficientSpecialization
import GarrenBoozer.Generic.CircularShapeRecovery
import GarrenBoozer.NearAxis.StaticShapeLayers
import GarrenBoozer.NearAxis.LeadingEllipse

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial AddCircle

noncomputable section

private def firstVariationAngle {E : Type*} [AddCommGroup E] [Module ℂ E] (d : ℂ) :
    TrivSqZeroExt ℂ E →+ TrivSqZeroExt ℂ E where
  toFun z := ⟨0,d • z.snd⟩
  map_zero' := TrivSqZeroExt.ext rfl (smul_zero d)
  map_add' z p := TrivSqZeroExt.ext (zero_add _).symm (smul_add d z.snd p.snd)

private def firstVariationTilt {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x : CircularParameters ℝ) (d : ℂ) (k t : E) : E :=
  -d⁻¹ • ((2*(x.w : ℂ)*(1-(x.eta : ℂ)^4)) • k+(2*(x.eta : ℂ)^2) • t)

private def firstVariationEvaluator {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℂᵐᵒᵖ E] [IsCentralScalar ℂ E]
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (d : ℂ) (k t : E) (j : Fin 3) :
    TrivSqZeroExt ℂ E :=
  let D := firstVariationAngle (E := E) d
  circularCompatibilityRows x y ((TrivSqZeroExt.inlHom ℂ E).comp Complex.ofRealHom) D
    (AddMonoidAlgebra.map D) ⟨1,k⟩ ⟨0,t⟩ ⟨1,-k⟩ ⟨0,firstVariationTilt x d k t⟩ j

set_option backward.isDefEq.respectTransparency false in
private theorem firstVariationEvaluator_natural {E M : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℂᵐᵒᵖ E] [IsCentralScalar ℂ E]
    [AddCommGroup M] [Module ℂ M] [Module ℂᵐᵒᵖ M] [IsCentralScalar ℂ M]
    (f : E →ₗ[ℂ] M) (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (d : ℂ)
    (k t : E) (j : Fin 3) :
    f (firstVariationEvaluator x y d k t j).snd =
      (firstVariationEvaluator x y d (f k) (f t) j).snd := by
  let f' := (TrivSqZeroExt.map f).toRingHom
  let D := firstVariationAngle (E := E) d
  let D' := firstVariationAngle (E := M) d
  have hF (z : TrivSqZeroExt ℂ E) : f' z = ⟨z.fst,f z.snd⟩ :=
    TrivSqZeroExt.ext (TrivSqZeroExt.fst_map f z) (TrivSqZeroExt.snd_map f z)
  have hD (z : TrivSqZeroExt ℂ E) : f' (D z) = D' (f' z) := by
    rw [hF (D z),hF z]
    apply TrivSqZeroExt.ext
    · rfl
    · change f (d • z.snd) = d • f z.snd
      exact f.map_smul d z.snd
  have hDisk (p : DiskPolynomial (TrivSqZeroExt ℂ E)) :
      MvPolynomial.map f' (AddMonoidAlgebra.map D p) =
        AddMonoidAlgebra.map D' (MvPolynomial.map f' p) := by
    ext1 a
    simpa only [MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply] using hD (p.coeff a)
  have hC : f'.comp ((TrivSqZeroExt.inlHom ℂ E).comp Complex.ofRealHom) =
      (TrivSqZeroExt.inlHom ℂ M).comp Complex.ofRealHom := by
    apply RingHom.ext
    intro c
    exact TrivSqZeroExt.map_inl f (Complex.ofRealHom c)
  have h := circularCompatibilityRows_map f' x y ((TrivSqZeroExt.inlHom ℂ E).comp Complex.ofRealHom)
    D D' (AddMonoidAlgebra.map D) (AddMonoidAlgebra.map D') hD hDisk
    ⟨1,k⟩ ⟨0,t⟩ ⟨1,-k⟩ ⟨0,firstVariationTilt x d k t⟩ j
  rw [hC] at h
  have hk : f' ⟨1,k⟩ = ⟨1,f k⟩ := hF ⟨1,k⟩
  have ht : f' ⟨0,t⟩ = ⟨0,f t⟩ := hF ⟨0,t⟩
  have hi : f' ⟨1,-k⟩ = ⟨1,-f k⟩ := by rw [hF]; exact TrivSqZeroExt.ext rfl (f.map_neg k)
  have hσ : f' ⟨0,firstVariationTilt x d k t⟩ = ⟨0,firstVariationTilt x d (f k) (f t)⟩ := by
    rw [hF]
    apply TrivSqZeroExt.ext
    · rfl
    · change f (firstVariationTilt x d k t) = _
      simp only [firstVariationTilt,map_smul,map_add,TrivSqZeroExt.snd_mk]
  rw [hk,ht,hi,hσ] at h
  simpa only [firstVariationEvaluator,hF,TrivSqZeroExt.snd_mk] using congrArg TrivSqZeroExt.snd h

private theorem coefficientAngle_eq (d : ℂ) :
    firstVariationAngle (E := ℂ) d = linearCoefficientAngle d := by
  apply AddMonoidHom.ext
  intro z
  exact TrivSqZeroExt.ext rfl (smul_eq_mul d z.snd)

set_option backward.isDefEq.respectTransparency false in
private theorem firstVariationEvaluator_real (x : CircularParameters ℝ) (y : CircularCompletion ℝ)
    (d : ℂˣ) (k t : ℝ) (j : Fin 3) :
    (firstVariationEvaluator x y d.val (k : ℂ) (t : ℂ) j).snd =
      LaurentPolynomial.eval₂ Complex.ofRealHom d (circularLinearFrequencyRows x y 1 k t j) := by
  rw [circularLinearFrequencyRows_eval₂_coefficients]
  unfold firstVariationEvaluator circularLinearCoefficientRows
  simp only [coefficientAngle_eq,DiskCoefficientEvaluation.rows_eq,map_one,one_mul,map_neg]
  have hσ : firstVariationTilt x d.val (k : ℂ) (t : ℂ) =
      Complex.ofRealHom (-(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/1)*d⁻¹.val := by
    change firstVariationTilt x d.val (k : ℂ) (t : ℂ) =
      ((-(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/1 : ℝ) : ℂ)*d⁻¹.val
    push_cast
    simp only [firstVariationTilt,smul_eq_mul,div_one]
    ring
  rw [hσ]
  rfl

/-- The linearized circular compatibility evaluator at a nonzero
physical frequency is the sum of the two Laurent response columns.
The complex Fourier amplitudes can be independent and unnormalized. -/
theorem circularCompatibilityRows_firstCoefficient
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (d : ℂˣ)
    (k t : ℂ) (j : Fin 3) :
    let D := linearCoefficientAngle d.val
    let σ := -(2*(x.w : ℂ)*(1-(x.eta : ℂ)^4)*k+2*(x.eta : ℂ)^2*t)/d.val
    (circularCompatibilityRows x y ((TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom) D
      (AddMonoidAlgebra.map D) ⟨1,k⟩ ⟨0,t⟩ ⟨1,-k⟩ ⟨0,σ⟩ j).snd =
      circularModeCurvatureColumn x y Complex.ofRealHom d 1 j*k +
        circularModeTorsionColumn x y Complex.ofRealHom d 1 j*t := by
  intro D σ
  let z : TrivSqZeroExt ℂ (ℂ × ℂ) := firstVariationEvaluator x y d.val (1,0) (0,1) j
  let p := LinearMap.fst ℂ ℂ ℂ
  let q := LinearMap.snd ℂ ℂ ℂ
  have hP : p z.snd = circularModeCurvatureColumn x y Complex.ofRealHom d 1 j := by
    change p (firstVariationEvaluator x y d.val ((1,0) : ℂ × ℂ) (0,1) j).snd = _
    rw [firstVariationEvaluator_natural p]
    simpa only [p,LinearMap.fst_apply,Complex.ofReal_one,Complex.ofReal_zero,circularModeCurvatureColumn] using
      firstVariationEvaluator_real x y d 1 0 j
  have hQ : q z.snd = circularModeTorsionColumn x y Complex.ofRealHom d 1 j := by
    change q (firstVariationEvaluator x y d.val ((1,0) : ℂ × ℂ) (0,1) j).snd = _
    rw [firstVariationEvaluator_natural q]
    simpa only [q,LinearMap.snd_apply,Complex.ofReal_one,Complex.ofReal_zero,circularModeTorsionColumn] using
      firstVariationEvaluator_real x y d 0 1 j
  let f := k • p+t • q
  have hfk : f (1,0) = k := by simp [f,p,q]
  have hft : f (0,1) = t := by simp [f,p,q]
  have he := firstVariationEvaluator_natural f x y d.val ((1,0) : ℂ × ℂ) (0,1) j
  rw [hfk,hft] at he
  change k*(p z.snd)+t*(q z.snd) = _ at he
  rw [hP,hQ] at he
  have hσ : firstVariationTilt x d.val k t = σ := by
    simp only [firstVariationTilt,σ,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [firstVariationEvaluator,coefficientAngle_eq,hσ] at he
  rw [mul_comm k _,mul_comm t _] at he
  exact he.symm

/-- Eliminating the tilt of the actual projected first variation gives
the first-mode rows used in the finite-support and quotient norm criteria. -/
theorem circularFirstModeRows_of_projectedCompatibility
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular)
    (m : ℤ) (hm : m ≠ 0) (k t σ : ℂ)
    (hRic : (riccatiModeResidual ((m : ℂ)*Complex.I) (x.eta : ℂ) (x.w : ℂ)
      (x.currentTwo : ℂ) k 0 t 0 σ 0).coeff 1 = 0)
    (hRows : ∀ j,
      let D := linearCoefficientAngle ((m : ℂ)*Complex.I)
      (circularCompatibilityRows x y ((TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom) D
        (AddMonoidAlgebra.map D) ⟨1,k⟩ ⟨0,t⟩ ⟨1,-k⟩ ⟨0,σ⟩ j).snd = 0) :
    CircularFirstModeRows x y m hm k t := by
  let d := (m : ℂ)*Complex.I
  have hd : d ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
  let u := Units.mk0 d hd
  have hBase : (x.w : ℂ)*(1+(x.eta : ℂ)^4) = 2*(x.eta : ℂ)^2*(x.currentTwo : ℂ) := by
    exact_mod_cast circularParameters_riccati x hx
  have hLinear := hRic
  change (riccatiModeResidual d (x.eta : ℂ) (x.w : ℂ) (x.currentTwo : ℂ) k 0 t 0 σ 0).coeff 1 = 0
    at hLinear
  rw [riccatiMode_linear d (x.eta : ℂ) (x.w : ℂ) (x.currentTwo : ℂ) k 0 t 0 σ 0 hBase] at hLinear
  have hσ : σ = -(2*(x.w : ℂ)*(1-(x.eta : ℂ)^4)*k+2*(x.eta : ℂ)^2*t)/d := by
    apply (eq_div_iff hd).mpr
    linear_combination hLinear
  intro j
  change circularModeCurvatureColumn x y Complex.ofRealHom u 1 j*k +
    circularModeTorsionColumn x y Complex.ofRealHom u 1 j*t = 0
  have he := circularCompatibilityRows_firstCoefficient x y u k t j
  rw [← he]
  exact hσ ▸ hRows j

/-- Both coefficient vectors must be truncated at the same transverse
degree after projection to a single mode. -/
def modalShapeCut {R : Type*} [CommRing R] (n : ℕ) (q : DiskJetData R) : DiskJetData R :=
  ⟨fun i => truncate n (q.shape i),fun i => truncate n (q.toroidal i)⟩

private theorem modalShapeLayer_apply {R : Type*} [CommRing R]
    (n : ℕ) (q : DiskJetData R) (D : R →+ R)
    (hAngle : ∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i)) :
    (staticShapeLayer (n+1) q).apply (modalShapeCut n q) (AddMonoidAlgebra.map D) =
      modalShapeCut (n+1) q := by
  classical
  apply congrArg₂ DiskJetData.mk
  · funext i
    fin_cases i <;> simp [modalShapeCut,staticShapeLayer,singleShapeTerm,truncate,Finset.sum_range_succ]
  · funext i
    have he (j : Fin 3) :
        homogeneousComponent (n+1) (q.toroidal j) =
          AddMonoidAlgebra.map D (homogeneousComponent (n+1) (q.shape j)) := by
      rw [hAngle j]
      ext1 a
      simp only [coeff_homogeneousComponent,coeff_addMonoidAlgebraMap]
      split <;> simp [*]
    fin_cases i <;>
      simp [modalShapeCut,staticShapeLayer,singleShapeTerm,truncate,Finset.sum_range_succ,he]

private theorem modalShapeCut_eq_of_degree {R : Type*} [CommRing R]
    (q : DiskJetData R) (n : ℕ) (D : R →+ R)
    (hAngle : ∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i))
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ n) : modalShapeCut n q = q := by
  apply congrArg₂ DiskJetData.mk <;> funext i <;> ext1 j
  · change (truncate n (q.shape i)).coeff j = _
    by_cases hj : j.degree ≤ n
    · simp [coeff_truncate,hj]
    · have hz := coeff_eq_zero_of_totalDegree_lt ((hDegree i).trans_lt (lt_of_not_ge hj))
      simp [coeff_truncate,hj,hz]
  · change (truncate n (q.toroidal i)).coeff j = _
    by_cases hj : j.degree ≤ n
    · simp [coeff_truncate,hj]
    · have hz := coeff_eq_zero_of_totalDegree_lt ((hDegree i).trans_lt (lt_of_not_ge hj))
      simp [coeff_truncate,hj,hAngle i,hz]

/-- The compatible retained modal jet gives the genuine homogeneous
shape steps and the curl at each stage, including the quadratic curl.
This requires only a degree-preserving coefficient derivative. -/
theorem modalShapeLayers_of_retained {R : Type*} [CommRing R]
    (q : DiskJetData R) (D : R →+ R) (hq : q.VanishesBelow 1)
    (hAngle : ∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i))
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3) (L κ τ : R)
    (P : CircularTargets R)
    (h : (⟨q,L,κ,τ,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
      RetainedGeometricJet R).Compatible) :
    (staticShapeLayer 2 q).Compatible (modalShapeCut 1 q) (AddMonoidAlgebra.map D)
      L κ τ P.pitch P.covariantU P.covariantV P.metric P.jacobian ∧
    (staticShapeLayer 3 q).Compatible (modalShapeCut 2 q) (AddMonoidAlgebra.map D)
      L κ τ P.pitch P.covariantU P.covariantV P.metric P.jacobian ∧
    (modalShapeCut 2 q).curlRow 2 L κ τ P.pitch P.covariantU P.covariantV = 0 ∧
    q.curlRow 3 L κ τ P.pitch P.covariantU P.covariantV = 0 := by
  let p := modalShapeCut 2 q
  let r : DiskJetData R := ⟨fun i => q.shape i-p.shape i,fun i => q.toroidal i-p.toroidal i⟩
  have hpr : p+r = q := by
    apply congrArg₂ DiskJetData.mk <;> funext i
    · change p.shape i+(q.shape i-p.shape i) = _
      abel
    · change p.toroidal i+(q.toroidal i-p.toroidal i) = _
      abel
  have hp : p.VanishesBelow 1 := by
    intro i
    constructor <;> intro j hj
    · change (truncate 2 (q.shape i)).coeff j = 0
      simp [coeff_truncate,(hq i).1 j hj]
    · change (truncate 2 (q.toroidal i)).coeff j = 0
      simp [coeff_truncate,(hq i).2 j hj]
  have hr : r.VanishesBelow 3 := by
    intro i
    constructor <;> intro j hj
    · change (q.shape i-truncate 2 (q.shape i)).coeff j = 0
      simp [coeff_truncate,(by omega : j.degree ≤ 2)]
    · change (q.toroidal i-truncate 2 (q.toroidal i)).coeff j = 0
      simp [coeff_truncate,(by omega : j.degree ≤ 2)]
  have hFull := modalShapeCut_eq_of_degree q 3 D hAngle hDegree
  obtain ⟨hA,hV,hS,hJ,hC₃⟩ := h
  have hpa := p.rawCovariant_ignoreHigher (n := 1) r hp hr L κ τ P.pitch P.covariantU 0
  have hpv := p.rawCovariant_ignoreHigher (n := 1) r hp hr L κ τ P.pitch P.covariantV 1
  have hps := p.rawMetric_ignoreHigher (n := 2) r hr L κ τ P.pitch P.metric
  have hpj := p.rawJacobian_ignoreHigher (n := 1) r hr L κ τ P.jacobian
  rw [hpr] at hpa hpv hps hpj
  refine ⟨?_,?_,?_,hC₃⟩
  · unfold HomogeneousShapeStep.Compatible
    rw [modalShapeLayer_apply 1 q D hAngle]
    have hEq {n : ℕ} {a b : DiskPolynomial R} (h₁ : JetEq n a b) (h₂ : JetEq n b 0) :
        homogeneousComponent n a = 0 := by rw [h₁.homogeneous_eq le_rfl,h₂.homogeneous_eq le_rfl,map_zero]
    exact ⟨hEq (fun j hj => (hpa j hj).symm) (fun j hj => hA j (by omega)),
      hEq (fun j hj => (hpv j hj).symm) (fun j hj => hV j (by omega)),
      hEq (fun j hj => (hps j hj).symm) (fun j hj => hS j (by omega)),
      hEq (fun j hj => (hpj j hj).symm) (fun j hj => hJ j (by omega))⟩
  · unfold HomogeneousShapeStep.Compatible
    rw [modalShapeLayer_apply 2 q D hAngle,hFull]
    simpa only [map_zero] using
      And.intro (hA.homogeneous_eq le_rfl) (And.intro (hV.homogeneous_eq le_rfl)
        (And.intro (hS.homogeneous_eq le_rfl) (hJ.homogeneous_eq le_rfl)))
  · exact retainedCurl_of_rawRows hp hr L κ τ P.pitch P.covariantU P.covariantV
      (by rw [hpr,hA.homogeneous_eq le_rfl,map_zero])
      (by rw [hpr,hV.homogeneous_eq le_rfl,map_zero])

private theorem modalShapeCut_succ_split {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (j : ℕ) (ι : K →+* R) (q : DiskJetData R) (D : R →+ R)
    (hAngle : ∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i))
    (a κ τ κInv aInv : R) (P : CircularTargets R)
    (hq : (modalShapeCut (j+1) q).VanishesBelow 1)
    (hu : ((modalShapeCut (j+1) q).partial 0 0).coeff 0 = a)
    (hv : ((modalShapeCut (j+1) q).partial 1 0).coeff 0 = 0)
    (hκ : κ*κInv = 1) (ha : a*aInv = 1)
    (hRows : (staticShapeLayer (j+2) q).Compatible (modalShapeCut (j+1) q)
      (AddMonoidAlgebra.map D) 1 κ τ P.pitch P.covariantU P.covariantV P.metric P.jacobian) :
    let h := (staticShapeLayer (j+2) q).binormal.coeff (Finsupp.single 0 (j+2))
    modalShapeCut (j+2) q = circularParticularStep (j+1) ι (modalShapeCut (j+1) q)
      (AddMonoidAlgebra.map D) κ τ κInv aInv P+freeBinormalData j h (D h) := by
  intro h
  rw [← modalShapeLayer_apply (j+1) q D hAngle]
  apply circularParticularStep_addFree_of_compatible j ι (modalShapeCut (j+1) q) (staticShapeLayer (j+2) q)
    (AddMonoidAlgebra.map D) D _ _ _ a κ τ κInv aInv P hq hu hv hκ ha hRows
  · intro p hp n hn
    apply hp
    intro hz
    apply hn
    simp [hz]
  · intro p r
    ext1 n
    simp only [coeff_addMonoidAlgebraMap,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]
  · intro r
    rw [C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial]
    ext1 n
    simp only [coeff_addMonoidAlgebraMap,coeff_monomial]
    split <;> simp

private theorem removeFreeBinormal_higher {R : Type*} [CommRing R]
    (j : ℕ) (q e r : DiskJetData R) (h h' : R)
    (hr : r.VanishesBelow 2) (heq : q+freeBinormalData j h h' = e+r) :
    ∃ v, v.VanishesBelow 2 ∧ q = e+v := by
  have hCancel : q+freeBinormalData j h h'+freeBinormalData j (-h) (-h') = q := by
    apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
      simp [DiskJetData.shape_add,DiskJetData.toroidal_add,freeBinormalData,add_assoc,
        Matrix.vecHead,Matrix.vecTail]
  refine ⟨r+freeBinormalData j (-h) (-h'),
    hr.add ((freeBinormalData_order j (-h) (-h')).mono (by omega)),?_⟩
  rw [← DiskJetData.add_assoc,← heq,hCancel]

private theorem circularModalCurl_of_higher {R : Type*} [CommRing R]
    (j : ℕ) (q r : DiskJetData R) (a b c a' b' c' κ τ w h h' : R)
    (P : CircularTargets R) (hr : r.VanishesBelow 2)
    (heq : q = leadingPlanarEllipse a b c a' b' c'+r)
    (hW : P.pitch.coeff 0 = w)
    (hCurl : (q+freeBinormalData j h h').curlRow (j+2) 1 κ τ P.pitch P.covariantU P.covariantV = 0) :
    q.curlRow (j+2) 1 κ τ P.pitch P.covariantU P.covariantV +
      (C ((j+2 : ℕ) * (c*h'+(2*b*w-c')*h))*uPoly^(j+1) -
        C ((j+2 : ℕ)*(j+1 : ℕ)*c*w*h)*uPoly^j*vPoly) = 0 := by
  let e := leadingPlanarEllipse a b c a' b' c'
  have hp := (leadingPlanarEllipse_fieldLine a b c a' b' c' w 1 κ τ P.pitch hW).2
  have hProj : homogeneousComponent 1 (q.fieldLine 1 κ τ P.pitch 1) =
      leadingBinormal a b c b' c' w 1 τ := by
    rw [heq,DiskJetData.fieldLine_add,Pi.add_apply,map_add,
      (hr.fieldLineChange 1 κ τ P.pitch 1).homogeneousComponent_eq_zero (by decide),add_zero]
    exact hp
  have hAxis (i : Fin 2) (l : Fin 3) : (q.partial i l).coeff 0 = (e.partial i l).coeff 0 :=
    heq ▸ DiskJetData.partial_axis_add hr i l
  have hh := rawCurl_freeBinormal q j a b c c' w h h' (b'+1*τ*a+w*c) 1 κ τ P.pitch
    P.covariantU P.covariantV hW
    (by rw [hAxis]; simp [e,leadingPlanarEllipse,DiskJetData.partial,uPoly,pderiv_X])
    (by rw [hAxis]; simp [e,leadingPlanarEllipse,DiskJetData.partial,uPoly,vPoly,pderiv_X])
    (by rw [hAxis]; simp [e,leadingPlanarEllipse,DiskJetData.partial,uPoly,pderiv_X])
    (by rw [hAxis]; simp [e,leadingPlanarEllipse,DiskJetData.partial,uPoly,vPoly,pderiv_X])
    (by simpa only [leadingBinormal] using hProj)
  change (q+freeBinormalData j h h').curlRow (j+2) 1 κ τ P.pitch P.covariantU P.covariantV =
    q.curlRow (j+2) 1 κ τ P.pitch P.covariantU P.covariantV +
      transverseCurl (freeBinormalShift j b c c' w h h' (b'+1*τ*a+w*c)).1
        (freeBinormalShift j b c c' w h h' (b'+1*τ*a+w*c)).2 at hh
  rw [hCurl,transverseCurl_freeBinormalShift] at hh
  exact hh.symm

/-- The canonical cubic shape obtained by the two homogeneous steps and
the free coefficients fixed by their respective curl equations. -/
def circularModalShape {K R : Type*} [Field K] [CommRing R]
    (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* R)
    (D : R →+ R) (κ τ κInv σ : R) : DiskJetData R :=
  let P := circularTargets x y ι
  let E := AddMonoidAlgebra.map D
  let a := ι x.eta*κInv
  let c := κ*ι x.eta⁻¹
  let b := σ*c
  let q₁ := leadingPlanarEllipse a b c (D a) (D b) (D c)
  let p₂ := circularParticularStep 1 ι q₁ E κ τ κInv c P
  let F₂ := p₂.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV
  let h₂ := transverseCoefficient F₂ 0 1*(a*ι ((2*x.w)⁻¹))
  let q₂ := p₂+freeBinormalData 0 h₂ (D h₂)
  let p₃ := circularParticularStep 2 ι q₂ E κ τ κInv c P
  let F₃ := p₃.curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV
  let h₃ := transverseCoefficient F₃ 1 1*(a*ι ((6*x.w)⁻¹))
  p₃+freeBinormalData 1 h₃ (D h₃)

/-- The actual modal retained shape satisfies the three scalar circular
compatibility rows and agrees with the shape given by the recurrence. -/
theorem circularShapeAndRows_of_modalJet {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (x : CircularParameters K) (y : CircularCompletion K) (hx : x.Regular) (ι : K →+* R)
    (q : DiskJetData R) (D : R →+ R) (hq : q.VanishesBelow 1)
    (hAngle : ∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i))
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3) (κ τ κInv σ : R)
    (hκ : κ*κInv = 1)
    (hLead : let a := ι x.eta*κInv
      let c := κ*ι x.eta⁻¹
      let b := σ*c
      modalShapeCut 1 q = leadingPlanarEllipse a b c (D a) (D b) (D c))
    (h : let P := circularTargets x y ι
      (⟨q,1,κ,τ,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
        RetainedGeometricJet R).Compatible) :
    q = circularModalShape x y ι D κ τ κInv σ ∧
      circularCompatibilityRows x y ι D (AddMonoidAlgebra.map D) κ τ κInv σ = 0 := by
  let P := circularTargets x y ι
  let a := ι x.eta*κInv
  let c := κ*ι x.eta⁻¹
  let b := σ*c
  let w := ι x.w
  let e := leadingPlanarEllipse a b c (D a) (D b) (D c)
  let angle : DiskPolynomial R → DiskPolynomial R := AddMonoidAlgebra.map D
  let q₂ := modalShapeCut 2 q
  let part₂ := circularParticularStep 1 ι e angle κ τ κInv c P
  let part₃ := circularParticularStep 2 ι q₂ angle κ τ κInv c P
  let h₂ := (staticShapeLayer 2 q).binormal.coeff (Finsupp.single 0 2)
  let h₃ := (staticShapeLayer 3 q).binormal.coeff (Finsupp.single 0 3)
  have hLead' : modalShapeCut 1 q = e := hLead
  obtain ⟨ha,hw,_,_⟩ := x.regular_pivots hx
  have hac : a*c = 1 := by
    calc
      a*c = (κ*κInv)*ι (x.eta*x.eta⁻¹) := by simp only [a,c,map_mul]; ring
      _ = 1 := by rw [hκ,mul_inv_cancel₀ ha,map_one,mul_one]
  have hW : P.pitch.coeff 0 = w := by
    change constantCoeff P.pitch = w
    simp [P,circularTargets,w,uPoly,vPoly]
  have hE := leadingPlanarEllipse_order a b c (D a) (D b) (D c)
  have hu : (e.partial 0 0).coeff 0 = a := by simp [e,leadingPlanarEllipse,DiskJetData.partial,uPoly,pderiv_X]
  have hv : (e.partial 1 0).coeff 0 = 0 := by simp [e,leadingPlanarEllipse,DiskJetData.partial,uPoly,pderiv_X]
  have hD (n : ℕ) (p : DiskPolynomial R) (hp : p.IsHomogeneous n) : (angle p).IsHomogeneous n := by
    intro j hj
    apply hp
    intro hz
    apply hj
    simp [angle,hz]
  obtain ⟨hStep₂,hStep₃,hCurl₂,hCurl₃⟩ := modalShapeLayers_of_retained q D hq hAngle hDegree 1 κ τ P h
  obtain ⟨r₂,hr₂,he₂⟩ := (staticShapeLayer 2 q).exists_higher (modalShapeCut 1 q) angle (hD 2)
  obtain ⟨r₃,hr₃,he₃⟩ := (staticShapeLayer 3 q).exists_higher q₂ angle (hD 3)
  rw [modalShapeLayer_apply 1 q D hAngle,hLead'] at he₂
  change q₂ = e+r₂ at he₂
  rw [modalShapeLayer_apply 2 q D hAngle,modalShapeCut_eq_of_degree q 3 D hAngle hDegree] at he₃
  have hSplit₂ := modalShapeCut_succ_split 0 ι q D hAngle a κ τ κInv c P
    (hLead'.symm ▸ hE) (hLead'.symm ▸ hu) (hLead'.symm ▸ hv) hκ hac hStep₂
  rw [hLead'] at hSplit₂
  have hSplit₃ := modalShapeCut_succ_split 1 ι q D hAngle a κ τ κInv c P
    (show q₂.VanishesBelow 1 by rw [he₂]; exact hE.add (hr₂.mono (by decide)))
    (show (q₂.partial 0 0).coeff 0 = a by rw [he₂,DiskJetData.partial_axis_add hr₂]; exact hu)
    (show (q₂.partial 1 0).coeff 0 = 0 by rw [he₂,DiskJetData.partial_axis_add hr₂]; exact hv) hκ hac hStep₃
  rw [modalShapeCut_eq_of_degree q 3 D hAngle hDegree] at hSplit₃
  have hSplit₂' : q₂ = part₂+freeBinormalData 0 h₂ (D h₂) := hSplit₂
  have hSplit₃' : q = part₃+freeBinormalData 1 h₃ (D h₃) := hSplit₃
  obtain ⟨z₂,hz₂,hePart₂⟩ := removeFreeBinormal_higher 0 part₂ e r₂ h₂ (D h₂)
    hr₂ (hSplit₂'.symm.trans he₂)
  have heq : q = e+(r₂+r₃) := by rw [he₃,he₂,DiskJetData.add_assoc]
  obtain ⟨z₃,hz₃,hePart₃⟩ := removeFreeBinormal_higher 1 part₃ e (r₂+r₃) h₃ (D h₃)
    (hr₂.add (hr₃.mono (by decide : 2 ≤ 3))) (hSplit₃'.symm.trans heq)
  have hRaw₂ := circularModalCurl_of_higher 0 part₂ z₂ a b c (D a) (D b) (D c) κ τ w h₂ (D h₂) P
    hz₂ hePart₂ hW (hSplit₂' ▸ hCurl₂)
  have hRaw₃ := circularModalCurl_of_higher 1 part₃ z₃ a b c (D a) (D b) (D c) κ τ w h₃ (D h₃) P
    hz₃ hePart₃ hW (hSplit₃' ▸ hCurl₃)
  have hDen (n : K) (hn : n ≠ 0) : ι n*c*w*(a*ι ((n*x.w)⁻¹)) = 1 := by
    calc
      ι n*c*w*(a*ι ((n*x.w)⁻¹)) = (a*c)*ι ((n*x.w)*(n*x.w)⁻¹) := by
        simp only [w,map_mul]; ring
      _ = 1 := by rw [hac,mul_inv_cancel₀ (mul_ne_zero hn hw),map_one,mul_one]
  have h₂' := secondShapeClosure_coefficients_of_inverse
    (part₂.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV) b c (D c) w h₂ (D h₂)
    (a*ι ((2*x.w)⁻¹)) (by simpa only [map_ofNat] using hDen 2 (by norm_num))
    (by simpa using hRaw₂)
  have h₃' := thirdShapeClosure_coefficients_of_inverse
    (part₃.curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV) b c (D c) w h₃ (D h₃)
    (a*ι ((6*x.w)⁻¹)) (by simpa only [map_ofNat] using hDen 6 (by norm_num))
    (by norm_num at hRaw₃ ⊢; exact hRaw₃)
  constructor
  · unfold circularModalShape
    change q = _+freeBinormalData 1 _ _
    rw [← h₂'.1,← hSplit₂',← h₃'.1]
    exact hSplit₃'
  unfold circularCompatibilityRows
  change ![_,_,_] = 0
  rw [← h₂'.1,← hSplit₂',← h₃'.1]
  funext j
  fin_cases j
  · exact h₂'.2
  · exact h₃'.2.1
  · exact h₃'.2.2

theorem circularCompatibilityRows_of_modalJet {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (x : CircularParameters K) (y : CircularCompletion K) (hx : x.Regular) (ι : K →+* R)
    (q : DiskJetData R) (D : R →+ R) (hq : q.VanishesBelow 1)
    (hAngle : ∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i))
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3) (κ τ κInv σ : R)
    (hκ : κ*κInv = 1)
    (hLead : let a := ι x.eta*κInv
      let c := κ*ι x.eta⁻¹
      let b := σ*c
      modalShapeCut 1 q = leadingPlanarEllipse a b c (D a) (D b) (D c))
    (h : let P := circularTargets x y ι
      (⟨q,1,κ,τ,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
        RetainedGeometricJet R).Compatible) :
    circularCompatibilityRows x y ι D (AddMonoidAlgebra.map D) κ τ κInv σ = 0 :=
  (circularShapeAndRows_of_modalJet x y hx ι q D hq hAngle hDegree κ τ κInv σ hκ hLead h).2

/-- The three Fourier rows follow from the normalized geometric jet
projected to the first variation at a physical toroidal mode.
The complex tilt is eliminated by its projected Riccati equation. -/
theorem circularFirstModeRows_of_retainedModalJet
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular)
    (m : ℤ) (hm : m ≠ 0) (k t σ : ℂ)
    (q : DiskJetData (TrivSqZeroExt ℂ ℂ)) (hq : q.VanishesBelow 1)
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3) :
    let d := (m : ℂ)*Complex.I
    let D := linearCoefficientAngle d
    let ι := (TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom
    let κ : TrivSqZeroExt ℂ ℂ := ⟨1,k⟩
    let τ : TrivSqZeroExt ℂ ℂ := ⟨0,t⟩
    let κInv : TrivSqZeroExt ℂ ℂ := ⟨1,-k⟩
    let tilt : TrivSqZeroExt ℂ ℂ := ⟨0,σ⟩
    let a := ι x.eta*κInv
    let c := κ*ι x.eta⁻¹
    let b := tilt*c
    let P := circularTargets x y ι
    (∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i)) →
    modalShapeCut 1 q = leadingPlanarEllipse a b c (D a) (D b) (D c) →
    (riccatiModeResidual d (x.eta : ℂ) (x.w : ℂ) (x.currentTwo : ℂ) k 0 t 0 σ 0).coeff 1 = 0 →
    (⟨q,1,κ,τ,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
      RetainedGeometricJet (TrivSqZeroExt ℂ ℂ)).Compatible →
    CircularFirstModeRows x y m hm k t := by
  intro d D ι κ τ κInv tilt a c b P hAngle hLead hRic hRows
  have hκ : κ*κInv = 1 := by
    apply TrivSqZeroExt.ext
    · change (1 : ℂ)*1 = 1
      simp
    · change (1 : ℂ)*(-k)+k*1 = 0
      simp
  have he := circularCompatibilityRows_of_modalJet x y hx ι q D hq hAngle hDegree κ τ κInv tilt hκ hLead hRows
  apply circularFirstModeRows_of_projectedCompatibility x y hx m hm k t σ hRic
  intro j
  exact congrArg (fun r : Fin 3 → TrivSqZeroExt ℂ ℂ => (r j).snd) he

private theorem oneComponent {R : Type*} [CommRing R] (p : DiskPolynomial R) :
    homogeneousComponent 1 p = C ((pderiv 0 p).coeff 0)*uPoly+C ((pderiv 1 p).coeff 0)*vPoly := by
  have he := (homogeneousComponent_isHomogeneous 1 p).sum_X_mul_pderiv
  simp only [Fin.sum_univ_two,one_nsmul,← homogeneousComponent_pderiv,homogeneousComponent_zero] at he
  simpa [mul_comm] using he.symm

private theorem circularTargets_leading {K R : Type*} [Field K] [CommRing R]
    (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* R) :
    let P := circularTargets x y ι
    P.pitch.coeff 0 = ι x.w ∧ P.jacobian.coeff 0 = 1 ∧
    P.covariantU.coeff 0 = 0 ∧ P.covariantV.coeff 0 = 0 ∧
    homogeneousComponent 1 P.metric = -(C (2*ι x.eta)*uPoly) ∧
    homogeneousComponent 1 P.covariantU = -C (ι x.currentTwo)*vPoly ∧
    homogeneousComponent 1 P.covariantV = C (ι x.currentTwo)*uPoly := by
  intro P
  have hNum (i : Fin 2) (n : ℕ) [n.AtLeastTwo] : pderiv i (ofNat(n) : DiskPolynomial R) = 0 := by
    rw [← map_ofNat C n,pderiv_C]
  simp only [P,circularTargets,pressureBetaParticular,uPoly,vPoly,MvPolynomial.map_C,MvPolynomial.map_X,
    map_add,map_mul,map_pow,map_zero]
  simp [oneComponent,← constantCoeff_eq,pderiv_X,map_mul,map_pow,map_ofNat,hNum]

theorem firstCoefficientAngle_mul (d : ℂ) (p q : TrivSqZeroExt ℂ ℂ) :
    linearCoefficientAngle d (p*q) = linearCoefficientAngle d p*q+p*linearCoefficientAngle d q := by
  apply TrivSqZeroExt.ext
  · change (0 : ℂ) = 0*q.fst+p.fst*0
    simp
  · change d*(p*q).snd = (linearCoefficientAngle d p*q).snd+(p*linearCoefficientAngle d q).snd
    simp only [TrivSqZeroExt.snd_mul,op_smul_eq_smul,smul_eq_mul]
    change d*(p.fst*q.snd+q.fst*p.snd) = 0*q.snd+q.fst*(d*p.snd)+(p.fst*(d*q.snd)+0*p.snd)
    ring

/-- The first ellipse and the Riccati equation are forced by the
projected retained rows with the actual poloidal phase fixed. The
angle map acts by the product rule in the projected coefficient ring. -/
theorem circularLeading_of_modalJet {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (x : CircularParameters K) (y : CircularCompletion K) (hx : x.Regular) (ι : K →+* R)
    (q : DiskJetData R) (D : R →+ R) (hq : q.VanishesBelow 1)
    (hAngle : ∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i))
    (hD : ∀ u v, D (u*v) = D u*v+u*D v)
    (κ τ κInv : R) (hκ : κ*κInv = 1)
    (h : let P := circularTargets x y ι
      (⟨q,1,κ,τ,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
        RetainedGeometricJet R).Compatible) :
    let a := ι x.eta*κInv
    let c := κ*ι x.eta⁻¹
    let σ := a*(q.partial 0 1).coeff 0
    let b := σ*c
    modalShapeCut 1 q = leadingPlanarEllipse a b c (D a) (D b) (D c) ∧
      D σ+ι x.w*(1+σ^2+a^4)-2*a^2*(ι x.currentTwo-τ) = 0 := by
  intro a c σ b
  let P := circularTargets x y ι
  let e := leadingPlanarEllipse a b c (D a) (D b) (D c)
  let r : DiskJetData R := ⟨fun i => q.shape i-e.shape i,fun i => q.toroidal i-e.toroidal i⟩
  obtain ⟨hW,hJ,hA,hC,hS,hA₁,hC₁⟩ := circularTargets_leading x y ι
  obtain ⟨hAq,hCq,hSq,hJq,_⟩ := h
  obtain ⟨ha,_,_,_⟩ := x.regular_pivots hx
  have hca : c*a = 1 := by
    calc
      c*a = (κ*κInv)*ι (x.eta*x.eta⁻¹) := by simp only [a,c,map_mul]; ring
      _ = 1 := by rw [hκ,mul_inv_cancel₀ ha,map_one,mul_one]
  have hac : a*c = 1 := (mul_comm _ _).trans hca
  have hden : 2*(1 : R)^2*κ*(ι (1/2)*κInv) = 1 := by
    have hTwo : 2*ι (1/2) = 1 := by rw [← map_ofNat ι 2,← map_mul]; norm_num
    calc
      _ = (2*ι (1/2))*(κ*κInv) := by ring
      _ = 1 := by rw [hTwo,hκ,one_mul]
  have hZ := leadingLongitudinal_of_rawRows_of_unit q hq 1 κ τ P.pitch P.covariantU P.covariantV
    isUnit_one hA hC (by simpa using hAq 0 (by simp)) (by simpa using hCq 0 (by simp))
  have hDiff (i : Fin 3) :
      homogeneousComponent 1 (q.toroidal i) = AddMonoidAlgebra.map D (homogeneousComponent 1 (q.shape i)) := by
    rw [hAngle i]
    ext1 j
    simp only [coeff_homogeneousComponent,coeff_addMonoidAlgebraMap]
    split <;> simp [*]
  have hZφ : homogeneousComponent 1 (q.toroidal 2) = 0 := by
    rw [hDiff,hZ]
    ext1 j
    simp
  have hX' := leadingNormal_of_rawMetric_of_inverse q hq 1 κ τ (ι x.eta) (ι (1/2)*κInv) P.pitch P.metric
    hden hZ hZφ (by simpa using hS) (by simpa only [map_zero] using hSq.homogeneous_eq (by decide : 1 ≤ 3))
  have hFactor : 2*(1 : R)^2*ι x.eta*(ι (1/2)*κInv) = a := by
    calc
      _ = (2*ι (1/2))*a := by dsimp [a]; ring
      _ = a := by rw [← map_ofNat ι 2,← map_mul]; norm_num
  have hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly := by rwa [hFactor] at hX'
  have hb : b = (q.partial 0 1).coeff 0 := by
    dsimp [b,σ]
    rw [mul_right_comm,hac,one_mul]
  have hY : homogeneousComponent 1 (q.shape 1) = C b*uPoly+C c*vPoly := by
    rw [hb]
    exact leadingBinormal_of_rawJacobian_of_inverse q hq a c 1 κ τ P.jacobian isUnit_one hca hX hJ
      (by simpa using hJq 0 (by simp))
  have hLinearMap (z : R) (i : Fin 2) :
      AddMonoidAlgebra.map D (C z*X i : DiskPolynomial R) = C (D z)*X i := by
    rw [C_mul_X_eq_monomial,C_mul_X_eq_monomial]
    ext1 j
    simp only [coeff_addMonoidAlgebraMap,coeff_monomial]
    split <;> simp
  have hShape (i : Fin 3) : homogeneousComponent 1 (q.shape i) = e.shape i := by
    fin_cases i <;> simp [e,leadingPlanarEllipse,hX,hY,hZ]
  have hTor (i : Fin 3) : homogeneousComponent 1 (q.toroidal i) = e.toroidal i := by
    rw [hDiff,hShape]
    have hAdd (p q : DiskPolynomial R) : AddMonoidAlgebra.map D (p+q) =
        AddMonoidAlgebra.map D p+AddMonoidAlgebra.map D q := by
      ext1 j
      simp only [coeff_addMonoidAlgebraMap,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]
    fin_cases i <;> simp [e,leadingPlanarEllipse,uPoly,vPoly,hLinearMap,hAdd]
  have hCut (p : DiskPolynomial R) (hp : VanishesBelow 1 p) :
      truncate 1 p = homogeneousComponent 1 p := by
    simp [truncate,Finset.sum_range_succ,hp.homogeneousComponent_eq_zero (by decide : 0 < 1)]
  have he : modalShapeCut 1 q = e := by
    apply congrArg₂ DiskJetData.mk <;> funext i
    · exact (hCut _ (hq i).1).trans (hShape i)
    · exact (hCut _ (hq i).2).trans (hTor i)
  have hr : r.VanishesBelow 2 := by
    intro i
    constructor <;> intro j hj
    · change (q.shape i-e.shape i).coeff j = 0
      rw [coeff_sub,sub_eq_zero,← hShape,← hCut _ (hq i).1,coeff_truncate,ite_eq_left (by omega)]
    · change (q.toroidal i-e.toroidal i).coeff j = 0
      rw [coeff_sub,sub_eq_zero,← hTor,← hCut _ (hq i).2,coeff_truncate,ite_eq_left (by omega)]
  have hqr : q = e+r := by
    apply congrArg₂ DiskJetData.mk <;> funext i
    · change q.shape i = e.shape i+(q.shape i-e.shape i)
      abel
    · change q.toroidal i = e.toroidal i+(q.toroidal i-e.toroidal i)
      abel
  have hQA₁ := hAq.homogeneous_eq (by decide : 1 ≤ 2)
  have hQC₁ := hCq.homogeneous_eq (by decide : 1 ≤ 2)
  change homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0) =
    homogeneousComponent 1 0 at hQA₁
  change homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1) =
    homogeneousComponent 1 0 at hQC₁
  rw [hqr,map_zero] at hQA₁ hQC₁
  have hRows : homogeneousComponent 1 ((e+r).rawCovariant 1 κ τ P.pitch P.covariantU 0) = 0 ∧
      homogeneousComponent 1 ((e+r).rawCovariant 1 κ τ P.pitch P.covariantV 1) = 0 := ⟨hQA₁,hQC₁⟩
  have hRic := leadingRiccati_of_rawCovariants a c (D a) (D c) σ (D σ) (ι x.w) 1 κ τ 0
    (ι x.currentTwo) 1 r hr hac P.pitch P.covariantU P.covariantV hW
    (by simpa using hA₁) (by simpa using hC₁) (by simpa only [e,b,hD] using hRows)
  exact ⟨he,by simpa only [one_mul] using hRic⟩

theorem firstRiccatiCoefficient (d : ℂ) (w I a τ σ : TrivSqZeroExt ℂ ℂ)
    (hw : w.snd = 0) (hI : I.snd = 0) (hτ : τ.fst = 0) (hσ : σ.fst = 0) :
    (linearCoefficientAngle d σ+w*(1+σ^2+a^4)-2*a^2*(I-τ)).snd =
      d*σ.snd+4*w.fst*a.fst^3*a.snd+2*a.fst^2*τ.snd-4*I.fst*a.fst*a.snd := by
  have hD : (linearCoefficientAngle d σ).snd = d*σ.snd := rfl
  have h₂ : (2 : TrivSqZeroExt ℂ ℂ).fst = 2 := rfl
  have h₂' : (2 : TrivSqZeroExt ℂ ℂ).snd = 0 := rfl
  simp only [TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_add,
    TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_pow,TrivSqZeroExt.fst_pow,
    TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_one,TrivSqZeroExt.snd_one,
    nsmul_eq_mul,op_smul_eq_smul,smul_eq_mul,hD,h₂,h₂',hw,hI,hτ,hσ]
  norm_num
  ring

set_option backward.isDefEq.respectTransparency false in
/-- A retained first-mode geometric jet with zero reference tilt
forces the three generic physical modal rows. Both the leading shape
and the Riccati relation are consequences of the same jet. -/
theorem circularFirstModeRows_of_normalizedModalJet
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular)
    (m : ℤ) (hm : m ≠ 0) (k t : ℂ)
    (q : DiskJetData (TrivSqZeroExt ℂ ℂ)) (hq : q.VanishesBelow 1)
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3)
    (hTilt : ((q.partial 0 1).coeff 0).fst = 0) :
    let d := (m : ℂ)*Complex.I
    let D := linearCoefficientAngle d
    let ι := (TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom
    let κ : TrivSqZeroExt ℂ ℂ := ⟨1,k⟩
    let τ : TrivSqZeroExt ℂ ℂ := ⟨0,t⟩
    let P := circularTargets x y ι
    (∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i)) →
    (⟨q,1,κ,τ,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
      RetainedGeometricJet (TrivSqZeroExt ℂ ℂ)).Compatible →
    CircularFirstModeRows x y m hm k t := by
  intro d D ι κ τ P hAngle hRows
  let κInv : TrivSqZeroExt ℂ ℂ := ⟨1,-k⟩
  let a := ι x.eta*κInv
  let tilt := a*(q.partial 0 1).coeff 0
  let σ := tilt.snd
  have hκ : κ*κInv = 1 := by
    apply TrivSqZeroExt.ext
    · change (1 : ℂ)*1 = 1
      simp
    · change (1 : ℂ)*(-k)+k*1 = 0
      simp
  have hTilt₀ : tilt.fst = 0 := by
    change a.fst*((q.partial 0 1).coeff 0).fst = 0
    rw [hTilt,mul_zero]
  have hTilt' : tilt = ⟨0,σ⟩ := TrivSqZeroExt.ext hTilt₀ rfl
  obtain ⟨hLead,hRic⟩ := circularLeading_of_modalJet x y hx ι q D hq hAngle
    (firstCoefficientAngle_mul d) κ τ κInv hκ hRows
  change D tilt+ι x.w*(1+tilt^2+a^4)-2*a^2*(ι x.currentTwo-τ) = 0 at hRic
  change modalShapeCut 1 q =
    leadingPlanarEllipse a (tilt*(κ*ι x.eta⁻¹)) (κ*ι x.eta⁻¹)
      (D a) (D (tilt*(κ*ι x.eta⁻¹))) (D (κ*ι x.eta⁻¹)) at hLead
  rw [hTilt'] at hLead
  refine circularFirstModeRows_of_retainedModalJet x y hx m hm k t σ q hq hDegree hAngle hLead ?_ hRows
  let η := (x.eta : ℂ)
  let w := (x.w : ℂ)
  let I₂ := (x.currentTwo : ℂ)
  have hA₀ : a.fst = η := by change η*1 = η; simp
  have hA₁ : a.snd = -η*k := by change η*(-k)+0*1 = -η*k; simp
  have he := congrArg TrivSqZeroExt.snd hRic
  change (linearCoefficientAngle d tilt+ι x.w*(1+tilt^2+a^4)-2*a^2*(ι x.currentTwo-τ)).snd = 0 at he
  rw [firstRiccatiCoefficient d (ι x.w) (ι x.currentTwo) a τ tilt rfl rfl rfl hTilt₀,hA₀,hA₁] at he
  change d*σ+4*w*η^3*(-η*k)+2*η^2*t-4*I₂*η*(-η*k) = 0 at he
  have hBase : w*(1+η^4) = 2*η^2*I₂ := by
    change (x.w : ℂ)*(1+(x.eta : ℂ)^4) = 2*(x.eta : ℂ)^2*(x.currentTwo : ℂ)
    exact_mod_cast circularParameters_riccati x hx
  change (riccatiModeResidual d η w I₂ k 0 t 0 σ 0).coeff 1 = 0
  rw [riccatiMode_linear d η w I₂ k 0 t 0 σ 0 hBase]
  linear_combination he+2*k*hBase

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

local notation "Angular" => constantBackgroundAmplitudes (2*Real.pi)

/-- The normalized retained geometry in a single Fourier coefficient,
before a spectral-support bound has been proved. -/
theorem circularModalJet_of_angularProjection
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (m : ℤ)
    (q : RetainedGeometricJet Angular) (hq : q.data.VanishesBelow 1)
    (hRows : q.Compatible) (hDegree : ∀ i, (q.data.shape i).totalDegree ≤ 3)
    (hAngle : ∀ (i : Fin 3) (j : Fin 2 →₀ ℕ),
      let u := ((q.data.shape i).coeff j).1
      let v := ((q.data.toroidal i).coeff j).1
      v.constant 0 = 0 ∧ fourierCoefficientCLM m v.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m u.linear)
    (hκ₀ : q.curvature.1.constant 0 = 1) (hτ₀ : q.torsion.1.constant 0 = 0)
    (hTilt : ((q.data.partial 0 1).coeff 0).1.constant 0 = 0) :
    let f := firstFourierAmplitudeHom (T := 2*Real.pi) m
    let P := circularTargets x y ((TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom)
    f q.speed = 1 →
    MvPolynomial.map f q.pitch = P.pitch →
    JetEq 2 (MvPolynomial.map f q.jacobian) P.jacobian →
    JetEq 3 (MvPolynomial.map f q.metric) P.metric →
    JetEq 3 (MvPolynomial.map f q.covariantU) P.covariantU →
    JetEq 3 (MvPolynomial.map f q.covariantV) P.covariantV →
    let r := q.data.map f
    let k := fourierCoefficientCLM m q.curvature.1.linear
    let t := fourierCoefficientCLM m q.torsion.1.linear
    r.VanishesBelow 1 ∧ (∀ i, (r.shape i).totalDegree ≤ 3) ∧
      ((r.partial 0 1).coeff 0).fst = 0 ∧
      (∀ i, r.toroidal i = AddMonoidAlgebra.map (linearCoefficientAngle ((m : ℂ)*Complex.I)) (r.shape i)) ∧
      (⟨r,1,⟨1,k⟩,⟨0,t⟩,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
        RetainedGeometricJet (TrivSqZeroExt ℂ ℂ)).Compatible := by
  intro f P hL hPitch hJ hS hA hC
  let k := fourierCoefficientCLM m q.curvature.1.linear
  let t := fourierCoefficientCLM m q.torsion.1.linear
  let r := q.data.map f
  have hκ : f q.curvature = ⟨1,k⟩ := TrivSqZeroExt.ext hκ₀ rfl
  have hτ : f q.torsion = ⟨0,t⟩ := TrivSqZeroExt.ext hτ₀ rfl
  have hr : r.VanishesBelow 1 := by
    intro i
    constructor <;> intro d hd
    · simp only [r,DiskJetData.map,coeff_map,(hq i).1 d hd,map_zero]
    · simp only [r,DiskJetData.map,coeff_map,(hq i).2 d hd,map_zero]
  have hDeg (i : Fin 3) : (r.shape i).totalDegree ≤ 3 :=
    (show (MvPolynomial.map f (q.data.shape i)).totalDegree ≤ (q.data.shape i).totalDegree from
      Finset.sup_mono (support_map_subset _ _)).trans (hDegree i)
  have hTilt' : ((r.partial 0 1).coeff 0).fst = 0 := by
    change (((q.data.map f).partial 0 1).coeff 0).fst = 0
    rw [DiskJetData.coeff_map_partial]
    exact hTilt
  have hAngle' (i : Fin 3) : r.toroidal i =
      AddMonoidAlgebra.map (linearCoefficientAngle ((m : ℂ)*Complex.I)) (r.shape i) := by
    ext1 j
    obtain ⟨h₀,h₁⟩ := hAngle i j
    simp only [r,DiskJetData.map,coeff_map,coeff_addMonoidAlgebraMap]
    exact TrivSqZeroExt.ext h₀ h₁
  have h := hRows.map f
  change (⟨r,f q.speed,f q.curvature,f q.torsion,MvPolynomial.map f q.pitch,
    MvPolynomial.map f q.covariantU,MvPolynomial.map f q.covariantV,MvPolynomial.map f q.metric,
    MvPolynomial.map f q.jacobian⟩ : RetainedGeometricJet (TrivSqZeroExt ℂ ℂ)).Compatible at h
  rw [hL,hκ,hτ,hPitch] at h
  exact ⟨hr,hDeg,hTilt',hAngle',
    (h.replaceTargets P.jacobian P.metric P.covariantU P.covariantV
      (fun j hj => (hJ j hj).symm) (fun j hj => (hS j hj).symm)
      (fun j hj => (hA j hj).symm) (fun j hj => (hC j hj).symm))⟩

/-- Project an actual circular angular jet before any spectral-support
argument. The first-mode compatibility uses only the retained transverse
coefficients of the projected scalar targets. -/
theorem circularFirstModeRows_of_angularProjection
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular) (m : ℤ) (hm : m ≠ 0)
    (q : RetainedGeometricJet Angular) (hq : q.data.VanishesBelow 1)
    (hRows : q.Compatible) (hDegree : ∀ i, (q.data.shape i).totalDegree ≤ 3)
    (hAngle : ∀ (i : Fin 3) (j : Fin 2 →₀ ℕ),
      let u := ((q.data.shape i).coeff j).1
      let v := ((q.data.toroidal i).coeff j).1
      v.constant 0 = 0 ∧ fourierCoefficientCLM m v.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m u.linear)
    (hκ₀ : q.curvature.1.constant 0 = 1) (hτ₀ : q.torsion.1.constant 0 = 0)
    (hTilt : ((q.data.partial 0 1).coeff 0).1.constant 0 = 0) :
    let f := firstFourierAmplitudeHom (T := 2*Real.pi) m
    let P := circularTargets x y ((TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom)
    f q.speed = 1 →
    MvPolynomial.map f q.pitch = P.pitch →
    JetEq 2 (MvPolynomial.map f q.jacobian) P.jacobian →
    JetEq 3 (MvPolynomial.map f q.metric) P.metric →
    JetEq 3 (MvPolynomial.map f q.covariantU) P.covariantU →
    JetEq 3 (MvPolynomial.map f q.covariantV) P.covariantV →
    CircularFirstModeRows x y m hm (fourierCoefficientCLM m q.curvature.1.linear)
      (fourierCoefficientCLM m q.torsion.1.linear) := by
  intro f P hL hPitch hJ hS hA hC
  obtain ⟨hr,hDeg,hTilt',hAngle',h⟩ := circularModalJet_of_angularProjection x y m q hq
    hRows hDegree hAngle hκ₀ hτ₀ hTilt hL hPitch hJ hS hA hC
  exact circularFirstModeRows_of_normalizedModalJet x y hx m hm _ _ (q.data.map f) hr hDeg hTilt' hAngle' h

end
end GarrenBoozer.Generic
