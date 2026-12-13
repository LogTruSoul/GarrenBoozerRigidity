import GarrenBoozer.Generic.PhysicalFirstModes
import GarrenBoozer.Generic.FrequencyScaleSpecialization

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial AddCircle

noncomputable section

private abbrev Second := AmplitudeTwo ℂ
private abbrev First := TrivSqZeroExt ℂ ℂ

private def commonBackground : Subring (Second × First) where
  carrier := {z | z.1.constant = z.2.fst}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' {z u} hz hu := by
    change z.1.constant+u.1.constant = z.2.fst+u.2.fst
    rw [show z.1.constant = z.2.fst from hz,show u.1.constant = u.2.fst from hu]
  neg_mem' {z} hz := by
    change -z.1.constant = -z.2.fst
    rw [show z.1.constant = z.2.fst from hz]
  mul_mem' {z u} hz hu := by
    change z.1.constant*u.1.constant = z.2.fst*u.2.fst
    rw [show z.1.constant = z.2.fst from hz,show u.1.constant = u.2.fst from hu]

private abbrev Pair := commonBackground

private def prAmplitude : Pair →+* Second :=
  (RingHom.fst Second First).comp commonBackground.subtype

private def prCorrection : Pair →+* First :=
  (RingHom.snd Second First).comp commonBackground.subtype

private def insertCorrection (z : Second) (c : ℂ) : Second :=
  ⟨z.constant,z.linear,z.quadratic+c⟩

private def withCorrection : Pair →+* Second where
  toFun z := insertCorrection (prAmplitude z) (prCorrection z).snd
  map_zero' := by ext <;> simp [insertCorrection,prAmplitude,prCorrection]
  map_one' := by ext <;> simp [insertCorrection,prAmplitude,prCorrection]
  map_add' z u := by
    apply AmplitudeTwo.ext
    · rfl
    · rfl
    · change (z.val.1.quadratic+u.val.1.quadratic)+(z.val.2.snd+u.val.2.snd) =
        (z.val.1.quadratic+z.val.2.snd)+(u.val.1.quadratic+u.val.2.snd)
      ring
  map_mul' z u := by
    apply AmplitudeTwo.ext
    · rfl
    · rfl
    · change (z.val.1*u.val.1).quadratic+(z.val.2*u.val.2).snd =
        (insertCorrection z.val.1 z.val.2.snd*insertCorrection u.val.1 u.val.2.snd).quadratic
      simp only [AmplitudeTwo.quadratic_mul,TrivSqZeroExt.snd_mul,op_smul_eq_smul,smul_eq_mul,
        insertCorrection]
      rw [← show z.val.1.constant = z.val.2.fst from z.property,
        ← show u.val.1.constant = u.val.2.fst from u.property]
      ring

private def pairInput (z : Second) (c : ℂ) : Pair := ⟨(z,⟨z.constant,c⟩),rfl⟩

private def pairScalar : ℂ →+* Pair where
  toFun z := pairInput (AmplitudeTwo.scalar z) 0
  map_zero' := rfl
  map_one' := rfl
  map_add' z u := by
    apply Subtype.ext
    exact Prod.ext (map_add AmplitudeTwo.scalar z u)
      (map_add (TrivSqZeroExt.inlHom ℂ ℂ) z u)
  map_mul' z u := by
    apply Subtype.ext
    exact Prod.ext (map_mul AmplitudeTwo.scalar z u)
      (map_mul (TrivSqZeroExt.inlHom ℂ ℂ) z u)

private def pairAngle (d : ℂ) : Pair →+ Pair where
  toFun z := ⟨(evaluatedFrequencyAngle d z.val.1,linearCoefficientAngle (2*d) z.val.2),rfl⟩
  map_zero' := by apply Subtype.ext; exact Prod.ext (map_zero _) (map_zero _)
  map_add' z u := by
    apply Subtype.ext
    exact Prod.ext (map_add (evaluatedFrequencyAngle d) z.val.1 u.val.1)
      (map_add (linearCoefficientAngle (2*d)) z.val.2 u.val.2)

private theorem withCorrection_angle (d : ℂ) (z : Pair) :
    withCorrection (pairAngle d z) = evaluatedFrequencyAngle d (withCorrection z) := by
  apply AmplitudeTwo.ext
  · rfl
  · rfl
  · change (2*d)*z.val.1.quadratic+(2*d)*z.val.2.snd = (2*d)*(z.val.1.quadratic+z.val.2.snd)
    exact (mul_add _ _ _).symm

/-- At fixed zeroth and first amplitude, a correction in the quadratic
slot contributes through the same linear evaluator at frequency `2*d`.
The identity holds for independent complex variations in all four inputs. -/
theorem circularCompatibilityRows_quadratic_addition {K : Type*} [Field K]
    (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* ℂ) (d : ℂ)
    (κ τ κInv σ : Second) (k t a s : ℂ) (j : Fin 3) :
    let D := evaluatedFrequencyAngle d
    let E := linearCoefficientAngle (2*d)
    let F := AmplitudeTwo.scalar.comp ι
    (circularCompatibilityRows x y F D (AddMonoidAlgebra.map D)
      ⟨κ.constant,κ.linear,κ.quadratic+k⟩ ⟨τ.constant,τ.linear,τ.quadratic+t⟩
      ⟨κInv.constant,κInv.linear,κInv.quadratic+a⟩ ⟨σ.constant,σ.linear,σ.quadratic+s⟩ j).quadratic =
      (circularCompatibilityRows x y F D (AddMonoidAlgebra.map D) κ τ κInv σ j).quadratic +
      (circularCompatibilityRows x y ((TrivSqZeroExt.inlHom ℂ ℂ).comp ι) E (AddMonoidAlgebra.map E)
        ⟨κ.constant,k⟩ ⟨τ.constant,t⟩ ⟨κInv.constant,a⟩ ⟨σ.constant,s⟩ j).snd := by
  intro D E F
  let C₀ := pairScalar.comp ι
  let A := pairAngle d
  let p := pairInput κ k
  let q := pairInput τ t
  let r := pairInput κInv a
  let z := pairInput σ s
  let h := circularCompatibilityRows x y C₀ A (AddMonoidAlgebra.map A) p q r z j
  have hMap {R : Type} [CommRing R] (f : Pair →+* R) (B : R →+ R)
      (hB : ∀ c, f (A c) = B (f c)) :
      f h = circularCompatibilityRows x y (f.comp C₀) B (AddMonoidAlgebra.map B)
        (f p) (f q) (f r) (f z) j := by
    apply circularCompatibilityRows_map f x y C₀ A B _ _ hB _ p q r z j
    intro P
    ext1 n
    simpa only [coeff_map,coeff_addMonoidAlgebraMap] using hB (P.coeff n)
  have hP : prAmplitude h =
      circularCompatibilityRows x y F D (AddMonoidAlgebra.map D) κ τ κInv σ j :=
    hMap prAmplitude D (fun _ => rfl)
  have hQ : prCorrection h =
      circularCompatibilityRows x y ((TrivSqZeroExt.inlHom ℂ ℂ).comp ι) E (AddMonoidAlgebra.map E)
        ⟨κ.constant,k⟩ ⟨τ.constant,t⟩ ⟨κInv.constant,a⟩ ⟨σ.constant,s⟩ j :=
    hMap prCorrection E (fun _ => rfl)
  have hC : withCorrection h =
      circularCompatibilityRows x y F D (AddMonoidAlgebra.map D)
        ⟨κ.constant,κ.linear,κ.quadratic+k⟩ ⟨τ.constant,τ.linear,τ.quadratic+t⟩
        ⟨κInv.constant,κInv.linear,κInv.quadratic+a⟩ ⟨σ.constant,σ.linear,σ.quadratic+s⟩ j := by
    have hScalar : withCorrection.comp C₀ = F := by
      apply RingHom.ext
      intro c
      apply AmplitudeTwo.ext
      · rfl
      · rfl
      · change (0 : ℂ)+0 = 0
        simp
    rw [← hScalar]
    exact hMap withCorrection D (withCorrection_angle d)
  rw [← hC,← hP,← hQ]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual second Riccati coefficient splits the doubled closure
into the linear response and the canonical quadratic forcing. -/
theorem circularDoubledRows_of_projectedCompatibility
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular)
    (u : ℂˣ) (k t k₂ t₂ σ₁ σ₂ : ℂ) :
    let d := u.val
    let ι := Complex.ofRealHom
    let κ : Second := ⟨1,k,k₂⟩
    let τ : Second := ⟨0,t,t₂⟩
    let σ : Second := ⟨0,σ₁,σ₂⟩
    let D := evaluatedFrequencyAngle d
    (riccatiModeResidual d (x.eta : ℂ) (x.w : ℂ) (x.currentTwo : ℂ) k k₂ t t₂ σ₁ σ₂).coeff 1 = 0 →
    (riccatiModeResidual d (x.eta : ℂ) (x.w : ℂ) (x.currentTwo : ℂ) k k₂ t t₂ σ₁ σ₂).coeff 2 = 0 →
    (∀ j, (circularCompatibilityRows x y (AmplitudeTwo.scalar.comp ι) D (AddMonoidAlgebra.map D)
      κ τ (amplitudeInverse κ 1) σ j).quadratic = 0) →
    ∀ j, circularModeCurvatureColumn x y ι u 2 j*k₂+
      circularModeTorsionColumn x y ι u 2 j*t₂+circularModeForcing x y ι d k t j = 0 := by
  intro d ι κ τ σ D hR₁ hR₂ hRows j
  let a := (x.eta : ℂ)
  let w := (x.w : ℂ)
  let I₂ := (x.currentTwo : ℂ)
  let b := circularModeTilt x ι d k t
  let s := -(2*w*(1-a^4)*k₂+2*a^2*t₂)/(2*d)
  have hd : d ≠ 0 := u.ne_zero
  have hd₂ : 2*d ≠ 0 := mul_ne_zero (by norm_num) hd
  have hb : w*(1+a^4) = 2*a^2*I₂ := by
    change (x.w : ℂ)*(1+(x.eta : ℂ)^4) = 2*(x.eta : ℂ)^2*(x.currentTwo : ℂ)
    exact_mod_cast circularParameters_riccati x hx
  change (riccatiModeResidual d a w I₂ k k₂ t t₂ σ₁ σ₂).coeff 1 = 0 at hR₁
  rw [riccatiMode_linear d a w I₂ k k₂ t t₂ σ₁ σ₂ hb] at hR₁
  have hσ₁ : σ₁ = b.linear := by
    change σ₁ = -(2*w*(1-a^4)*k+2*a^2*t)/d
    apply (eq_div_iff hd).mpr
    linear_combination hR₁
  have hσ₂ : σ₂ = b.quadratic+s := by
    change (riccatiModeResidual d a w I₂ k k₂ t t₂ σ₁ σ₂).coeff 2 = 0 at hR₂
    rw [riccatiMode_quadratic d a w I₂ k k₂ t t₂ σ₁ σ₂ hb] at hR₂
    have hf : (2*d)*b.quadratic = -(w*(σ₁^2+(7*a^4-3)*k^2)-4*a^2*k*t) := by
      change (2*d)*(-(w*(b.linear^2+(7*a^4-3)*k^2)-4*a^2*k*t)/(2*d)) = _
      rw [← hσ₁]
      field_simp [hd]
    have hS : (2*d)*s = -(2*w*(1-a^4)*k₂+2*a^2*t₂) := by
      unfold s
      field_simp [hd]
    apply (mul_left_cancel₀ hd₂)
    rw [mul_add,hf,hS]
    linear_combination hR₂
  let κ₀ : Second := ⟨1,k,0⟩
  let τ₀ : Second := ⟨0,t,0⟩
  let κi₀ := amplitudeInverse κ₀ 1
  have hκ : (⟨κ₀.constant,κ₀.linear,κ₀.quadratic+k₂⟩ : Second) = κ := by
    apply AmplitudeTwo.ext <;> simp [κ,κ₀]
  have hτ : (⟨τ₀.constant,τ₀.linear,τ₀.quadratic+t₂⟩ : Second) = τ := by
    apply AmplitudeTwo.ext <;> simp [τ,τ₀]
  have hInv : (⟨κi₀.constant,κi₀.linear,κi₀.quadratic+(-k₂)⟩ : Second) = amplitudeInverse κ 1 := by
    apply AmplitudeTwo.ext <;> simp [κi₀,κ₀,κ,amplitudeInverse,sub_eq_add_neg]
  have hσ : (⟨b.constant,b.linear,b.quadratic+s⟩ : Second) = σ :=
    AmplitudeTwo.ext rfl hσ₁.symm hσ₂.symm
  have hSplit := circularCompatibilityRows_quadratic_addition x y ι d κ₀ τ₀ κi₀ b k₂ t₂ (-k₂) s j
  rw [hκ,hτ,hInv,hσ] at hSplit
  change (circularCompatibilityRows x y (AmplitudeTwo.scalar.comp ι) D (AddMonoidAlgebra.map D)
    κ τ (amplitudeInverse κ 1) σ j).quadratic = _ at hSplit
  rw [hRows j] at hSplit
  let two : ℝˣ := Units.mk0 (2 : ℝ) (by norm_num)
  let v := (Units.map ι.toMonoidHom two)*u
  have hv : v.val = 2*d := by
    change ι (2 : ℝ)*d = 2*d
    rw [map_ofNat]
  have hMode := circularCompatibilityRows_firstCoefficient x y v k₂ t₂ j
  change (circularCompatibilityRows x y ((TrivSqZeroExt.inlHom ℂ ℂ).comp ι)
    (linearCoefficientAngle v.val) (AddMonoidAlgebra.map (linearCoefficientAngle v.val))
    ⟨1,k₂⟩ ⟨0,t₂⟩ ⟨1,-k₂⟩ ⟨0,-(2*w*(1-a^4)*k₂+2*a^2*t₂)/v.val⟩ j).snd =
    circularModeCurvatureColumn x y ι v 1 j*k₂+circularModeTorsionColumn x y ι v 1 j*t₂ at hMode
  rw [hv] at hMode
  have hK : circularModeCurvatureColumn x y ι u 2 j = circularModeCurvatureColumn x y ι v 1 j :=
    circularLinearFrequencyRows_eval₂_scale x y ι u two 1 0 j
  have hT : circularModeTorsionColumn x y ι u 2 j = circularModeTorsionColumn x y ι v 1 j :=
    circularLinearFrequencyRows_eval₂_scale x y ι u two 0 1 j
  change 0 = circularModeForcing x y ι d k t j+
    (circularCompatibilityRows x y ((TrivSqZeroExt.inlHom ℂ ℂ).comp ι) (linearCoefficientAngle (2*d))
      (AddMonoidAlgebra.map (linearCoefficientAngle (2*d))) ⟨1,k₂⟩ ⟨0,t₂⟩ ⟨1,-k₂⟩ ⟨0,s⟩ j).snd at hSplit
  rw [hK,hT,← hMode,add_comm]
  exact hSplit.symm

private theorem truncate_riccatiModeResidual (d a w I₂ k k₂ t t₂ s s₂ : ℂ) :
    let κ : Second := ⟨1,k,k₂⟩
    let σ : Second := ⟨0,s,s₂⟩
    let τ : Second := ⟨0,t,t₂⟩
    let a₁ := AmplitudeTwo.scalar a*amplitudeInverse κ 1
    AmplitudeTwo.truncate (riccatiModeResidual d a w I₂ k k₂ t t₂ s s₂) =
      evaluatedFrequencyAngle d σ+AmplitudeTwo.scalar w*(1+σ^2+a₁^4)-
        2*a₁^2*(AmplitudeTwo.scalar I₂-τ) := by
  intro κ σ τ a₁
  let T := AmplitudeTwo.truncate (R := ℂ)
  let terms (b c : ℂ) := Polynomial.monomial 1 b+Polynomial.monomial 2 c
  let q := 1+terms (-k) (k^2-k₂)
  have hTerms (b c : ℂ) : T (terms b c) = ⟨0,b,c⟩ := by
    apply AmplitudeTwo.ext <;>
      norm_num [T,terms,Polynomial.coeff_monomial,Polynomial.coeff_add]
  have hC (z : ℂ) : T (Polynomial.C z) = AmplitudeTwo.scalar z := by
    apply AmplitudeTwo.ext <;> norm_num [T,AmplitudeTwo.scalar,Polynomial.coeff_C]
  have hq : T q = amplitudeInverse κ 1 := by
    change T (1+terms (-k) (k^2-k₂)) = _
    rw [map_add,map_one,hTerms]
    apply AmplitudeTwo.ext <;> simp [amplitudeInverse,κ]
  have hD : T (modeDerivative d (terms s s₂)) = evaluatedFrequencyAngle d σ :=
    (AmplitudeTwo.truncate_modeDerivative d (terms s s₂)).trans (by rw [show T (terms s s₂) = σ from hTerms s s₂]; rfl)
  change T (modeDerivative d (terms s s₂)+Polynomial.C w*(1+(terms s s₂)^2+Polynomial.C (a^4)*q^4)-
    Polynomial.C (2*a^2)*(q^2*(Polynomial.C I₂-terms t t₂))) = _
  simp only [map_sub,map_add,map_mul,map_pow,map_one,hD,hTerms,hC,hq]
  have hσ : (⟨0,s,s₂⟩ : Second) = σ := rfl
  have hτ : (⟨0,t,t₂⟩ : Second) = τ := rfl
  rw [hσ,hτ]
  simp only [a₁,map_ofNat,mul_pow]
  ring

/-- The projected retained geometric jet itself supplies the doubled
compatibility, including both Riccati coefficients and the forcing. -/
theorem circularDoubledRows_of_normalizedModalJet
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular)
    (u : ℂˣ) (k t k₂ t₂ : ℂ)
    (q : DiskJetData Second) (hq : q.VanishesBelow 1)
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3)
    (hTilt : ((q.partial 0 1).coeff 0).constant = 0) :
    let d := u.val
    let ι := AmplitudeTwo.scalar.comp Complex.ofRealHom
    let D := evaluatedFrequencyAngle d
    let κ : Second := ⟨1,k,k₂⟩
    let τ : Second := ⟨0,t,t₂⟩
    let P := circularTargets x y ι
    (∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i)) →
    (⟨q,1,κ,τ,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
      RetainedGeometricJet Second).Compatible →
    ∀ j, circularModeCurvatureColumn x y Complex.ofRealHom u 2 j*k₂+
      circularModeTorsionColumn x y Complex.ofRealHom u 2 j*t₂+
      circularModeForcing x y Complex.ofRealHom d k t j = 0 := by
  intro d ι D κ τ P hAngle hRows
  have hD (p r : Second) : D (p*r) = D p*r+p*D r := by
    apply AmplitudeTwo.ext <;> simp [D,evaluatedFrequencyAngle,AmplitudeTwo.angle] <;> ring
  let κInv := amplitudeInverse κ 1
  have hκ : κ*κInv = 1 := amplitudeInverse_correct κ 1 (by simp [κ])
  let a := ι x.eta*κInv
  let σ := a*(q.partial 0 1).coeff 0
  let σ₁ := σ.linear
  let σ₂ := σ.quadratic
  have hσ : σ = ⟨0,σ₁,σ₂⟩ :=
    AmplitudeTwo.ext (by change a.constant*((q.partial 0 1).coeff 0).constant = 0; rw [hTilt,mul_zero]) rfl rfl
  obtain ⟨hLead,hRic⟩ := circularLeading_of_modalJet x y hx ι q D hq hAngle hD κ τ κInv hκ hRows
  change D σ+ι x.w*(1+σ^2+a^4)-2*a^2*(ι x.currentTwo-τ) = 0 at hRic
  have hCompat := circularCompatibilityRows_of_modalJet x y hx ι q D hq hAngle hDegree κ τ κInv σ hκ hLead hRows
  have hR := truncate_riccatiModeResidual d (x.eta : ℂ) (x.w : ℂ) (x.currentTwo : ℂ) k k₂ t t₂ σ₁ σ₂
  change AmplitudeTwo.truncate (riccatiModeResidual d (x.eta : ℂ) (x.w : ℂ) (x.currentTwo : ℂ)
    k k₂ t t₂ σ₁ σ₂) = D ⟨0,σ₁,σ₂⟩+ι x.w*(1+(⟨0,σ₁,σ₂⟩ : Second)^2+a^4)-
      2*a^2*(ι x.currentTwo-τ) at hR
  rw [← hσ,hRic] at hR
  apply circularDoubledRows_of_projectedCompatibility x y hx u k t k₂ t₂ σ₁ σ₂
    (congrArg AmplitudeTwo.linear hR) (congrArg AmplitudeTwo.quadratic hR)
  intro j
  rw [hσ] at hCompat
  exact congrArg (fun z : Fin 3 → Second => (z j).quadratic) hCompat

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

local notation "AngularAt" => boundedAngularAmplitudes (T := 2*Real.pi)

/-- The highest first-order Fourier mode of an actual retained angular
jet supplies its doubled equation at the same quadratic normalization. -/
theorem circularDoubledRows_of_angularProjection
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular) (m : ℤ) (hm : 2 ≤ m)
    (q : RetainedGeometricJet (AngularAt m)) (hq : q.data.VanishesBelow 1)
    (hRows : q.Compatible) (hDegree : ∀ i, (q.data.shape i).totalDegree ≤ 3)
    (hAngle : ∀ (i : Fin 3) (j : Fin 2 →₀ ℕ),
      let p := ((q.data.shape i).coeff j).1
      let v := ((q.data.toroidal i).coeff j).1
      v.constant 0 = 0 ∧
      fourierCoefficientCLM m v.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m p.linear ∧
      fourierCoefficientCLM (2*m) v.quadratic = (2*((m : ℂ)*Complex.I))*
        fourierCoefficientCLM (2*m) p.quadratic)
    (hκ₀ : q.curvature.1.constant 0 = 1) (hτ₀ : q.torsion.1.constant 0 = 0)
    (hTilt : ((q.data.partial 0 1).coeff 0).1.constant 0 = 0) :
    let f := highestFourierAmplitudeHom (T := 2*Real.pi) m (by omega)
    let P := circularTargets x y (AmplitudeTwo.scalar.comp Complex.ofRealHom)
    let d := (m : ℂ)*Complex.I
    let u := Units.mk0 d (mul_ne_zero (Int.cast_ne_zero.mpr (by omega : m ≠ 0)) Complex.I_ne_zero)
    f q.speed = 1 →
    MvPolynomial.map f q.pitch = P.pitch →
    JetEq 2 (MvPolynomial.map f q.jacobian) P.jacobian →
    JetEq 3 (MvPolynomial.map f q.metric) P.metric →
    JetEq 3 (MvPolynomial.map f q.covariantU) P.covariantU →
    JetEq 3 (MvPolynomial.map f q.covariantV) P.covariantV →
    ∀ j, circularModeCurvatureColumn x y Complex.ofRealHom u 2 j*(f q.curvature).quadratic+
      circularModeTorsionColumn x y Complex.ofRealHom u 2 j*(f q.torsion).quadratic+
      circularModeForcing x y Complex.ofRealHom d (f q.curvature).linear (f q.torsion).linear j = 0 := by
  intro f P d u hL hPitch hJ hS hA hC
  let r := q.data.map f
  let k := (f q.curvature).linear
  let t := (f q.torsion).linear
  let k₂ := (f q.curvature).quadratic
  let t₂ := (f q.torsion).quadratic
  have hr : r.VanishesBelow 1 := by
    intro i
    constructor <;> intro j hj
    · simp only [r,DiskJetData.map,coeff_map,(hq i).1 j hj,map_zero]
    · simp only [r,DiskJetData.map,coeff_map,(hq i).2 j hj,map_zero]
  have hDeg (i : Fin 3) : (r.shape i).totalDegree ≤ 3 :=
    (show (MvPolynomial.map f (q.data.shape i)).totalDegree ≤ (q.data.shape i).totalDegree from
      Finset.sup_mono (support_map_subset _ _)).trans (hDegree i)
  have hTilt' : ((r.partial 0 1).coeff 0).constant = 0 := by
    change (((q.data.map f).partial 0 1).coeff 0).constant = 0
    rw [DiskJetData.coeff_map_partial]
    exact hTilt
  have hAngle' (i : Fin 3) : r.toroidal i = AddMonoidAlgebra.map (evaluatedFrequencyAngle d) (r.shape i) := by
    ext1 j
    obtain ⟨h₀,h₁,h₂⟩ := hAngle i j
    simp only [r,DiskJetData.map,coeff_map,coeff_addMonoidAlgebraMap]
    exact AmplitudeTwo.ext h₀ h₁ h₂
  have hκ : f q.curvature = ⟨1,k,k₂⟩ := AmplitudeTwo.ext hκ₀ rfl rfl
  have hτ : f q.torsion = ⟨0,t,t₂⟩ := AmplitudeTwo.ext hτ₀ rfl rfl
  have h := hRows.map f
  change (⟨r,f q.speed,f q.curvature,f q.torsion,MvPolynomial.map f q.pitch,
    MvPolynomial.map f q.covariantU,MvPolynomial.map f q.covariantV,MvPolynomial.map f q.metric,
    MvPolynomial.map f q.jacobian⟩ : RetainedGeometricJet Second).Compatible at h
  rw [hL,hκ,hτ,hPitch] at h
  exact circularDoubledRows_of_normalizedModalJet x y hx u k t k₂ t₂ r hr hDeg hTilt' hAngle'
    (h.replaceTargets P.jacobian P.metric P.covariantU P.covariantV
      (fun j hj => (hJ j hj).symm) (fun j hj => (hS j hj).symm)
      (fun j hj => (hA j hj).symm) (fun j hj => (hC j hj).symm))

end
end GarrenBoozer.Generic
