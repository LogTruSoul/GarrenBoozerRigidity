import GarrenBoozer.Generic.LinearFrequencyExtension
import GarrenBoozer.Generic.FrequencyObstruction

/-! Evaluation and scaling of the quadratic forcing at an actual frequency. -/

namespace GarrenBoozer.Generic

open LaurentPolynomial NearAxis

noncomputable section

variable {K S : Type*} [Field K] [Field S]

def circularModeCurvatureColumn (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* S) (d : Sˣ) (scale : K) (j : Fin 3) : S :=
  LaurentPolynomial.eval₂ ι d (circularLinearFrequencyRows x y scale 1 0 j)

def circularModeTorsionColumn (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* S) (d : Sˣ) (scale : K) (j : Fin 3) : S :=
  LaurentPolynomial.eval₂ ι d (circularLinearFrequencyRows x y scale 0 1 j)

def circularModeTilt (x : CircularParameters K) (ι : K →+* S) (d k t : S) : AmplitudeTwo S :=
  let a := ι x.eta
  let w := ι x.w
  let σ := -(2*w*(1-a^4)*k+2*a^2*t)/d
  ⟨0,σ,-(w*(σ^2+(7*a^4-3)*k^2)-4*a^2*k*t)/(2*d)⟩

def circularModeForcing (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* S) (d k t : S) (j : Fin 3) : S :=
  let κ : AmplitudeTwo S := ⟨1,k,0⟩
  let τ : AmplitudeTwo S := ⟨0,t,0⟩
  let D := evaluatedFrequencyAngle d
  (circularCompatibilityRows x y (AmplitudeTwo.scalar.comp ι) D (AddMonoidAlgebra.map D)
    κ τ (amplitudeInverse κ 1) (circularModeTilt x ι d k t) j).quadratic

private def scaleAmplitudeTwo (amp : S) : AmplitudeTwo S →+* AmplitudeTwo S where
  toFun p := ⟨p.constant,amp*p.linear,amp^2*p.quadratic⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp <;> ring
  map_mul' _ _ := by ext <;> simp <;> ring

theorem circularModeForcing_homogeneous (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* S) (d amp k t : S) (j : Fin 3) :
    circularModeForcing x y ι d (amp*k) (amp*t) j=amp^2*circularModeForcing x y ι d k t j := by
  let F := scaleAmplitudeTwo amp
  let D := evaluatedFrequencyAngle d
  let κ : AmplitudeTwo S := ⟨1,k,0⟩
  let τ : AmplitudeTwo S := ⟨0,t,0⟩
  let P := AmplitudeTwo.scalar.comp ι
  have hD (p : AmplitudeTwo S) : F (D p)=D (F p) := by
    ext <;> simp [F,D,scaleAmplitudeTwo,evaluatedFrequencyAngle,AmplitudeTwo.angle] <;> ring
  have hA (p : DiskPolynomial (AmplitudeTwo S)) :
      MvPolynomial.map F (AddMonoidAlgebra.map D p) = AddMonoidAlgebra.map D (MvPolynomial.map F p) := by
    apply MvPolynomial.ext
    intro a
    simp only [MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply]
    exact hD (p.coeff a)
  have hP : F.comp P=P := by ext v <;> simp [F,P,scaleAmplitudeTwo,AmplitudeTwo.scalar]
  have hκ : F κ=⟨1,amp*k,0⟩ := by ext <;> simp [F,κ,scaleAmplitudeTwo]
  have hτ : F τ=⟨0,amp*t,0⟩ := by ext <;> simp [F,τ,scaleAmplitudeTwo]
  have hInv : F (amplitudeInverse κ 1)=amplitudeInverse (F κ) 1 := by
    ext <;> simp [F,κ,scaleAmplitudeTwo,amplitudeInverse] <;> ring
  have hTilt : F (circularModeTilt x ι d k t)=circularModeTilt x ι d (amp*k) (amp*t) := by
    ext <;> simp [F,scaleAmplitudeTwo,circularModeTilt,div_eq_mul_inv] <;> ring
  have h := circularCompatibilityRows_map F x y P D D (AddMonoidAlgebra.map D)
    (AddMonoidAlgebra.map D) hD hA κ τ (amplitudeInverse κ 1) (circularModeTilt x ι d k t) j
  rw [hP,hInv,hκ,hτ,hTilt] at h
  exact (congrArg AmplitudeTwo.quadratic h).symm

private theorem circularCanonicalRowsRaw_eval₂ (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* S) (d : Sˣ) (j : Fin 3) :
    LaurentPolynomial.eval₂ ι d (circularCanonicalRowsRaw x y j).quadratic =
      circularModeForcing x y ι d.val
        (d.val^2*circularModeTorsionColumn x y ι d 1 0) (d.val^2*(-circularModeCurvatureColumn x y ι d 1 0)) j := by
  let E := LaurentPolynomial.eval₂ ι d
  let F := amplitudeMap E
  let D := evaluatedFrequencyAngle (T (R:=K) 1)
  let D' := evaluatedFrequencyAngle d.val
  let κ : AmplitudeTwo (LaurentPolynomial K) := ⟨1,circularCanonicalCurvature x y,0⟩
  let τ : AmplitudeTwo (LaurentPolynomial K) := ⟨0,circularCanonicalTorsion x y,0⟩
  let σ : AmplitudeTwo (LaurentPolynomial K) := ⟨0,circularCanonicalTiltFirst x y,circularCanonicalTiltSecond x y⟩
  let k := d.val^2*circularModeTorsionColumn x y ι d 1 0
  let t := d.val^2*(-circularModeCurvatureColumn x y ι d 1 0)
  have hD₁ : E (T 1)=d.val := by simpa only [Nat.cast_one,pow_one] using LaurentPolynomial.eval₂_T_n ι d 1
  have hD₂ : E (T 2)=d.val^2 := LaurentPolynomial.eval₂_T_n ι d 2
  have hDinv : E (T (-1))=d.val⁻¹ := by
    simpa only [Nat.cast_one,pow_one,Units.val_inv_eq_inv_val] using LaurentPolynomial.eval₂_T_neg_n ι d 1
  have hD (p : AmplitudeTwo (LaurentPolynomial K)) : F (D p)=D' (F p) := by
    ext <;> simp [F,D,D',amplitudeMap,evaluatedFrequencyAngle,AmplitudeTwo.angle,hD₁,map_ofNat] <;> ring
  have hA (p : DiskPolynomial (AmplitudeTwo (LaurentPolynomial K))) :
      MvPolynomial.map F (AddMonoidAlgebra.map D p) = AddMonoidAlgebra.map D' (MvPolynomial.map F p) := by
    apply MvPolynomial.ext
    intro a
    simp only [MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply]
    exact hD (p.coeff a)
  have hP : F.comp (AmplitudeTwo.scalar.comp C)=AmplitudeTwo.scalar.comp ι := by
    ext a <;> simp [F,E,amplitudeMap,AmplitudeTwo.scalar,LaurentPolynomial.eval₂_C]
  have hk : E (circularCanonicalCurvature x y)=k := by
    rw [circularCanonicalCurvature,E.map_mul,hD₂]
    rfl
  have ht : E (circularCanonicalTorsion x y)=t := by
    rw [circularCanonicalTorsion,E.map_neg,E.map_mul,hD₂]
    simp only [t,circularModeCurvatureColumn,E,mul_neg]
  have hκ : F κ=⟨1,k,0⟩ := by ext <;> simp [F,κ,amplitudeMap,hk]
  have hτ : F τ=⟨0,t,0⟩ := by ext <;> simp [F,τ,amplitudeMap,ht]
  have hInv : F (amplitudeInverse κ 1)=amplitudeInverse (F κ) 1 := by
    ext <;> simp [F,κ,amplitudeMap,amplitudeInverse]
  have hC (a : K) : E (C a)=ι a := LaurentPolynomial.eval₂_C ι d a
  have hσ₁ : E (circularCanonicalTiltFirst x y)=(circularModeTilt x ι d.val k t).linear := by
    simp only [circularCanonicalTiltFirst,E.map_neg,E.map_add,E.map_mul,hDinv,hC,hk,ht,
      map_mul,map_ofNat,map_pow,map_sub,map_one,circularModeTilt,div_eq_mul_inv]
    ring
  have hσ₂ : E (circularCanonicalTiltSecond x y)=(circularModeTilt x ι d.val k t).quadratic := by
    unfold circularCanonicalTiltSecond
    simp only [E.map_neg,E.map_add,E.map_sub,E.map_mul,E.map_pow,hDinv,hk,ht,hσ₁,hC,
      map_mul,map_ofNat,map_pow,map_sub,map_inv₀,
      circularModeTilt,div_eq_mul_inv,mul_inv]
    ring
  have hσ : F σ=circularModeTilt x ι d.val k t := by ext <;> simp [F,σ,amplitudeMap,hσ₁,hσ₂,circularModeTilt]
  have h := circularCompatibilityRows_map F x y (AmplitudeTwo.scalar.comp C) D D'
    (AddMonoidAlgebra.map D) (AddMonoidAlgebra.map D') hD hA κ τ (amplitudeInverse κ 1) σ j
  rw [hP,hInv,hκ,hτ,hσ] at h
  exact congrArg AmplitudeTwo.quadratic h

theorem circularCanonicalObstructionRaw_eval₂ (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* S) (d : Sˣ) :
    LaurentPolynomial.eval₂ ι d (circularCanonicalObstructionRaw x y) =
      Pressure.detThree ![circularModeCurvatureColumn x y ι d 2,circularModeTorsionColumn x y ι d 2,
        circularModeForcing x y ι d.val (d.val^2*circularModeTorsionColumn x y ι d 1 0)
          (d.val^2*(-circularModeCurvatureColumn x y ι d 1 0))] := by
  simp only [circularCanonicalObstructionRaw,Pressure.detThree,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one',
    map_add,map_sub,map_mul,circularCanonicalRowsRaw_eval₂ x y ι d,circularModeCurvatureColumn,circularModeTorsionColumn]
  ring

theorem circularSignedLinearMinor_eval₂ (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* S) (d : Sˣ) (j : Fin 3) :
    LaurentPolynomial.eval₂ ι d (circularSignedLinearMinor x y 1 j) =
      circularModeTorsionColumn x y ι d 1 0*circularModeCurvatureColumn x y ι d 1 j-
      circularModeCurvatureColumn x y ι d 1 0*circularModeTorsionColumn x y ι d 1 j := by
  simp only [circularSignedLinearMinor,circularModeTorsionColumn,circularModeCurvatureColumn,map_sub,map_mul]

/-- The quotient-norm condition rules out any nontrivial first-mode kernel
that has a doubled-mode correction. The polarization theorem also handles
vanishing of both entries of the first row. -/
theorem CircularFrequencyChart.toroidalMode_rigidity (chart : CircularFrequencyChart)
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular) (n : ℕ)
    (hDegree : (chart.modulus x y 1).natDegree=n+1) (h₀ : (chart.modulus x y 1).coeff 0 ≠ 0)
    (hn : chart.canonicalCoordinateDet x y hx n h₀ ≠ 0) (m : ℤ) (hm : m ≠ 0) (k t k₂ t₂ : ℂ) :
    let d := (m:ℂ)*Complex.I
    let u := Units.mk0 d (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero)
    let U := circularModeCurvatureColumn x y Complex.ofRealHom u 1
    let V := circularModeTorsionColumn x y Complex.ofRealHom u 1
    let U₂ := circularModeCurvatureColumn x y Complex.ofRealHom u 2
    let V₂ := circularModeTorsionColumn x y Complex.ofRealHom u 2
    let F := circularModeForcing x y Complex.ofRealHom d
    (∀ j : Fin 3, U j*k+V j*t=0) →
    (∀ j : Fin 3, U₂ j*k₂+V₂ j*t₂+F k t j=0) → k=0 ∧ t=0 := by
  intro d u U V U₂ V₂ F h₁ h₂
  by_contra hAmplitude
  have hnontrivial : k ≠ 0 ∨ t ≠ 0 := by tauto
  have hv := signed_minors_at_linear_kernel U V k t hnontrivial h₁
  have hmodes (j : Fin 3) : LaurentPolynomial.eval₂ Complex.ofRealHom u (circularSignedLinearMinor x y 1 j)=0 := by
    rw [circularSignedLinearMinor_eval₂]
    exact hv j
  have hQ := chart.canonicalCoordinateDet_excludes_toroidalMode x y hx n hDegree h₀ hn m hm hmodes
  rw [← circularCanonicalObstructionRaw_eq x y hx,circularCanonicalObstructionRaw_eval₂] at hQ
  exact hAmplitude (twoOrder_obstruction_of_canonical_det U V U₂ V₂ F d
    (circularModeForcing_homogeneous x y Complex.ofRealHom d) hQ k t k₂ t₂ h₁ h₂)

end

end GarrenBoozer.Generic
