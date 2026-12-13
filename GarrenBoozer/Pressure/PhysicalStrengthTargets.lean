import GarrenBoozer.Pressure.PhysicalAngularProfiles
import GarrenBoozer.Pressure.CubicStrengthMode
import GarrenBoozer.NearAxis.CubicTargetPerturbation
import GarrenBoozer.Vacuum.ChartFamilyBounds

namespace GarrenBoozer.Pressure

open Geometry NearAxis MvPolynomial Filter
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

local notation "Angle" => AddCircle (2*Real.pi)
local notation "U" => uniformTraceFunctions (X := Angle)

def freezeAngle (δ₀ : ℝ) : U δ₀ →+* U δ₀ where
  toFun f := ⟨fun δ => ContinuousMap.const Angle (f.val δ 0), by
    let c : ℂ →L[ℝ] C(Angle,ℂ) := ContinuousLinearMap.const ℝ Angle
    let L := c.comp (ContinuousMap.evalCLM ℝ (0 : Angle))
    exact L.contDiff.contDiffAt.comp δ₀ (show ContDiffAt ℝ 2 f.val δ₀ from f.property)⟩
  map_zero' := Subtype.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)
  map_one' := Subtype.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)

private theorem evaluate_frozen (δ₀ δ : ℝ) (θ : Angle) (p : DiskPolynomial (U δ₀)) :
    MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) (MvPolynomial.map (freezeAngle δ₀) p) =
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (0 : Angle)) p := by
  rw [MvPolynomial.map_map]
  rfl

/-- Choose the normalized reference polynomial on the frozen
meridian using just the coefficients required by its residual. -/
theorem frozenAngularProfile_of_referenceJet {δ₀ : ℝ} {n : ℕ}
    (p : DiskPolynomial (U δ₀)) (p₀ : DiskPolynomial ℂ)
    (h : JetEq n (MvPolynomial.map (parameterTraceEvaluation δ₀ δ₀ (0 : Angle)) p) p₀) :
    let old := MvPolynomial.map (uniformParameterAmplitudeHom δ₀) (MvPolynomial.map (freezeAngle δ₀) p)
    let new := replaceAngularReference old p₀
    JetEq n new old ∧ CircularReferenceProfile new (MvPolynomial.map AmplitudeTwo.scalar p₀) ∧
      ∀ e, new.coeff e ∈ constantBackgroundAmplitudes (2*Real.pi) := by
  intro old new
  let pFrozen := MvPolynomial.map (freezeAngle δ₀) p
  have hFreeze : ∀ᶠ δ in 𝓝 δ₀, ∀ θ : Angle,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) pFrozen =
        MvPolynomial.map (parameterTraceEvaluation δ₀ δ 0) pFrozen :=
    Eventually.of_forall (fun δ θ => by
      dsimp only [pFrozen]
      rw [evaluate_frozen,evaluate_frozen])
  have hRef := circularReferenceProfile_of_uniform_trace pFrozen _ hFreeze rfl
  have hJ : JetEq n (MvPolynomial.map angularReferenceValue old) p₀ := by
    change JetEq n (MvPolynomial.map angularReferenceValue
      (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) pFrozen)) p₀
    dsimp only [pFrozen]
    rw [angularReferenceValue_of_uniformPolynomial,evaluate_frozen]
    exact h
  exact ⟨replaceAngularReference_jetEq hJ,
    circularReferenceProfile_replaceAngularReference hRef.axisymmetric,
    replaceAngularReference_background p₀ (circularProfile_background_of_uniform_evaluations pFrozen hFreeze)⟩

private theorem frozen_parameterAmplitude {δ₀ : ℝ} (v : U δ₀) (θ : Angle) :
    amplitudeTraceEvaluation θ (uniformParameterAmplitudeHom δ₀ (freezeAngle δ₀ v)) =
      amplitudeTraceEvaluation 0 (uniformParameterAmplitudeHom δ₀ v) := by
  let w := freezeAngle δ₀ v
  have h1 := uniformParameterAmplitude_evaluation (show ContDiffAt ℝ 2 w.val δ₀ from w.property) θ
  have h2 := uniformParameterAmplitude_evaluation (show ContDiffAt ℝ 2 v.val δ₀ from v.property) (0 : Angle)
  exact h1.trans h2.symm

/-- If the reference strength and its first variation are QA, removing
the fixed meridian leaves a pure second-variation strength jet. -/
theorem physicalStrengthDifference_pureQuadratic {δ₀ : ℝ}
    (bp : DiskPolynomial (U δ₀))
    (h₀ : ∀ e (θ : Angle), ((MvPolynomial.map (uniformParameterAmplitudeHom δ₀) bp).coeff e).constant θ =
      ((MvPolynomial.map (uniformParameterAmplitudeHom δ₀) bp).coeff e).constant 0)
    (h₁ : ∀ e (θ : Angle), ((MvPolynomial.map (uniformParameterAmplitudeHom δ₀) bp).coeff e).linear θ =
      ((MvPolynomial.map (uniformParameterAmplitudeHom δ₀) bp).coeff e).linear 0) :
    let f := uniformParameterAmplitudeHom (X := Angle) δ₀
    let z := MvPolynomial.map f (bp-MvPolynomial.map (freezeAngle δ₀) bp)
    ∀ e, (z.coeff e).constant = 0 ∧ (z.coeff e).linear = 0 := by
  intro f z e
  let v := bp.coeff e
  have hz : z.coeff e = f v-f (freezeAngle δ₀ v) := by
    simp only [z,v,coeff_map,coeff_sub,map_sub]
  rw [hz]
  constructor <;> apply ContinuousMap.ext <;> intro θ
  · have he := congrArg AmplitudeTwo.constant (frozen_parameterAmplitude v θ)
    have h := h₀ e θ
    rw [coeff_map] at h
    change (f v).constant θ-(f (freezeAngle δ₀ v)).constant θ = 0
    rw [show (f (freezeAngle δ₀ v)).constant θ = (f v).constant 0 from he,h,sub_self]
  · have he := congrArg AmplitudeTwo.linear (frozen_parameterAmplitude v θ)
    have h := h₁ e θ
    rw [coeff_map] at h
    change (f v).linear θ-(f (freezeAngle δ₀ v)).linear θ = 0
    rw [show (f (freezeAngle δ₀ v)).linear θ = (f v).linear 0 from he,h,sub_self]

/-- The zeroth and first coefficients of the uniform jet are the
physical Taylor coefficient and its actual parameter derivative. -/
theorem physicalStrengthCoefficient_amplitudes {δ₀ : ℝ}
    (b : ℝ → Vec3 ℝ → ℝ) (bp : DiskPolynomial (U δ₀))
    (hBp : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : Angle)) bp =
        MvPolynomial.map Complex.ofRealHom (diskTaylor (b δ ∘ transverseSlice φ) 3))
    (e : Fin 2 →₀ ℕ) (φ : ℝ) :
    let F δ := (diskTaylor (b δ ∘ transverseSlice φ) 3).coeff e
    let c := (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) bp).coeff e
    c.constant (φ : Angle) = (F δ₀ : ℂ) ∧ c.linear (φ : Angle) = ((deriv F δ₀ : ℝ) : ℂ) ∧
      c.quadratic (φ : Angle) = (↑(iteratedDeriv 2 F δ₀ / 2 : ℝ) : ℂ) := by
  intro F c
  let v := bp.coeff e
  let E : C(Angle,ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ (φ : Angle)
  have hv : ContDiffAt ℝ 2 v.val δ₀ := v.property
  have he : (fun δ => E (v.val δ)) =ᶠ[𝓝 δ₀] fun δ => (F δ : ℂ) := by
    filter_upwards [hBp] with δ hδ
    have h := congrArg (fun p : DiskPolynomial ℂ => p.coeff e) (hδ φ)
    rw [coeff_map,coeff_map] at h
    change parameterTraceEvaluation δ₀ δ (φ : Angle) v = Complex.ofRealHom (F δ)
    exact h
  have hF : ContDiffAt ℝ 2 F δ₀ := by
    let K := Complex.reCLM.comp E
    have hK : ContDiffAt ℝ 2 (fun δ => K (v.val δ)) δ₀ :=
      K.contDiff.contDiffAt.comp δ₀ hv
    apply hK.congr_of_eventuallyEq
    filter_upwards [he] with δ hδ
    exact (congrArg Complex.re hδ).symm
  have hc : c = uniformParameterAmplitudeHom δ₀ v := by simp only [c,v,coeff_map]
  rw [hc]
  refine ⟨?_,?_,?_⟩
  · change (uniformParameterAmplitudeHom δ₀ v).constant (φ : Angle) = _
    exact he.eq_of_nhds
  · change E (deriv v.val δ₀) = _
    rw [← deriv_continuousTraceApply E (hv.differentiableAt (by norm_num)),he.deriv_eq]
    exact deriv_continuousTraceApply Complex.ofRealCLM (hF.differentiableAt (by norm_num))
  · change E ((1/2 : ℝ) • iteratedDeriv 2 v.val δ₀) = _
    rw [map_smul,← secondDeriv_continuousTraceApply E hv,he.iteratedDeriv_eq 2]
    have hs := secondDeriv_continuousTraceApply Complex.ofRealCLM hF
    change iteratedDeriv 2 (fun δ => (F δ : ℂ)) δ₀ = ((iteratedDeriv 2 F δ₀ : ℝ) : ℂ) at hs
    rw [hs]
    simp [Complex.real_smul,div_eq_mul_inv,mul_comm]

/-- The measured coefficient uses the second parameter derivative
divided by two before taking its toroidal Fourier coefficient. -/
theorem physicalCubicMode_eq_geometricAngularMode {δ₀ : ℝ}
    (b : ℝ → Vec3 ℝ → ℝ) (bp : DiskPolynomial (U δ₀))
    (hBp : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : Angle)) bp =
        MvPolynomial.map Complex.ofRealHom (diskTaylor (b δ ∘ transverseSlice φ) 3))
    (m : ℤ) (j : Fin 4) :
    let c := (transverseCoefficient (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) bp)
      (3-j.val) j.val).quadratic
    fourierCoefficientCLM (2*m) c = Vacuum.geometricAngularMode (2*m) (fun φ =>
      iteratedDeriv 2 (fun δ => transverseCoefficient (diskTaylor (b δ ∘ transverseSlice φ) 3)
        (3-j.val) j.val) δ₀/2) := by
  apply Vacuum.traceMode_eq_geometricAngularMode
  intro φ
  exact (physicalStrengthCoefficient_amplitudes b bp hBp
    (Finsupp.single 0 (3-j.val)+Finsupp.single 1 j.val) φ).2.2

/-- A real physical angular coefficient at the negative mode is the
conjugate of the coefficient at the positive mode. -/
theorem geometricAngularMode_neg (m : ℤ) (p : ℝ → ℝ) :
    Vacuum.geometricAngularMode (-m) p = Complex.conjLIE (Vacuum.geometricAngularMode m p) := by
  unfold Vacuum.geometricAngularMode
  apply fourierCoeff_neg_of_real
  intro θ
  obtain ⟨φ,hφ,rfl⟩ := AddCircle.eq_coe_Ico θ
  rw [AddCircle.liftIco_zero_coe_apply hφ]
  simp

private theorem uniform_jetEq {δ₀ : ℝ} {n : ℕ} (p q : DiskPolynomial (U δ₀))
    (h : ∀ᶠ δ in 𝓝 δ₀, ∀ θ : Angle,
      JetEq n (MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) p)
        (MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) q)) :
    JetEq n (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) p)
      (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) q) := by
  have hv := uniformAmplitude_polynomialJet_of_pointwise (p-q) (n := n) (by
    filter_upwards [h] with δ hδ θ j hj
    simp only [map_sub,coeff_sub,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,hδ θ j hj,sub_self])
  intro j hj
  have h := hv j hj
  simpa only [map_sub,coeff_sub,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,sub_eq_zero] using h

/-- The metric weight has the same parameter regularity as the
axis profiles and is two at the normalized reference. -/
theorem physicalStrengthWeight_of_axis_profiles {δ₀ : ℝ} {g b₀ : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g δ₀) (hb : ContDiffAt ℝ 2 b₀ δ₀)
    (hg₀ : g δ₀ = 1) (hb₀ : b₀ δ₀ = 1) :
    ∃ w : U δ₀,
      (∀ δ θ, parameterTraceEvaluation δ₀ δ θ w = (2*(g δ)^2*(b₀ δ)⁻¹^3 : ℝ)) ∧
      (∀ m, 0 ≤ m → uniformParameterAmplitudeHom δ₀ w ∈
        boundedAngularAmplitudes (T := 2*Real.pi) m) ∧
      (uniformParameterAmplitudeHom δ₀ w).constant 0 = 2 := by
  let weightAt (δ : ℝ) := 2*(g δ)^2*(b₀ δ)⁻¹^3
  let c : ℂ →L[ℝ] C(Angle,ℂ) := ContinuousLinearMap.const ℝ Angle
  let L := c.comp Complex.ofRealCLM
  have hReg : ContDiffAt ℝ 2 weightAt δ₀ := by
    have hInv := hb.inv (show b₀ δ₀ ≠ 0 by rw [hb₀]; exact one_ne_zero)
    exact (contDiffAt_const.mul (hg.pow 2)).mul (hInv.pow 3)
  let w : U δ₀ := ⟨L ∘ weightAt,L.contDiff.contDiffAt.comp δ₀ hReg⟩
  let p := uniformParameterAmplitudeHom δ₀ w
  have hAmp θ := uniformParameterAmplitudeHom_angleIndependent w 0
    (Eventually.of_forall (fun _ _ => rfl)) θ
  refine ⟨w,fun _ _ => rfl,fun m hm => ⟨fun θ => congrArg AmplitudeTwo.constant (hAmp θ),?_⟩,?_⟩
  · intro n hn
    have hn₀ : n ≠ 0 := by
      intro h
      subst n
      exact hn (Finset.mem_Icc.mpr ⟨by omega,hm⟩)
    exact fourierCoefficient_angleIndependent n hn₀ p.linear
      (fun θ => congrArg AmplitudeTwo.linear (hAmp θ))
  · change (weightAt δ₀ : ℂ) = 2
    norm_num [weightAt,hg₀,hb₀]

/-- Compare the exact angular targets with the same family on the
reference meridian. If the strength is QA through degree two and
the retained radial covector is angularly constant, only the cubic
metric target can change. The formula keeps the physical axis scalars
throughout the deformation. -/
theorem physicalAngularTargets_of_quadratic_qa {δ₀ : ℝ}
    {ι I G : ℝ → ℝ → ℝ} {β b : ℝ → Vec3 ℝ → ℝ} {B₀ : ℝ → ℝ} (a : ℝ)
    (R : Fin 4 → DiskPolynomial (U δ₀)) (bp : DiskPolynomial (U δ₀)) (weight : U δ₀)
    (hEval : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ, ∀ j,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : Angle)) (R j) =
        MvPolynomial.map Complex.ofRealHom
          (boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) φ a j))
    (hBp : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : Angle)) bp =
        MvPolynomial.map Complex.ofRealHom (diskTaylor (b δ ∘ transverseSlice φ) 3))
    (hWeight : ∀ᶠ δ in 𝓝 δ₀, ∀ θ : Angle,
      parameterTraceEvaluation δ₀ δ θ weight =
        (2*(G δ 0)^2*(b δ (transverseSlice 0 0))⁻¹^3 : ℝ))
    (hβ : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      diskTaylor (β δ ∘ transverseSlice φ) 2 = diskTaylor (β δ ∘ transverseSlice 0) 2)
    (hb : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      diskTaylor (b δ ∘ transverseSlice φ) 2 = diskTaylor (b δ ∘ transverseSlice 0) 2) :
    let f := uniformParameterAmplitudeHom (X := Angle) δ₀
    let P j := MvPolynomial.map f (R j)
    let Q j := MvPolynomial.map f (MvPolynomial.map (freezeAngle δ₀) (R j))
    let z := MvPolynomial.map f (bp-MvPolynomial.map (freezeAngle δ₀) bp)
    (∀ j, CircularReferenceProfile (Q j)
      (MvPolynomial.map (AmplitudeTwo.scalar.comp
        (parameterTraceEvaluation δ₀ δ₀ (0 : Angle))) (R j))) ∧
    JetEq 2 (P 0) (Q 0) ∧ JetEq 3 (P 1) (Q 1-C (f weight)*z) ∧
    JetEq 3 (P 2) (Q 2) ∧ JetEq 3 (P 3) (Q 3) ∧ JetEq 2 z 0 := by
  intro f P Q z
  let R₀ j := MvPolynomial.map (freezeAngle δ₀) (R j)
  let Z := bp-MvPolynomial.map (freezeAngle δ₀) bp
  have hPoint (δ φ : ℝ)
      (hβδ : diskTaylor (β δ ∘ transverseSlice φ) 2 = diskTaylor (β δ ∘ transverseSlice 0) 2)
      (hbδ : diskTaylor (b δ ∘ transverseSlice φ) 2 = diskTaylor (b δ ∘ transverseSlice 0) 2) :
      let T t := boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) t a
      let D := diskTaylor (b δ ∘ transverseSlice φ) 3-diskTaylor (b δ ∘ transverseSlice 0) 3
      JetEq 2 (T φ 0) (T 0 0) ∧
      JetEq 3 (T φ 1) (T 0 1-C (2*(G δ 0)^2*(b δ (transverseSlice 0 0))⁻¹^3)*D) ∧
      JetEq 3 (T φ 2) (T 0 2) ∧ JetEq 3 (T φ 3) (T 0 3) ∧ JetEq 2 D 0 := by
    intro T D
    have hD : VanishesBelow 3 D := by
      intro e he
      change (_-_ : DiskPolynomial ℝ).coeff e = 0
      rw [coeff_sub,sub_eq_zero,← truncate_jetEq 2 _ e (by omega),
        ← truncate_jetEq 2 (diskTaylor (b δ ∘ transverseSlice 0) 3) e (by omega),
        truncate_diskTaylor _ (by decide : 2 ≤ 3),truncate_diskTaylor _ (by decide : 2 ≤ 3),hbδ]
    have hAxis : b δ (transverseSlice φ 0) = b δ (transverseSlice 0 0) := by
      have h := congrArg (fun p : DiskPolynomial ℝ => p.coeff 0) hbδ
      simpa only [diskTaylor_coeff_zero,Function.comp_apply] using h
    let r := fun q : ℝ => B₀ δ*q/2
    let f₂ (f : ℝ → ℝ) := iteratedDerivWithin 1 (f ∘ r) (Set.Icc 0 a) 0
    let f₄ (f : ℝ → ℝ) := iteratedDerivWithin 2 (f ∘ r) (Set.Icc 0 a) 0/2
    have he := boozerTargets_cubic_perturbation (B₀ δ) (ι δ 0) (f₂ (ι δ)) (f₂ (I δ))
      (f₄ (I δ)) (G δ 0) (f₂ (G δ)) (f₄ (G δ)) (b δ (transverseSlice 0 0))⁻¹
      (diskTaylor (β δ ∘ transverseSlice 0) 2) (diskTaylor (b δ ∘ transverseSlice 0) 3) D hD
    have hNew : diskTaylor (b δ ∘ transverseSlice 0) 3+D =
        diskTaylor (b δ ∘ transverseSlice φ) 3 := by dsimp [D]; abel
    have hFormula (t : ℝ) :
        boozerTargetsFromRadialCoefficients (B₀ δ) (ι δ 0) (f₂ (ι δ)) (f₂ (I δ))
          (f₄ (I δ)) (G δ 0) (f₂ (G δ)) (f₄ (G δ)) (b δ (transverseSlice t 0))⁻¹
          (diskTaylor (β δ ∘ transverseSlice t) 2) (diskTaylor (b δ ∘ transverseSlice t) 3) =
          T t := boozerTargetsFromRadialCoefficients_actual (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) t a
    have hφ := hFormula φ
    rw [hAxis,hβδ] at hφ
    dsimp only at he
    rw [hNew,hFormula 0,hφ] at he
    exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2,fun e he => by
      rw [hD e (by omega),AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]⟩
  have hRows : ∀ᶠ δ in 𝓝 δ₀, ∀ θ : Angle,
      let g := parameterTraceEvaluation δ₀ δ θ
      JetEq 2 (MvPolynomial.map g (R 0)) (MvPolynomial.map g (R₀ 0)) ∧
      JetEq 3 (MvPolynomial.map g (R 1)) (MvPolynomial.map g (R₀ 1-C weight*Z)) ∧
      JetEq 3 (MvPolynomial.map g (R 2)) (MvPolynomial.map g (R₀ 2)) ∧
      JetEq 3 (MvPolynomial.map g (R 3)) (MvPolynomial.map g (R₀ 3)) ∧
      JetEq 2 (MvPolynomial.map g Z) 0 := by
    filter_upwards [hEval,hBp,hWeight,hβ,hb] with δ hδ hp hw hβδ hbδ θ
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    have h0 : (0 : Angle) = ((0 : ℝ) : Angle) := rfl
    have hz : MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : Angle)) Z =
        MvPolynomial.map Complex.ofRealHom
          (diskTaylor (b δ ∘ transverseSlice φ) 3-diskTaylor (b δ ∘ transverseSlice 0) 3) := by
      simp only [Z,map_sub,evaluate_frozen,h0,hp]
    dsimp only
    simp only [R₀,map_sub,map_mul,map_C,evaluate_frozen,hz,h0,hδ,hw]
    obtain ⟨hJ,hS,hU,hV,hD⟩ := hPoint δ φ (hβδ φ) (hbδ φ)
    have castRow {n : ℕ} {p q : DiskPolynomial ℝ} (h : JetEq n p q) :
        JetEq n (MvPolynomial.map Complex.ofRealHom p) (MvPolynomial.map Complex.ofRealHom q) := by
      intro e he
      simp only [coeff_map,h e he]
    refine ⟨castRow hJ,?_,castRow hU,castRow hV,?_⟩
    have he := castRow hS
    rw [map_sub,map_mul,map_C,map_sub] at he
    exact he
    simpa only [map_zero,map_sub] using castRow hD
  refine ⟨?_,uniform_jetEq _ _ (hRows.mono (fun δ hδ θ => (hδ θ).1)),?_,
    uniform_jetEq _ _ (hRows.mono (fun δ hδ θ => (hδ θ).2.2.1)),
    uniform_jetEq _ _ (hRows.mono (fun δ hδ θ => (hδ θ).2.2.2.1)),
    uniformAmplitude_polynomialJet_of_pointwise Z (hRows.mono (fun δ hδ θ => (hδ θ).2.2.2.2))⟩
  · intro j
    apply circularReferenceProfile_of_uniform_trace
    · exact Eventually.of_forall (fun δ θ => by rw [evaluate_frozen,evaluate_frozen])
    · rw [← MvPolynomial.map_map,evaluate_frozen,MvPolynomial.map_map]
  · have he := uniform_jetEq _ _ (hRows.mono (fun δ hδ θ => (hδ θ).2.1))
    change JetEq 3 (P 1) (MvPolynomial.map f (R₀ 1-C weight*Z)) at he
    rw [map_sub,map_mul,map_C] at he
    exact he

/-- Subtracting the fixed meridian changes only the angle-independent
part of the strength variation. Both selected nonzero Fourier modes
remain the measured coefficients on the original magnetic labels. -/
theorem physicalStrengthDifference_mode {δ₀ : ℝ} (m : ℤ) (hm : m ≠ 0)
    (bp : DiskPolynomial (U δ₀)) (e : Fin 2 →₀ ℕ) :
    let f := uniformParameterAmplitudeHom (X := Angle) δ₀
    let b := (MvPolynomial.map f bp).coeff e
    let z := (MvPolynomial.map f (bp-MvPolynomial.map (freezeAngle δ₀) bp)).coeff e
    highestFourierAmplitude m z =
      ⟨0,fourierCoefficientCLM m b.linear,fourierCoefficientCLM (2*m) b.quadratic⟩ := by
  intro f b z
  let F := freezeAngle δ₀ (bp.coeff e)
  let c := f F
  have hz : z = b-c := by
    simp only [z,b,c,F,coeff_map,coeff_sub,map_sub]
  have hConst θ := uniformParameterAmplitudeHom_angleIndependent F 0
    (Eventually.of_forall (fun _ _ => rfl)) θ
  have hLinear : ∀ θ : Angle, c.linear θ = c.linear 0 :=
    fun θ => congrArg AmplitudeTwo.linear (hConst θ)
  have hQuadratic : ∀ θ : Angle, c.quadratic θ = c.quadratic 0 :=
    fun θ => congrArg AmplitudeTwo.quadratic (hConst θ)
  rw [hz]
  apply AmplitudeTwo.ext
  · change b.constant 0-c.constant 0 = 0
    exact sub_self _
  · change fourierCoefficientCLM m (b.linear-c.linear) = _
    rw [map_sub,fourierCoefficient_angleIndependent m hm _ hLinear,sub_zero]
  · change fourierCoefficientCLM (2*m) (b.quadratic-c.quadratic) = _
    rw [map_sub,fourierCoefficient_angleIndependent (2*m) (by omega) _ hQuadratic,sub_zero]

/-- Identify the four coefficients used by the cubic RMS bound with
the actual second parameter coefficients at toroidal frequency 2m. -/
theorem physicalDoubledCubicStrength_eq_fourier {δ₀ : ℝ} (m : ℤ) (hm : 0 < m)
    (bp : DiskPolynomial (U δ₀))
    (z : DiskPolynomial (boundedAngularAmplitudes (T := 2*Real.pi) m))
    (hz : MvPolynomial.map (boundedAngularAmplitudes (T := 2*Real.pi) m).subtype z =
      MvPolynomial.map (uniformParameterAmplitudeHom δ₀)
        (bp-MvPolynomial.map (freezeAngle δ₀) bp)) (j : Fin 4) :
    doubledCubicStrength (MvPolynomial.map (highestFourierAmplitudeHom m hm.le) z) j =
      fourierCoefficientCLM (2*m)
        (transverseCoefficient (MvPolynomial.map (uniformParameterAmplitudeHom δ₀) bp)
          (3-j.val) j.val).quadratic := by
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 (3-j.val)+Finsupp.single 1 j.val
  have h := congrArg (fun p : DiskPolynomial (AngularAmplitude (2*Real.pi)) => p.coeff e) hz
  rw [coeff_map] at h
  have hMode := physicalStrengthDifference_mode m hm.ne' bp e
  have hQuad := congrArg AmplitudeTwo.quadratic hMode
  change (highestFourierAmplitude m
      ((MvPolynomial.map (uniformParameterAmplitudeHom δ₀)
        (bp-MvPolynomial.map (freezeAngle δ₀) bp)).coeff e)).quadratic = _ at hQuad
  rw [← h] at hQuad
  change ((MvPolynomial.map (highestFourierAmplitudeHom m hm.le) z).coeff e).quadratic = _
  rw [coeff_map]
  exact hQuad

/-- A prescribed first-order QA strength jet has zero first-mode
correction even when its second variation breaks QA. -/
theorem physicalStrengthDifference_firstProjection {δ₀ : ℝ} (m : ℤ) (hm : m ≠ 0)
    (bp : DiskPolynomial (U δ₀))
    (z : DiskPolynomial (constantBackgroundAmplitudes (2*Real.pi)))
    (hz : MvPolynomial.map (constantBackgroundAmplitudes (2*Real.pi)).subtype z =
      MvPolynomial.map (uniformParameterAmplitudeHom δ₀)
        (bp-MvPolynomial.map (freezeAngle δ₀) bp))
    (hLinear : ∀ e : Fin 2 →₀ ℕ, e.degree ≤ 3 →
      fourierCoefficientCLM m ((MvPolynomial.map (uniformParameterAmplitudeHom δ₀) bp).coeff e).linear = 0) :
    JetEq 3 (MvPolynomial.map (firstFourierAmplitudeHom m) z) 0 := by
  intro e he
  have h := congrArg (fun p : DiskPolynomial (AngularAmplitude (2*Real.pi)) => p.coeff e) hz
  rw [coeff_map] at h
  have hMode := physicalStrengthDifference_mode m hm bp e
  change highestFourierAmplitude m
    ((MvPolynomial.map (uniformParameterAmplitudeHom δ₀)
      (bp-MvPolynomial.map (freezeAngle δ₀) bp)).coeff e) = _ at hMode
  rw [← h,hLinear e he] at hMode
  rw [coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  apply TrivSqZeroExt.ext
  · exact congrArg AmplitudeTwo.constant hMode
  · exact congrArg AmplitudeTwo.linear hMode

end

end GarrenBoozer.Pressure
