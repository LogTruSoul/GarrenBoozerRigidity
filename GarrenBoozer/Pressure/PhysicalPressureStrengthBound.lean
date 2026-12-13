import GarrenBoozer.Pressure.CircularStrengthProfileBound
import GarrenBoozer.Pressure.CubicDualNorm

namespace GarrenBoozer.Pressure

open Geometry NearAxis MvPolynomial Filter AddCircle
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

local notation "Angle" => AddCircle (2*Real.pi)
local notation "A" => AngularAmplitude (2*Real.pi)
local notation "U" => uniformTraceFunctions (X := Angle)
local notation "Refs" => constantBackgroundAmplitudes (2*Real.pi)

/-- The two physical cubic RMS bounds for one retained angular jet
assembled from exact chart traces and the normalized reference
meridian. The strength coefficients are taken at the original labels. -/
theorem pressure_cubicBounds_of_physicalStrengthTraces {δ₀ : ℝ}
    {ι I G : ℝ → ℝ → ℝ} {β b : ℝ → Vec3 ℝ → ℝ} {B₀ : ℝ → ℝ}
    (c t a : ℝ) (m : ℤ) (hm : 2 ≤ m) (F Gdisp : ℂ)
    (q : DiskJetData A) (L κ τ : A) (hGeo : CircularPhysicalShape q L κ τ)
    (W bp : DiskPolynomial (U δ₀)) (R : Fin 4 → DiskPolynomial (U δ₀))
    (hComp : let f := uniformParameterAmplitudeHom (X := Angle) δ₀
      (⟨q,L,κ,τ,MvPolynomial.map f W,MvPolynomial.map f (R 2),MvPolynomial.map f (R 3),
        MvPolynomial.map f (R 1),MvPolynomial.map f (R 0)⟩ : RetainedGeometricJet A).Compatible)
    (hL₁ : ∀ θ : Angle, L.linear θ = L.linear 0) (hL₂ : ∀ θ : Angle, L.quadratic θ = L.quadratic 0)
    (hκ : supportedWithin m κ.linear) (hτ : supportedWithin m τ.linear)
    (hNonzero : fourierCoefficientCLM m κ.linear ≠ 0 ∨ fourierCoefficientCLM m τ.linear ≠ 0)
    (hDisplacement : let x := (m : ℝ)^2
      fourierCoefficientCLM m κ.linear = ((x-1 : ℝ) : ℂ)*F ∧
      fourierCoefficientCLM m τ.linear = ((m : ℂ)*Complex.I)*((1-x : ℝ) : ℂ)*Gdisp)
    (hPitchConst : ∀ᶠ δ in 𝓝 δ₀, ∀ θ : Angle,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ θ) W =
        MvPolynomial.map (parameterTraceEvaluation δ₀ δ 0) W)
    (hPitchRef : MvPolynomial.map (AmplitudeTwo.scalar.comp (parameterTraceEvaluation δ₀ δ₀ (0 : Angle))) W =
      circularPressureModalPitch c)
    (J₀ S₀ U₀ V₀ : DiskPolynomial ℂ)
    (hRef : let E := parameterTraceEvaluation δ₀ δ₀ (0 : Angle)
      JetEq 2 (MvPolynomial.map E (R 0)) J₀ ∧ JetEq 3 (MvPolynomial.map E (R 1)) S₀ ∧
      JetEq 3 (MvPolynomial.map E (R 2)) U₀ ∧ JetEq 3 (MvPolynomial.map E (R 3)) V₀)
    (hJ₀ : MvPolynomial.map AmplitudeTwo.scalar J₀ = circularPressureModalJacobian c)
    (hS₀ : MvPolynomial.map AmplitudeTwo.scalar S₀ = circularPressureModalMetric c t)
    (hU₀ : MvPolynomial.map AmplitudeTwo.scalar U₀ = circularPressureModalCovariantU c)
    (hV₀ : MvPolynomial.map AmplitudeTwo.scalar V₀ = circularPressureModalCovariantV c)
    (hEval : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ, ∀ j,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : Angle)) (R j) =
        MvPolynomial.map Complex.ofRealHom
          (boozerGeometricTargetsTaylor (ι δ) (I δ) (G δ) (β δ) (b δ) (B₀ δ) φ a j))
    (hBp : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      MvPolynomial.map (parameterTraceEvaluation δ₀ δ (φ : Angle)) bp =
        MvPolynomial.map Complex.ofRealHom (diskTaylor (b δ ∘ transverseSlice φ) 3))
    (hβ : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      diskTaylor (β δ ∘ transverseSlice φ) 2 = diskTaylor (β δ ∘ transverseSlice 0) 2)
    (hb : ∀ᶠ δ in 𝓝 δ₀, ∀ φ : ℝ,
      diskTaylor (b δ ∘ transverseSlice φ) 2 = diskTaylor (b δ ∘ transverseSlice 0) 2)
    (hGReg : ContDiffAt ℝ 2 (fun δ => G δ 0) δ₀) (hG₀ : G δ₀ 0 = 1)
    (hBReg : ContDiffAt ℝ 2 (fun δ => b δ (transverseSlice 0 0)) δ₀)
    (hB₀ : b δ₀ (transverseSlice 0 0) = 1)
    (hConst : ∀ φ : ℝ, diskTaylor (b δ₀ ∘ transverseSlice φ) 3 = diskTaylor (b δ₀ ∘ transverseSlice 0) 3)
    (hLinear : ∀ e (φ : ℝ), deriv (fun δ => (diskTaylor (b δ ∘ transverseSlice φ) 3).coeff e) δ₀ =
      deriv (fun δ => (diskTaylor (b δ ∘ transverseSlice 0) 3).coeff e) δ₀) :
    let x := (m : ℝ)^2
    let z (j : Fin 4) := Vacuum.geometricAngularMode (2*m) (fun φ =>
      iteratedDeriv 2 (fun δ => transverseCoefficient (diskTaylor (b δ ∘ transverseSlice φ) 3)
        (3-j.val) j.val) δ₀/2)
    (Complex.normSq F+Complex.normSq Gdisp)^2*pressureUnitSquaredCost c x ≤ strengthSq z ∧
      (Complex.normSq F)^2*pressureRadialSquaredCost c x ≤ strengthSq z := by
  intro x z
  let f : U δ₀ →+* A := uniformParameterAmplitudeHom (X := Angle) δ₀
  let old (j : Fin 4) : DiskPolynomial A := MvPolynomial.map f (R j)
  let frozen (j : Fin 4) : DiskPolynomial A :=
    MvPolynomial.map f (MvPolynomial.map (freezeAngle δ₀) (R j))
  let diff : DiskPolynomial A := MvPolynomial.map f (bp-MvPolynomial.map (freezeAngle δ₀) bp)
  obtain ⟨w,hwEval,hwBound,hwRef⟩ := physicalStrengthWeight_of_axis_profiles hGReg hBReg hG₀ hB₀
  let weight : boundedAngularAmplitudes (T := 2*Real.pi) m := ⟨f w,hwBound m (by omega)⟩
  obtain ⟨_,hJ,hS,hU,hV,hDiff⟩ := physicalAngularTargets_of_quadratic_qa a R bp w
    hEval hBp (Eventually.of_forall hwEval) hβ hb
  have hPure := physicalStrengthDifference_pureQuadratic bp (by
    intro e θ
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [show (0 : Angle) = ((0 : ℝ) : Angle) from rfl,
      (physicalStrengthCoefficient_amplitudes b bp hBp e φ).1,
      (physicalStrengthCoefficient_amplitudes b bp hBp e 0).1]
    exact congrArg (fun p : DiskPolynomial ℝ => (p.coeff e : ℂ)) (hConst φ)) (by
    intro e θ
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [show (0 : Angle) = ((0 : ℝ) : Angle) from rfl,
      (physicalStrengthCoefficient_amplitudes b bp hBp e φ).2.1,
      (physicalStrengthCoefficient_amplitudes b bp hBp e 0).2.1,hLinear e φ])
  have hd : VanishesBelow 3 diff := by
    intro e he
    simpa only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using hDiff e (by omega)
  let J := replaceAngularReference (frozen 0) J₀
  let S := replaceAngularReference (frozen 1) S₀
  let U' := replaceAngularReference (frozen 2) U₀
  let V := replaceAngularReference (frozen 3) V₀
  obtain ⟨hj,hjRef,hjBack⟩ := frozenAngularProfile_of_referenceJet (R 0) J₀ hRef.1
  obtain ⟨hs,hsRef,hsBack⟩ := frozenAngularProfile_of_referenceJet (R 1) S₀ hRef.2.1
  obtain ⟨hu,huRef,huBack⟩ := frozenAngularProfile_of_referenceJet (R 2) U₀ hRef.2.2.1
  obtain ⟨hv,hvRef,hvBack⟩ := frozenAngularProfile_of_referenceJet (R 3) V₀ hRef.2.2.2
  change JetEq 3 S (frozen 1) at hs
  change JetEq 3 (old 1) (frozen 1-C (f w)*diff) at hS
  have hMetric : JetEq 3 (S-C (f w)*diff) (old 1) := by
    intro e he
    rw [coeff_sub,hs e he,hS e he,coeff_sub]
  let r : RetainedGeometricJet A :=
    ⟨q,L,κ,τ,MvPolynomial.map f W,U',V,S-C (f w)*diff,J⟩
  have hComp' : r.Compatible :=
    hComp.replaceTargets J (S-C (f w)*diff) U' V
      (hj.trans (fun e he => (hJ e he).symm)) hMetric
      (hu.trans (fun e he => (hU e he).symm)) (hv.trans (fun e he => (hV e he).symm))
  have hBack : r.CoefficientsIn Refs := by
    refine ⟨hGeo.shapeBackground,hGeo.derivativeBackground,
      fun θ => (hGeo.speedBackground θ).trans (hGeo.speedBackground 0).symm,
      fun θ => (hGeo.curvatureBackground θ).trans (hGeo.curvatureBackground 0).symm,
      fun θ => (hGeo.torsionBackground θ).trans (hGeo.torsionBackground 0).symm,
      circularProfile_background_of_uniform_evaluations W hPitchConst,
      huBack,hvBack,?_,hjBack⟩
    intro e
    change (S-C (f w)*diff).coeff e ∈ Refs
    rw [coeff_sub,coeff_C_mul]
    exact (Refs).sub_mem (hsBack e) ((Refs).mul_mem weight.property.1 (by
      intro θ
      rw [(hPure e).1]
      rfl))
  have hW := circularReferenceProfile_of_uniform_trace W _ hPitchConst hPitchRef
  rw [hJ₀] at hjRef
  rw [hS₀] at hsRef
  rw [hU₀] at huRef
  rw [hV₀] at hvRef
  obtain ⟨hLin,Z,hZ,hBound⟩ := pressure_cubic_cost_of_circular_strength_profile c t m hm r
    hComp' hGeo hBack hL₁ hL₂ hκ hτ hW huRef hvRef hjRef S diff weight hsRef hsBack
    (fun _ _ => rfl) hd hPure hwRef hNonzero
  have hz : doubledCubicStrength
      (MvPolynomial.map (highestFourierAmplitudeHom (T := 2*Real.pi) m (by omega)) Z) = z := by
    funext j
    exact (physicalDoubledCubicStrength_eq_fourier m (by omega) bp Z hZ j).trans
      (physicalCubicMode_eq_geometricAngularMode b bp hBp m j)
  rw [hz] at hBound
  let d := (m : ℂ)*Complex.I
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx : 4 ≤ x := by dsimp [x]; nlinarith
  have hdNorm : Complex.normSq d = x := by
    simp [d,x,Complex.normSq_apply] <;> ring
  have hd₂ : d^2 = ((-x : ℝ) : ℂ) := by
    simp only [d,mul_pow,Complex.I_sq,x,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_intCast] <;> ring
  obtain ⟨hn,hr⟩ := pressure_resonant_displacement_normalization c x t d
    (fourierCoefficientCLM m κ.linear) (fourierCoefficientCLM m τ.linear) F Gdisp hx hdNorm hd₂
    hDisplacement.1 hDisplacement.2 hNonzero hLin
  rw [hn]
  exact ⟨hBound,by rw [← hr]; exact hBound⟩

/-- Real-mode restoration preserves the poloidal norm. -/
theorem strengthSq_conj (z : Coefficients) :
    strengthSq (fun j => Complex.conjLIE (z j)) = strengthSq z := by
  rw [strengthSq_coordinates,strengthSq_coordinates,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four,cubicCoordinates,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im] <;> ring

/-- The physically measured inequalities for the negative mode are
equivalent to the inequalities for its positive conjugate mode. -/
theorem physicalCubicBounds_neg_iff (c x : ℝ) (m : ℤ)
    (F G : ℝ → ℝ) (B : Fin 4 → ℝ → ℝ) :
    let k n := Complex.normSq (Vacuum.geometricAngularMode n F)
    let t n := Complex.normSq (Vacuum.geometricAngularMode n G)
    let strength n := strengthSq (fun j => Vacuum.geometricAngularMode (2*n) (B j))
    ((k (-m)+t (-m))^2*pressureUnitSquaredCost c x ≤ strength (-m) ∧
      k (-m)^2*pressureRadialSquaredCost c x ≤ strength (-m)) ↔
    ((k m+t m)^2*pressureUnitSquaredCost c x ≤ strength m ∧
      k m^2*pressureRadialSquaredCost c x ≤ strength m) := by
  intro k t strength
  have hk : k (-m) = k m := by simp [k,geometricAngularMode_neg]
  have ht : t (-m) = t m := by simp [t,geometricAngularMode_neg]
  have hs : strength (-m) = strength m := by
    change strengthSq (fun j => Vacuum.geometricAngularMode (2*(-m)) (B j)) =
      strengthSq (fun j => Vacuum.geometricAngularMode (2*m) (B j))
    simp only [mul_neg,geometricAngularMode_neg,strengthSq_conj]
  rw [hk,ht,hs]

/-- A proof for highest positive frequencies yields the corresponding
statement for every signed physical mode. Real conjugation preserves
the guide spectrum and the squared strength and displacement norms. -/
theorem physicalCubicBounds_of_positiveModes (c : ℝ)
    (F G : ℝ → ℝ) (B : Fin 4 → ℝ → ℝ) :
    let k n := Vacuum.geometricAngularMode n F
    let t n := Vacuum.geometricAngularMode n G
    let q n := strengthSq (fun j => Vacuum.geometricAngularMode (2*n) (B j))
    let cost n := (Complex.normSq (k n)+Complex.normSq (t n))^2*
        pressureUnitSquaredCost c ((n : ℝ)^2) ≤ q n ∧
      (Complex.normSq (k n))^2*pressureRadialSquaredCost c ((n : ℝ)^2) ≤ q n
    (∀ n : ℤ, 2 ≤ n → (∀ p : ℤ, p ∉ Finset.Icc (-n) n → k p = 0 ∧ t p = 0) →
      k n ≠ 0 ∨ t n ≠ 0 → cost n) →
    ∀ m : ℤ, 2 ≤ m.natAbs → (∀ p : ℤ, p ∉ Finset.Icc (-|m|) |m| → k p = 0 ∧ t p = 0) →
      k m ≠ 0 ∨ t m ≠ 0 → cost m := by
  intro k t q cost hPositive m hm hSupport hNonzero
  by_cases hp : 2 ≤ m
  · exact hPositive m hp (by simpa only [abs_of_nonneg (by omega : 0 ≤ m)] using hSupport) hNonzero
  · have hm' : 2 ≤ -m := by omega
    have hSupport' : ∀ p : ℤ, p ∉ Finset.Icc (-(-m)) (-m) → k p = 0 ∧ t p = 0 := by
      simpa only [abs_of_nonpos (by omega : m ≤ 0)] using hSupport
    have hNonzero' : k (-m) ≠ 0 ∨ t (-m) ≠ 0 := by
      have he (p : ℝ → ℝ) (h : Vacuum.geometricAngularMode m p ≠ 0) :
          Vacuum.geometricAngularMode (-m) p ≠ 0 := by
        rw [geometricAngularMode_neg]
        intro hz
        exact h (Complex.conjLIE.injective (hz.trans (map_zero _).symm))
      exact hNonzero.imp (he F) (he G)
    have hr := hPositive (-m) hm' hSupport' hNonzero'
    apply (physicalCubicBounds_neg_iff c ((m : ℝ)^2) m F G B).1
    simpa only [cost,Int.cast_neg,neg_sq] using hr

end

end GarrenBoozer.Pressure
