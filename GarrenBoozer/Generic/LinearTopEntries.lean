import GarrenBoozer.Generic.LinearMinorSupport

/-! Leading frequency coefficients of the compensated rows. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

theorem circularFrequencyQuadraticFree_trace_one (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) :
    frequencyLinear 1 (circularFrequencyQuadraticFree x y s k t) =
      (x.eta*(2*x.w)⁻¹)*
        frequencyLinear 1 (transverseCoefficient (circularFrequencyQuadraticCurl x y s k t) 0 1) := by
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let f := a*constantBaseFrequencyOfScalar ((2*x.w)⁻¹)
  have hκ : LinearDegreeLE 0 κInv := baseFrequencyInput_degree 1 (-k) 0 (by decide)
  have hf : LinearDegreeLE 0 f := ((LinearDegreeLE.scalar _ _).mul hκ).mul (LinearDegreeLE.scalar _ _)
  have hf₀ : frequencyBase f = x.eta*(2*x.w)⁻¹ := by
    change frequencyBaseHom f = _
    rw [show f = (constantBaseFrequencyOfScalar x.eta*κInv)*constantBaseFrequencyOfScalar ((2*x.w)⁻¹) from rfl,
      (frequencyBaseHom (K:=K)).map_mul,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase (constantBaseFrequencyOfScalar x.eta)*frequencyBase κInv*
      frequencyBase (constantBaseFrequencyOfScalar ((2*x.w)⁻¹)) = _
    rw [frequencyBase_ofScalar,frequencyBase_ofScalar,show frequencyBase κInv = 1 from frequencyBase_input _ _ _ _,
      mul_one]
  change frequencyLinear 1 (_*f) = _
  rw [frequencyLinear_mul,hf₀,hf 1 (by decide),mul_zero,zero_add,mul_comm]

set_option maxHeartbeats 550000 in
theorem circularLinearFrequencyFirstRow_top (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    (circularLinearFrequencyRows x y s k t 0).coeff 2 =
      s^2*(2*x.w*(2*x.eta^4-1)/x.eta*k-x.eta*t)+
      2*x.eta⁻¹*s*frequencyLinear 1 (circularFrequencyQuadraticFree x y s k t) := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let σ₀ := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s
  let σ := baseFrequencyInput 0 σ₀ (-1) (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let b := σ*c
  let D := constantBaseFrequencyAngle s
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) := AddMonoidAlgebra.map D
  let q := circularFrequencyQuadraticParticular x y s k t
  let F := circularFrequencyQuadraticCurl x y s k t
  let h := circularFrequencyQuadraticFree x y s k t
  let b₀ := 2*b*constantBaseFrequencyOfScalar x.w-D c
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hQ : q = circularParticularStep 1 constantBaseFrequencyOfScalar
      (leadingPlanarEllipse a b c (D a) (D b) (D c)) θ κ τ κInv c P :=
    circularFrequencyQuadraticParticular_eq x y s k t
  have hR : circularConstantBaseLinearRows x y s k t 0 =
      transverseCoefficient F 1 0+2*(c*D h+b₀*h) := by
    change circularCompatibilityRows x y constantBaseFrequencyOfScalar D θ κ τ κInv σ 0 = _
    unfold circularCompatibilityRows
    dsimp only [Matrix.cons_val_zero]
    rw [← hQ]
    rfl
  have hκ : LinearDegreeLE 0 κ := baseFrequencyInput_degree 1 k 0 (by decide)
  have hc : LinearDegreeLE 0 c := hκ.mul (LinearDegreeLE.scalar _ _)
  have hσ : LinearDegreeLE (-1) σ := baseFrequencyInput_degree 0 σ₀ (-1) (by decide)
  have hb : LinearDegreeLE 0 b := (hσ.mono (by decide)).mul hc
  have hb₁ : LinearDegreeLE 1 b₀ := (((LinearDegreeLE.nat 1 2).mul (hb.mono (by decide))).mul
    (LinearDegreeLE.scalar _ _)).sub (hc.angle s)
  have hh : LinearDegreeLE 1 h := circularFrequencyQuadraticFree_degree x y s k t hs ha h2
  have hCbase : frequencyBase c = x.eta⁻¹ := by
    change frequencyBaseHom c = _
    rw [show c = κ*constantBaseFrequencyOfScalar x.eta⁻¹ from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase κ*frequencyBase (constantBaseFrequencyOfScalar x.eta⁻¹) = _
    simp [κ,frequencyBase_input,frequencyBase_ofScalar]
  have hRaw : frequencyLinear 2 (transverseCoefficient F 1 0) =
      s^2*(2*x.w*(2*x.eta^4-1)/x.eta*k-x.eta*t) := by
    have hF := circularFrequencyQuadraticRawCurl_trace_two x y s k t hs ha h2
    change diskFrequencyLinear 2 F = _ at hF
    have hCoeff := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 1 0) hF
    simp only [transverseCoefficient,coeff_diskFrequencyLinear,Finsupp.single_zero,add_zero,
      uPoly,C_mul_X_eq_monomial,coeff_monomial,ite_eq_left rfl,ite_true] at hCoeff
    simpa only [transverseCoefficient,Finsupp.single_zero,add_zero] using hCoeff
  have hAngular : frequencyLinear 2 (D h) = s*frequencyLinear 1 h :=
    congrArg TrivSqZeroExt.snd (frequencyTrace_angle s h 2)
  have hMul : frequencyLinear 2 (c*D h) = x.eta⁻¹*s*frequencyLinear 1 h := by
    rw [frequencyLinear_mul,hCbase,hAngular,hc 2 (by decide),mul_zero,add_zero,mul_assoc]
  have hOther : frequencyLinear 2 (b₀*h) = 0 := (hb₁.mul hh) 2 (by decide)
  have hTwo : frequencyLinear 2 (2:constantBaseFrequencies K) = 0 :=
    LinearDegreeLE.nat 0 2 2 (by decide)
  have hTwoBase : frequencyBase (2 : constantBaseFrequencies K) = 2 :=
    map_ofNat (frequencyBaseHom (K:=K)) 2
  rw [← circularConstantBaseLinearRows_coe]
  change frequencyLinear 2 (circularConstantBaseLinearRows x y s k t 0) = _
  rw [hR,frequencyLinear_add,frequencyLinear_mul,frequencyLinear_add,hRaw,hMul,hOther,hTwo,hTwoBase,
    add_zero,mul_zero,add_zero]
  ring

end

end GarrenBoozer.Generic
