import GarrenBoozer.Generic.LinearQuadraticCurlOne

/-! The subleading first-row trace, expressed in terms of the
inverse-curvature-rescaled free binormal quadratic. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def circularQuadraticFreeWeightedTraceZero (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) : K :=
  let h := circularFrequencyQuadraticFree x y s k t
  frequencyLinear 0 h-k*frequencyBase h

theorem circularLinearFrequencyFirstRow_next_top (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    (circularLinearFrequencyRows x y s k t 0).coeff 1 =
      2*s*x.eta⁻¹*circularQuadraticFreeWeightedTraceZero x y s k t := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let σ := baseFrequencyInput 0 (-(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s) (-1) (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let b := σ*c
  let D := constantBaseFrequencyAngle s
  let θ := AddMonoidAlgebra.map D (M := Fin 2 →₀ ℕ)
  let q := circularFrequencyQuadraticParticular x y s k t
  let h := circularFrequencyQuadraticFree x y s k t
  let F := circularFrequencyQuadraticCurl x y s k t
  let d := 2*b*constantBaseFrequencyOfScalar x.w-D c
  have hQ : q = circularParticularStep 1 constantBaseFrequencyOfScalar
      (leadingPlanarEllipse a b c (D a) (D b) (D c)) θ κ τ κInv c P :=
    circularFrequencyQuadraticParticular_eq x y s k t
  have hRow : circularConstantBaseLinearRows x y s k t 0 =
      transverseCoefficient F 1 0+2*(c*D h+d*h) := by
    change circularCompatibilityRows x y constantBaseFrequencyOfScalar D θ κ τ κInv σ 0 = _
    unfold circularCompatibilityRows
    dsimp only [Matrix.cons_val_zero]
    rw [← hQ]
    rfl
  have hF : frequencyLinear 1 (transverseCoefficient F 1 0) = 0 := by
    have h := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 1 0)
      (circularFrequencyQuadraticRawCurl_trace_one x y s k t hs ha)
    have he : Finsupp.single (1:Fin 2) 1 ≠ Finsupp.single 0 1 := by
      intro h
      have hh := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
      simp at hh
    simp only [transverseCoefficient,Finsupp.single_zero,zero_add,add_zero,coeff_diskFrequencyLinear,vPoly,
      C_mul_X_eq_monomial,coeff_monomial,ite_eq_right he] at h
    simpa only [transverseCoefficient,Finsupp.single_zero,add_zero] using h
  have hc₀ : frequencyBase c = x.eta⁻¹ := by
    change frequencyBaseHom c = _
    rw [show c = κ*constantBaseFrequencyOfScalar x.eta⁻¹ from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase κ*frequencyBase (constantBaseFrequencyOfScalar x.eta⁻¹) = _
    rw [frequencyBase_input,frequencyBase_ofScalar,one_mul]
  have hc₁ : frequencyLinear 1 c = 0 := by simp [c,κ,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar]
  have hcz : frequencyLinear 0 c = x.eta⁻¹*k := by
    simp [c,κ,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar,frequencyBase_ofScalar]
  have hb₀ : frequencyBase b = 0 := by
    change frequencyBaseHom b = _
    rw [show b = σ*c from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase σ*frequencyBase c = _
    rw [frequencyBase_input,zero_mul]
  have hb₁ : frequencyLinear 1 b = 0 := by
    simp [b,σ,frequencyLinear_mul,frequencyLinear_input,frequencyBase_input]
  have hD₀ (u : constantBaseFrequencies K) : frequencyBase (D u) = 0 :=
    congrArg TrivSqZeroExt.fst (frequencyTrace_angle s u 1)
  have hD₁ (u : constantBaseFrequencies K) : frequencyLinear 1 (D u) = s*frequencyLinear 0 u :=
    congrArg TrivSqZeroExt.snd (frequencyTrace_angle s u 1)
  have hd₀ : frequencyBase d = 0 := by
    have hsub (u v : constantBaseFrequencies K) : frequencyBase (u-v) = frequencyBase u-frequencyBase v :=
      (frequencyBaseHom (K:=K)).toAddMonoidHom.map_sub u v
    have hmul (u v : constantBaseFrequencies K) : frequencyBase (u*v) = frequencyBase u*frequencyBase v :=
      (frequencyBaseHom (K:=K)).map_mul u v
    change frequencyBase (2*b*constantBaseFrequencyOfScalar x.w-D c) = _
    rw [hsub,hmul,hmul,hD₀,hb₀,mul_zero,zero_mul,sub_zero]
  have hTwo : frequencyLinear 1 (2 : constantBaseFrequencies K) = 0 := LinearDegreeLE.nat 0 2 1 (by decide)
  have hTwo₀ : frequencyBase (2 : constantBaseFrequencies K) = 2 := map_ofNat (frequencyBaseHom (K:=K)) 2
  have hd₁ : frequencyLinear 1 d = -(s*(x.eta⁻¹*k)) := by
    simp only [d,frequencyLinear_sub,frequencyLinear_mul,frequencyLinear_ofScalar,hTwo,hb₁,hD₁,hcz,mul_zero,zero_mul,
      zero_add,add_zero,zero_sub]
  rw [← circularConstantBaseLinearRows_coe,hRow]
  change frequencyLinear 1 (transverseCoefficient F 1 0+2*(c*D h+d*h)) = _
  rw [frequencyLinear_add,hF,zero_add,frequencyLinear_mul,hTwo,hTwo₀,mul_zero,add_zero,frequencyLinear_add,
    frequencyLinear_mul,hc₀,hc₁,hD₀,hD₁,zero_mul,add_zero,frequencyLinear_mul,hd₀,hd₁,zero_mul,zero_add]
  simp only [circularQuadraticFreeWeightedTraceZero]
  ring

end

end GarrenBoozer.Generic
