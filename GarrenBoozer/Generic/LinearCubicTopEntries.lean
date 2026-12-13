import GarrenBoozer.Generic.LinearQuadraticCurlOne

/-! Exact degree-four coefficients obtained from the third-order
covariant curl and its binormal compensation. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

theorem circularCubicCurlFourScalars_closed (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    circularCubicCurlFourScalars x y s k t =
      (s^4*(-(12*x.eta^4*x.w^2-3*x.w^2-1)/(3*x.w)*k+(7*x.eta^4-4)/(6*x.eta^2)*t),
       s^4*((3*x.eta^4*x.w^2-3*x.w^2+1)/(3*x.eta^4*x.w)*k+2*(x.eta^4-1)/(3*x.eta^6)*t)) := by
  simp only [circularCubicCurlFourScalars,circularCubicNormalThreeScalars,circularCubicTangentTwoScalars,
    circularFrequencyQuadraticFree_trace_one_exact x y s k t hs ha hw]
  apply Prod.ext <;> dsimp only
  · have h2 : (2 : K) ≠ 0 := by norm_num
    have h3 : (3 : K) ≠ 0 := by norm_num
    have h6 : (6 : K) ≠ 0 := by norm_num
    field_simp [ha,hw,h2,h3,h6]
    ring
  · have h2 : (2 : K) ≠ 0 := by norm_num
    have h3 : (3 : K) ≠ 0 := by norm_num
    have h6 : (6 : K) ≠ 0 := by norm_num
    field_simp [ha,hw,h2,h3,h6]
    ring

private theorem transverseCoefficient_diagonal_quadratic (A B : K) :
    transverseCoefficient (C A*uPoly^2+C B*vPoly^2) 2 0 = A ∧
    transverseCoefficient (C A*uPoly^2+C B*vPoly^2) 0 2 = B := by
  have h : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := by
    intro he
    have he' := congrArg (fun d : Fin 2 →₀ ℕ => d 0) he
    simp at he'
  simp only [transverseCoefficient,Finsupp.single_zero,add_zero,zero_add,uPoly,vPoly,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,C_mul_X_pow_eq_monomial,coeff_monomial,ite_true,ite_eq_right h,ite_eq_right h.symm] <;>
    trivial

theorem circularFrequencyCubicCurl_diagonal_trace_four (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    let F := circularFrequencyCubicCurl x y s k t
    frequencyLinear 4 (transverseCoefficient F 2 0) =
      s^4*(-(12*x.eta^4*x.w^2-3*x.w^2-1)/(3*x.w)*k+(7*x.eta^4-4)/(6*x.eta^2)*t) ∧
    frequencyLinear 4 (transverseCoefficient F 0 2) =
      s^4*((3*x.eta^4*x.w^2-3*x.w^2+1)/(3*x.eta^4*x.w)*k+2*(x.eta^4-1)/(3*x.eta^6)*t) := by
  intro F
  have hF := circularFrequencyCubicCurl_trace_four_exact x y s k t hs ha
  dsimp only at hF
  rw [circularCubicCurlFourScalars_closed x y s k t hs ha hw] at hF
  have hU := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 2 0) hF
  have hV := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 0 2) hF
  rw [(transverseCoefficient_diagonal_quadratic _ _).1] at hU
  rw [(transverseCoefficient_diagonal_quadratic _ _).2] at hV
  constructor <;> simp only [transverseCoefficient,coeff_diskFrequencyLinear] at *
  · exact hU
  · exact hV

theorem circularLinearFrequencyAlgebraicRow_top_exact (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    (circularLinearFrequencyRows x y s k t 2).coeff 4 =
      s^4*((3*x.eta^4*x.w^2-3*x.w^2+1)/(3*x.eta^4*x.w)*k+2*(x.eta^4-1)/(3*x.eta^6)*t) := by
  rw [← circularConstantBaseLinearRows_coe,(circularFrequencyCubicRows_eq x y s k t).2]
  exact (circularFrequencyCubicCurl_diagonal_trace_four x y s k t hs ha hw).2

theorem circularSignedLinearMinor_algebraic_top_exact (x : CircularParameters K) (y : CircularCompletion K)
    (s : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    (circularSignedLinearMinor x y s 2).coeff 6 = s^6*(8*x.w*(x.eta^4-1)^2/x.eta^7) := by
  let K₁ := circularLinearFrequencyRows x y s 1 0
  let S₁ := circularLinearFrequencyRows x y s 0 1
  have hK₀ : LaurentRange (-1) 2 (K₁ 0) := circularLinearFrequencyRows_range x y s 1 0 hs ha 0
  have hS₀ : LaurentRange (-1) 2 (S₁ 0) := circularLinearFrequencyRows_range x y s 0 1 hs ha 0
  have hK₂ : LaurentRange (-1) 4 (K₁ 2) := circularLinearFrequencyRows_range x y s 1 0 hs ha 2
  have hS₂ : LaurentRange (-1) 4 (S₁ 2) := circularLinearFrequencyRows_range x y s 0 1 hs ha 2
  change (S₁ 0*K₁ 2-K₁ 0*S₁ 2).coeff (2+4) = _
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hS₀.top_mul hK₂,hK₀.top_mul hS₂]
  change (circularLinearFrequencyRows x y s 0 1 0).coeff 2*(circularLinearFrequencyRows x y s 1 0 2).coeff 4-
    (circularLinearFrequencyRows x y s 1 0 0).coeff 2*(circularLinearFrequencyRows x y s 0 1 2).coeff 4 = _
  rw [circularLinearFrequencyFirstRow_top_exact x y s 0 1 hs ha hw,
    circularLinearFrequencyFirstRow_top_exact x y s 1 0 hs ha hw,
    circularLinearFrequencyAlgebraicRow_top_exact x y s 0 1 hs ha hw,
    circularLinearFrequencyAlgebraicRow_top_exact x y s 1 0 hs ha hw]
  have h3 : (3 : K) ≠ 0 := by norm_num
  field_simp [ha,hw,h3]
  ring

theorem circularLinearFrequencyDifferentialRow_top (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (hw : x.w ≠ 0) :
    (circularLinearFrequencyRows x y s k t 1).coeff 4 =
      s^4*(-(12*x.eta^4*x.w^2-3*x.w^2-1)/(3*x.w)*k+(7*x.eta^4-4)/(6*x.eta^2)*t)+
      (s/(2*x.w))*frequencyLinear 3 (transverseCoefficient (circularFrequencyCubicCurl x y s k t) 1 1) := by
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let σ := baseFrequencyInput 0 (-(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s) (-1) (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let b := σ*c
  let D := constantBaseFrequencyAngle s
  let F := circularFrequencyCubicCurl x y s k t
  let f := a*constantBaseFrequencyOfScalar ((6*x.w)⁻¹)
  let h := transverseCoefficient F 1 1*f
  let b₀ := 2*b*constantBaseFrequencyOfScalar x.w-D c
  have hκ : LinearDegreeLE 0 κ := baseFrequencyInput_degree 1 k 0 (by decide)
  have hc : LinearDegreeLE 0 c := hκ.mul (LinearDegreeLE.scalar _ _)
  have hσ : LinearDegreeLE (-1) σ := baseFrequencyInput_degree _ _ _ (by decide)
  have hb : LinearDegreeLE 0 b := (hσ.mono (by decide)).mul hc
  have hb₀ : LinearDegreeLE 1 b₀ := (((LinearDegreeLE.nat 1 2).mul (hb.mono (by decide))).mul
    (LinearDegreeLE.scalar _ _)).sub (hc.angle s)
  have hf : LinearDegreeLE 0 f := ((LinearDegreeLE.scalar _ _).mul (baseFrequencyInput_degree 1 (-k) 0 (by decide))).mul
    (LinearDegreeLE.scalar _ _)
  have hh : LinearDegreeLE 3 h := (circularFrequencyCubicCurl_mixed_degree x y s k t hs ha).mul (hf.mono (by decide))
  have hcBase : frequencyBase c = x.eta⁻¹ := by
    change frequencyBaseHom c = _
    rw [show c = κ*constantBaseFrequencyOfScalar x.eta⁻¹ from rfl,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase κ*frequencyBase (constantBaseFrequencyOfScalar x.eta⁻¹) = _
    rw [frequencyBase_input,frequencyBase_ofScalar,one_mul]
  have hfBase : frequencyBase f = x.eta*(6*x.w)⁻¹ := by
    change frequencyBaseHom f = _
    rw [show f = (constantBaseFrequencyOfScalar x.eta*κInv)*constantBaseFrequencyOfScalar ((6*x.w)⁻¹) from rfl,
      (frequencyBaseHom (K:=K)).map_mul,(frequencyBaseHom (K:=K)).map_mul]
    change frequencyBase (constantBaseFrequencyOfScalar x.eta)*frequencyBase κInv*
      frequencyBase (constantBaseFrequencyOfScalar ((6*x.w)⁻¹)) = _
    rw [frequencyBase_ofScalar,frequencyBase_input,frequencyBase_ofScalar,mul_one]
  have hTrace : frequencyLinear 3 h = frequencyLinear 3 (transverseCoefficient F 1 1)*(x.eta*(6*x.w)⁻¹) := by
    change frequencyLinear 3 (transverseCoefficient F 1 1*f) = _
    rw [frequencyLinear_mul,hf 3 (by decide),hfBase,mul_zero,zero_add,mul_comm]
  have hTop : frequencyLinear 4 (c*D h) = x.eta⁻¹*s*frequencyLinear 3 h := by
    rw [frequencyLinear_mul,hcBase,hc 4 (by decide),mul_zero,add_zero]
    rw [frequencyLinear_angle_trace,show (4:ℤ)-1=3 by decide]
    ring
  have hOther : frequencyLinear 4 (b₀*h) = 0 := ((hb₀.mono (by decide : (1:ℤ) ≤ 3)).mul hh) 4 (by decide)
  have hThree : frequencyLinear 4 (3 : constantBaseFrequencies K) = 0 := LinearDegreeLE.nat 0 3 4 (by decide)
  have hThreeBase : frequencyBase (3 : constantBaseFrequencies K) = 3 := map_ofNat (frequencyBaseHom (K:=K)) 3
  rw [← circularConstantBaseLinearRows_coe,(circularFrequencyCubicRows_eq x y s k t).1]
  change frequencyLinear 4 (transverseCoefficient F 2 0+3*(c*D h+b₀*h)) = _
  rw [frequencyLinear_add,frequencyLinear_mul,hThree,hThreeBase,mul_zero,add_zero,frequencyLinear_add,
    hTop,hOther,add_zero,hTrace,(circularFrequencyCubicCurl_diagonal_trace_four x y s k t hs ha hw).1]
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h6 : (6 : K) ≠ 0 := by norm_num
  field_simp [ha,hw,h2,h6] <;> ring

end

end GarrenBoozer.Generic
