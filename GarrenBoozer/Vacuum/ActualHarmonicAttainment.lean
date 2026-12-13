import GarrenBoozer.Vacuum.RealizedJets

open Polynomial Function Filter
open scoped Topology

namespace GarrenBoozer.Vacuum

noncomputable section

private theorem iteratedDeriv_radial_eval (p : ℂ[X]) (i : ℕ) :
    iteratedDeriv i (fun R : ℝ => p.eval (R : ℂ)) = fun R : ℝ => (derivative^[i] p).eval (R : ℂ) := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ']
    have h : deriv (fun R : ℝ => p.eval (R : ℂ)) = fun R : ℝ => p.derivative.eval (R : ℂ) := by
      funext R
      exact ((p.hasDerivAt (R : ℂ)).comp_ofReal).deriv
    rw [h,ih,Function.iterate_succ_apply]

private theorem iteratedDeriv_vertical_eval (U : ℂ[X][X]) (j : ℕ) (R : ℝ) :
    iteratedDeriv j (fun z : ℝ => U.evalEval (R : ℂ) (z : ℂ)) =
      fun z : ℝ => (derivative^[j] U).evalEval (R : ℂ) (z : ℂ) := by
  induction j generalizing U with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ',funext (eval_partialZ_real U R),ih,Function.iterate_succ_apply]

/-- Ordinary mixed meridional derivatives of the evaluated polynomial
give the exact shifted strength-affecting coefficients, with factorials
matching the ordinary Taylor convention. -/
theorem evaluatedPotential_mixedDerivative (U : ℂ[X][X]) (i j : ℕ) :
    iteratedDeriv i (fun r : ℝ => iteratedDeriv j (fun z : ℝ => U.evalEval (r : ℂ) (z : ℂ)) 0) 1 =
      (i.factorial : ℂ) * (j.factorial : ℂ) * meridionalCoeff U i j := by
  simp_rw [iteratedDeriv_vertical_eval U j]
  have hZ (r : ℝ) : (derivative^[j] U).evalEval (r : ℂ) ((0 : ℝ) : ℂ) =
      (j.factorial • U.coeff j).eval (r : ℂ) := by
    rw [evalEval,Complex.ofReal_zero,C_0,← Polynomial.coeff_zero_eq_eval_zero,coeff_iterate_derivative,
      zero_add,Nat.descFactorial_self]
  simp_rw [hZ,iteratedDeriv_radial_eval]
  rw [← factorial_smul_hasseDeriv,LinearMap.smul_apply,eval_smul,← taylor_coeff]
  have hCoe : ((taylor (1 : ℂ) (j.factorial • U.coeff j)).coeff i) =
      j.factorial • ((taylor 1 (U.coeff j)).coeff i) := by
    rw [map_nsmul,AddMonoidAlgebra.coeff_smul_apply]
  rw [Complex.ofReal_one,hCoe]
  simp only [meridionalCoeff,nsmul_eq_mul,mul_assoc]

/-- A realized meridional coefficient is the actual ordinary Taylor
coefficient of the local analytic modal potential. -/
theorem meridionalCoeff_eq_evaluatedPotential_taylor (U : ℂ[X][X]) (i j : ℕ) :
    meridionalCoeff U i j =
      iteratedDeriv i (fun r : ℝ => iteratedDeriv j (fun z : ℝ => U.evalEval (r : ℂ) (z : ℂ)) 0) 1 /
        ((i.factorial : ℂ) * (j.factorial : ℂ)) := by
  rw [evaluatedPotential_mixedDerivative]
  have hi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

private def radialQuotient (U : ℂ[X][X]) : ℂ[X][X] :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.mapRange divX (by simp) (U : AddMonoidAlgebra ℂ[X] ℕ).coeff

private theorem coeff_radialQuotient (U : ℂ[X][X]) (j : ℕ) :
    (radialQuotient U).coeff j = (U.coeff j).divX := by
  exact Finsupp.mapRange_apply (hf := show divX (0 : ℂ[X]) = 0 by simp)

private theorem radial_constant_eq_zero (m : ℕ) (hm : m ≠ 0) (U : ℂ[X][X])
    (hU : modalPde m U) (j : ℕ) : (U.coeff j).coeff 0 = 0 := by
  have h := congrArg (fun p : ℂ[X] => p.eval 0) (hU j)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hv : (m : ℂ)^2 * (U.coeff j).eval 0 = 0 := by simpa using h
  rw [coeff_zero_eq_eval_zero]
  exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hm')

private theorem mul_radialQuotient (m : ℕ) (hm : m ≠ 0) (U : ℂ[X][X])
    (hU : modalPde m U) : C (X : ℂ[X]) * radialQuotient U = U := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_C_mul, coeff_radialQuotient]
  simpa only [radial_constant_eq_zero m hm U hU j,C_0,add_zero] using
    X_mul_divX_add (U.coeff j)

/-- The actual normalized fixed-label strength mode on the meridional plane
associated with the modal potential `U = V / (im)`. -/
def evaluatedModalStrength (m : ℕ) (U : ℂ[X][X]) (R Z : ℝ) : ℂ :=
  -deriv (fun r : ℝ => U.evalEval (r : ℂ) (Z : ℂ)) R -
    (m : ℂ)^2 * U.evalEval (R : ℂ) (Z : ℂ) / (R : ℂ)

private def strengthPolynomial (m : ℕ) (U : ℂ[X][X]) : ℂ[X][X] :=
  -partialR U - C (C ((m : ℂ)^2)) * radialQuotient U

private theorem eval_strengthPolynomial (m : ℕ) (hm : m ≠ 0) (U : ℂ[X][X])
    (hU : modalPde m U) (R Z : ℝ) (hR : R ≠ 0) :
    (strengthPolynomial m U).evalEval (R : ℂ) (Z : ℂ) = evaluatedModalStrength m U R Z := by
  have hrad :
      (R : ℂ) * (radialQuotient U).evalEval (R : ℂ) (Z : ℂ) =
        U.evalEval (R : ℂ) (Z : ℂ) := by
    simpa only [evalEval_mul,evalEval_C,eval_X] using
      congrArg (fun P : ℂ[X][X] => P.evalEval (R : ℂ) (Z : ℂ)) (mul_radialQuotient m hm U hU)
  rw [mul_comm,← eq_div_iff (Complex.ofReal_ne_zero.mpr hR)] at hrad
  simp only [strengthPolynomial,evaluatedModalStrength,evalEval_sub,evalEval_mul,evalEval_neg,
    evalEval_C,eval_C,eval_partialR_real,hrad,mul_div_assoc]

/-- Ordinary Taylor coefficient at `(R,Z) = (1,0)` with no analyticity
assumption in its definition. -/
def evaluatedTaylorCoeff (g : ℝ → ℝ → ℂ) (i j : ℕ) : ℂ :=
  iteratedDeriv i (fun r : ℝ => iteratedDeriv j (g r) 0) 1 /
    ((i.factorial : ℂ) * (j.factorial : ℂ))

private theorem strengthTaylor_eq_polynomial (m : ℕ) (hm : m ≠ 0) (U : ℂ[X][X])
    (hU : modalPde m U) (i j : ℕ) :
    evaluatedTaylorCoeff (evaluatedModalStrength m U) i j =
      meridionalCoeff (strengthPolynomial m U) i j := by
  rw [meridionalCoeff_eq_evaluatedPotential_taylor,evaluatedTaylorCoeff]
  congr 1
  apply EventuallyEq.iteratedDeriv_eq
  filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with R hR
  rw [show evaluatedModalStrength m U R = fun Z : ℝ =>
      (strengthPolynomial m U).evalEval (R : ℂ) (Z : ℂ) from
    funext fun Z => (eval_strengthPolynomial m hm U hU R Z hR).symm]

private theorem meridionalCoeff_strengthPolynomial (m : ℕ) (U : ℂ[X][X]) (i j : ℕ) :
    meridionalCoeff (strengthPolynomial m U) i j =
      -(↑i+1)*meridionalCoeff U (i+1) j - (m : ℂ)^2*meridionalCoeff (radialQuotient U) i j := by
  simp only [meridionalCoeff,strengthPolynomial,coeff_sub,coeff_neg,coeff_C_mul,coeff_partialR,
    map_sub,map_neg,taylor_mul,taylor_C,taylor_derivative,coeff_derivative]
  ring

private theorem meridionalCoeff_radialQuotient_zero (m : ℕ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (hU : modalPde m U) (j : ℕ) :
    meridionalCoeff (radialQuotient U) 0 j = meridionalCoeff U 0 j := by
  have h := congrArg (fun P : ℂ[X][X] => (taylor (1 : ℂ) (P.coeff j)).coeff 0)
    (mul_radialQuotient m hm U hU)
  simpa only [meridionalCoeff,coeff_C_mul,taylor_mul,taylor_X,C_1,add_mul,one_mul,coeff_add,
    coeff_X_mul_zero,zero_add] using h

private theorem meridionalCoeff_radialQuotient_succ (m : ℕ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (hU : modalPde m U) (i j : ℕ) :
    meridionalCoeff (radialQuotient U) (i+1) j =
      meridionalCoeff U (i+1) j - meridionalCoeff (radialQuotient U) i j := by
  have h := congrArg (fun P : ℂ[X][X] => (taylor (1 : ℂ) (P.coeff j)).coeff (i+1))
    (mul_radialQuotient m hm U hU)
  rw [coeff_C_mul,taylor_mul,taylor_X,C_1,add_mul,one_mul,coeff_add,coeff_X_mul] at h
  dsimp only [meridionalCoeff]
  linear_combination h

private theorem evaluatedStrengthTaylor_0 (m : ℕ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (hU : modalPde m U) (j : ℕ) :
    evaluatedTaylorCoeff (evaluatedModalStrength m U) 0 j =
      -meridionalCoeff U 1 j - (m : ℂ)^2*meridionalCoeff U 0 j := by
  rw [strengthTaylor_eq_polynomial m hm U hU,meridionalCoeff_strengthPolynomial,
    meridionalCoeff_radialQuotient_zero m hm U hU]
  push_cast
  ring

private theorem evaluatedStrengthTaylor_1 (m : ℕ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (hU : modalPde m U) (j : ℕ) :
    evaluatedTaylorCoeff (evaluatedModalStrength m U) 1 j =
      -2*meridionalCoeff U 2 j - (m : ℂ)^2*(meridionalCoeff U 1 j-meridionalCoeff U 0 j) := by
  rw [strengthTaylor_eq_polynomial m hm U hU,meridionalCoeff_strengthPolynomial]
  simp only [meridionalCoeff_radialQuotient_succ m hm U hU 0,
    meridionalCoeff_radialQuotient_zero m hm U hU]
  push_cast
  ring

private theorem evaluatedStrengthTaylor_2 (m : ℕ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (hU : modalPde m U) (j : ℕ) :
    evaluatedTaylorCoeff (evaluatedModalStrength m U) 2 j =
      -3*meridionalCoeff U 3 j - (m : ℂ)^2*
        (meridionalCoeff U 2 j-meridionalCoeff U 1 j+meridionalCoeff U 0 j) := by
  rw [strengthTaylor_eq_polynomial m hm U hU,meridionalCoeff_strengthPolynomial]
  simp only [meridionalCoeff_radialQuotient_succ m hm U hU 1,
    meridionalCoeff_radialQuotient_succ m hm U hU 0,
    meridionalCoeff_radialQuotient_zero m hm U hU]
  push_cast
  ring

private theorem evaluatedStrengthTaylor_3 (m : ℕ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (hU : modalPde m U) (j : ℕ) :
    evaluatedTaylorCoeff (evaluatedModalStrength m U) 3 j =
      -4*meridionalCoeff U 4 j - (m : ℂ)^2*
        (meridionalCoeff U 3 j-meridionalCoeff U 2 j+meridionalCoeff U 1 j-meridionalCoeff U 0 j) := by
  rw [strengthTaylor_eq_polynomial m hm U hU,meridionalCoeff_strengthPolynomial]
  simp only [meridionalCoeff_radialQuotient_succ m hm U hU 2,
    meridionalCoeff_radialQuotient_succ m hm U hU 1,
    meridionalCoeff_radialQuotient_succ m hm U hU 0,
    meridionalCoeff_radialQuotient_zero m hm U hU]
  push_cast
  ring

/-- Quadratic and cubic Taylor coefficients of an actual meridional function. -/
def evaluatedTaylorJet (g : ℝ → ℝ → ℂ) : Jets ℂ :=
  ⟨evaluatedTaylorCoeff g 2 0,evaluatedTaylorCoeff g 1 1,evaluatedTaylorCoeff g 0 2,
    evaluatedTaylorCoeff g 3 0,evaluatedTaylorCoeff g 2 1,evaluatedTaylorCoeff g 1 2,
    evaluatedTaylorCoeff g 0 3⟩

/-- The coefficients in the sharpness computation are the Taylor
coefficients of the actual strength function from the harmonic potential. -/
theorem evaluatedModalStrength_taylorJet (m : ℕ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (hU : modalPde m U) :
    evaluatedTaylorJet (evaluatedModalStrength m U) = (potentialJetOf U).strength ((m : ℂ)^2) := by
  simp only [evaluatedTaylorJet,evaluatedStrengthTaylor_0 m hm U hU,evaluatedStrengthTaylor_1 m hm U hU,
    evaluatedStrengthTaylor_2 m hm U hU,evaluatedStrengthTaylor_3 m hm U hU,PotentialJet.strength,
    potentialJetOf]

/-- Vanishing lower strength coefficients is equivalent to vanishing
ordinary derivatives in degree zero and one. -/
theorem evaluatedModalStrength_lower_iff (m : ℕ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (hU : modalPde m U) :
    (potentialJetOf U).LowerZero ((m : ℂ)^2) ↔
      evaluatedTaylorCoeff (evaluatedModalStrength m U) 0 0 = 0 ∧
      evaluatedTaylorCoeff (evaluatedModalStrength m U) 1 0 = 0 ∧
      evaluatedTaylorCoeff (evaluatedModalStrength m U) 0 1 = 0 := by
  simp only [evaluatedStrengthTaylor_0 m hm U hU,evaluatedStrengthTaylor_1 m hm U hU]
  constructor
  · intro h
    obtain ⟨h0,h1,h2⟩ := h
    dsimp only [potentialJetOf] at h0 h1 h2
    refine ⟨?_,?_,?_⟩
    · linear_combination (-1)*h0
    · linear_combination h0 - h1
    · linear_combination (-1)*h2
  · intro ⟨h0,h1,h2⟩
    constructor <;> dsimp only [potentialJetOf]
    · linear_combination (-1)*h0
    · linear_combination (-1)*h0 - h1
    · linear_combination (-1)*h2

/-- The source displacement and the three vanishing lower strength
coefficients of an evaluated modal polynomial. -/
def EvaluatedModalVacuumData (m : ℕ) (U : ℂ[X][X]) (F G : ℂ) : Prop :=
  let v := fun r z : ℝ => U.evalEval (r : ℂ) (z : ℂ)
  let g := evaluatedModalStrength m U
  evaluatedTaylorCoeff v 1 0 = F ∧ evaluatedTaylorCoeff v 0 1 = G ∧
    evaluatedTaylorCoeff g 0 0 = 0 ∧ evaluatedTaylorCoeff g 1 0 = 0 ∧
    evaluatedTaylorCoeff g 0 1 = 0

private theorem evaluatedModalVacuumData_of_coefficients {m : ℕ} (hm : m ≠ 0)
    {U : ℂ[X][X]} (hU : modalPde m U) {F G : ℂ}
    (hF : (potentialJetOf U).u10 = F) (hG : (potentialJetOf U).u01 = G)
    (hLower : (potentialJetOf U).LowerZero ((m : ℂ)^2)) :
    EvaluatedModalVacuumData m U F G := by
  refine ⟨?_,?_,(evaluatedModalStrength_lower_iff m hm U hU).mp hLower⟩
  · exact (meridionalCoeff_eq_evaluatedPotential_taylor U 1 0).symm.trans hF
  · exact (meridionalCoeff_eq_evaluatedPotential_taylor U 0 1).symm.trans hG

/-- The joint vacuum RMS optimum is attained by ordinary spatial
Taylor coefficients of a local harmonic modal potential. -/
theorem joint_actual_harmonic_attainment (m : ℕ) (hm : 2 ≤ m) (F G : ℂ) :
    ∃ U : ℂ[X][X], modalPde m U ∧ EvaluatedModalVacuumData m U F G ∧
      let g := evaluatedTaylorJet (evaluatedModalStrength m U)
      rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) = optimalSq ((m : ℝ)^2) F G := by
  obtain ⟨U,hU,hF,hG,hLower,hSharp⟩ := joint_harmonic_attainment m hm F G
  have hm' : m ≠ 0 := by omega
  refine ⟨U,hU,evaluatedModalVacuumData_of_coefficients hm' hU hF hG hLower,?_⟩
  simpa only [evaluatedModalStrength_taylorJet m hm' U hU] using hSharp

/-- The pure radial quadratic vacuum optimum is attained in the
ordinary Taylor coefficients of the evaluated strength mode. -/
theorem quadratic_actual_harmonic_attainment (m : ℕ) (hm : 2 ≤ m) (F : ℂ) :
    ∃ U : ℂ[X][X], modalPde m U ∧ EvaluatedModalVacuumData m U F 0 ∧
      let g := evaluatedTaylorJet (evaluatedModalStrength m U)
      rmsSq (quadraticTrace g) = ((m : ℝ)^2-1)^2*Complex.normSq F/4 := by
  obtain ⟨U,hU,hF,hG,hLower,hSharp⟩ := quadratic_harmonic_attainment m hm F
  have hm' : m ≠ 0 := by omega
  refine ⟨U,hU,evaluatedModalVacuumData_of_coefficients hm' hU hF hG hLower,?_⟩
  simpa only [evaluatedModalStrength_taylorJet m hm' U hU] using hSharp

/-- The pure vertical cubic optimum with no quadratic term is attained
in the ordinary Taylor coefficients of the evaluated strength mode. -/
theorem cubic_actual_harmonic_attainment (m : ℕ) (hm : 2 ≤ m) (G : ℂ) :
    ∃ U : ℂ[X][X], modalPde m U ∧ EvaluatedModalVacuumData m U 0 G ∧
      let g := evaluatedTaylorJet (evaluatedModalStrength m U)
      g.g20 = 0 ∧ g.g11 = 0 ∧ g.g02 = 0 ∧
      rmsSq (cubicTrace g) = ((m : ℝ)^2*((m : ℝ)^2-1))^2*Complex.normSq G/32 := by
  obtain ⟨U,hU,hF,hG,hLower,h20,h11,h02,hSharp⟩ := cubic_harmonic_attainment m hm G
  have hm' : m ≠ 0 := by omega
  refine ⟨U,hU,evaluatedModalVacuumData_of_coefficients hm' hU hF hG hLower,?_⟩
  simpa only [evaluatedModalStrength_taylorJet m hm' U hU] using
    And.intro h20 (And.intro h11 (And.intro h02 hSharp))

/-- A genuine local harmonic potential reaches the minimum joint RMS
over all unit displacements at vertical polarization in absolute mode two. -/
theorem vertical_mode_two_actual_harmonic_attainment :
    ∃ U : ℂ[X][X], modalPde 2 U ∧ EvaluatedModalVacuumData 2 U 0 1 ∧
      let g := evaluatedTaylorJet (evaluatedModalStrength 2 U)
      Real.sqrt (rmsSq (quadraticTrace g) + rmsSq (cubicTrace g)) = 12 / Real.sqrt 34 := by
  obtain ⟨U,hU,hData,hSharp⟩ := joint_actual_harmonic_attainment 2 (by decide) 0 1
  refine ⟨U,hU,hData,?_⟩
  dsimp only at hSharp ⊢
  rw [hSharp,show ((2 : ℕ) : ℝ)^2 = 4 by norm_num,vertical_mode_two]
  simp only [Complex.normSq_one,mul_one]
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 144),show (144 : ℝ) = 12^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]

end
end GarrenBoozer.Vacuum
