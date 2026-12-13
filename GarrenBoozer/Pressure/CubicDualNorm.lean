import GarrenBoozer.Pressure.CubicCompatibility

namespace GarrenBoozer.Pressure

noncomputable section

/-- The dual Gram norm for the two real cofactors at imaginary frequency. -/
theorem pressureCubicResponse_dualNorm (a b x : ℝ) (d : ℂ)
    (hRe : d.re = 0) (hIm : d.im^2 = 4*x) :
    let q : Coefficients := fun j => (a : ℂ)*pressureCubicResponseMatrix d x 0 j +
      (b : ℂ)*pressureCubicResponseMatrix d x 1 j
    16*‖cubicCovector q‖^2 = (128/9)*stagedDualGramForm x a b := by
  intro q
  have h₁ : q 1 = -d*((a+b : ℝ) : ℂ) := by
    simp [q,pressureCubicResponseMatrix]
    ring
  have h₂ : q 2 = ↑((12*x-2/3)*a+(2/3)*b : ℝ) := by
    simp [q,pressureCubicResponseMatrix]
    ring
  have h02 : (q 0-q 2)/2 = q 2 := by
    simp [q,pressureCubicResponseMatrix]
    ring
  have h31 : (q 3-q 1)/2 = q 1 := by
    simp [q,pressureCubicResponseMatrix]
    ring
  have hn : Complex.normSq d = 4*x := by
    rw [Complex.normSq_apply,hRe,zero_mul,zero_add,← pow_two,hIm]
  have hn₁ : ‖q 1‖^2 = 4*x*((a+b)*(a+b)) := by
    rw [Complex.sq_norm,h₁,Complex.normSq_mul,Complex.normSq_neg,hn,Complex.normSq_ofReal]
  have hn₂ : ‖q 2‖^2 = ((12*x-2/3)*a+(2/3)*b)^2 := by
    rw [Complex.sq_norm,h₂,Complex.normSq_ofReal,pow_two]
  rw [cubicCovector,h02,h31,EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four,hn₁,hn₂,stagedDualGramForm]
  ring

theorem pressureResponseCovector_dualNorm (u v : Fin 3 → ℝ) (x : ℝ) (d : ℂ)
    (hRe : d.re = 0) (hIm : d.im^2 = 4*x) :
    16*‖cubicCovector (pressureResponseCovector (fun j => (u j : ℂ)) (fun j => (v j : ℂ)) d x)‖^2 =
      (128/9)*stagedDualGramForm x (v 0*u 2-u 0*v 2) (u 0*v 1-v 0*u 1) := by
  let a := v 0*u 2-u 0*v 2
  let b := u 0*v 1-v 0*u 1
  have he : pressureResponseCovector (fun j => (u j : ℂ)) (fun j => (v j : ℂ)) d x =
      fun j => (a : ℂ)*pressureCubicResponseMatrix d x 0 j +
        (b : ℂ)*pressureCubicResponseMatrix d x 1 j := by
    funext j
    change ((v 0 : ℂ)*u 2-(u 0 : ℂ)*v 2)*pressureCubicResponseMatrix d x 0 j -
      ((v 0 : ℂ)*u 1-(u 0 : ℂ)*v 1)*pressureCubicResponseMatrix d x 1 j = _
    push_cast [a,b]
    ring
  rw [he]
  exact pressureCubicResponse_dualNorm a b x d hRe hIm

/-- Clear the same toroidal resonance denominator in the two cofactors
and in their quadratic Gram form. -/
theorem pressureStagedDual_eq_covector (c x : ℝ) (d : ℂ)
    (hRe : d.re = 0) (hIm : d.im^2 = 4*x) :
    let M := stagedDoubledColumns c x (pressureT c x)
    let u := fun j => (M 0 j : ℂ)
    let v := fun j => (M 1 j : ℂ)
    pressureStagedDual c x =
      (pressureTDen c x)^2*(16*‖cubicCovector (pressureResponseCovector u v d x)‖^2) := by
  intro M u v
  have h := pressureResponseCovector_dualNorm (M 0) (M 1) x d hRe hIm
  change 16*‖cubicCovector (pressureResponseCovector u v d x)‖^2 = _ at h
  rw [h]
  simp only [pressureStagedDual,stagedDualGramForm,M]
  ring

theorem detThree_cast_scaledLast (M : Fin 3 → Fin 3 → ℝ) (a : ℂ) :
    detThree ![fun j => (M 0 j : ℂ),fun j => (M 1 j : ℂ),fun j => a*(M 2 j : ℂ)] =
      a*((detThree M : ℝ) : ℂ) := by
  simp [detThree]
  ring

/-- The determinant/Gram lower bound is the manuscript's unit cost
multiplied by the square of the first displacement's squared norm. -/
theorem pressureStagedResponseSquaredCost_eq (c x : ℝ) (d a : ℂ)
    (hx : 4 ≤ x) (hp : resonanceQuartic c x = 0)
    (hRe : d.re = 0) (hIm : d.im^2 = 4*x) :
    let M := stagedDoubledColumns c x (pressureT c x)
    let u := fun j => (M 0 j : ℂ)
    let v := fun j => (M 1 j : ℂ)
    let F := fun j => a^2*(M 2 j : ℂ)
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    Complex.normSq (detThree ![u,v,F]) /
      (16*‖cubicCovector (pressureResponseCovector u v d x)‖^2) =
        s^2*pressureUnitSquaredCost c x := by
  intro M u v F s
  let N := 16*‖cubicCovector (pressureResponseCovector u v d x)‖^2
  let T := pressureTDen c x
  let B := x*(stagedAxisB c)^2+(stagedAxisA c x)^2
  have hD : detThree ![u,v,F] = a^2*((detThree M : ℝ) : ℂ) := detThree_cast_scaledLast M (a^2)
  have hN : pressureStagedDual c x = T^2*N :=
    pressureStagedDual_eq_covector c x d hRe hIm
  have hCost := pressure_unit_squared_cost_from_staged_determinant c x hx hp
  change pressureUnitSquaredCost c x = (T^2*detThree M)^2*(x-1)^4/
    (T^2*x^2*B^2*pressureStagedDual c x) at hCost
  change Complex.normSq (detThree ![u,v,F])/N = s^2*pressureUnitSquaredCost c x
  have hPow : Complex.normSq (a^2) = (Complex.normSq a)^2 := by
    simp only [pow_two,Complex.normSq_mul]
  rw [hD,Complex.normSq_mul,hPow,Complex.normSq_ofReal,hCost,hN]
  by_cases hz : N = 0
  · simp [hz]
  · have hT : T ≠ 0 := by dsimp [T]; rw [pressureTDen_formula]; nlinarith
    have hX : x ≠ 0 := by linarith
    have hX' : x-1 ≠ 0 := by linarith
    have hB : B ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg
      (mul_pos (by linarith : 0 < x) (sq_pos_of_ne_zero (pressure_torsion_coefficient_ne_zero c x hx hp)))
      (sq_nonneg _))
    change (Complex.normSq a)^2*(detThree M*detThree M)/N =
      (Complex.normSq a*x*B/(x-1)^2)^2*((T^2*detThree M)^2*(x-1)^4/(T^2*x^2*B^2*(T^2*N)))
    field_simp [hT,hX,hX',hB,hz]

/-- The complex canonical polarization is measured in the actual
radial and vertical displacement norm. -/
theorem pressure_canonical_displacement_norm (c x : ℝ) (d a F G : ℂ)
    (hx : 4 ≤ x) (hd : Complex.normSq d = x)
    (hF : ((x-1 : ℝ) : ℂ)*F = a*d^2*((stagedAxisB c : ℝ) : ℂ))
    (hG : d*((1-x : ℝ) : ℂ)*G = -(a*d^2*((stagedAxisA c x : ℝ) : ℂ))) :
    Complex.normSq F+Complex.normSq G =
      Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2 := by
  have hX : x ≠ 0 := by linarith
  have hX' : x-1 ≠ 0 := by linarith
  have hF' := congrArg Complex.normSq hF
  have hG' := congrArg Complex.normSq hG
  simp only [Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_neg,pow_two,hd] at hF' hG'
  have hG'' : (x-1)^2*Complex.normSq G = Complex.normSq a*x*(stagedAxisA c x)^2 := by
    apply mul_left_cancel₀ hX
    linear_combination hG'
  apply (eq_div_iff (pow_ne_zero 2 hX')).2
  linear_combination hF'+hG''

/-- The radial and unit-displacement cost normalizations give the
same physical squared lower bound on a canonical polarization. -/
theorem pressure_canonical_scaledCosts_eq (c x : ℝ) (d a F G : ℂ)
    (hx : 4 ≤ x) (hp : resonanceQuartic c x = 0) (hd : Complex.normSq d = x)
    (hF : ((x-1 : ℝ) : ℂ)*F = a*d^2*((stagedAxisB c : ℝ) : ℂ))
    (hG : d*((1-x : ℝ) : ℂ)*G = -(a*d^2*((stagedAxisA c x : ℝ) : ℂ))) :
    (Complex.normSq F+Complex.normSq G)^2*pressureUnitSquaredCost c x =
      (Complex.normSq F)^2*pressureRadialSquaredCost c x := by
  let A := stagedAxisA c x
  let B := stagedAxisB c
  have hB := pressure_torsion_coefficient_ne_zero c x hx hp
  have hF' : (x-1)^2*Complex.normSq F = Complex.normSq a*x^2*B^2 := by
    have h := congrArg Complex.normSq hF
    simpa only [Complex.normSq_mul,Complex.normSq_ofReal,pow_two,hd,B] using h
  have hN : Complex.normSq F*pressurePolarizationSize c x =
      Complex.normSq a*x*(x*B^2+A^2)/(x-1)^2 := by
    change Complex.normSq F*((x*B^2+A^2)/(x*B^2)) = _
    have hX : x ≠ 0 := by linarith
    have hX' : x-1 ≠ 0 := by linarith
    field_simp [hX,hX',show B ≠ 0 from hB]
    linear_combination (x*B^2+A^2)*hF'
  rw [pressure_canonical_displacement_norm c x d a F G hx hd hF hG,← hN,
    pressureRadialSquaredCost]
  ring

/-- Identify the cost multiplier using the measured axis
displacement and the first compatibility equations. -/
theorem pressure_resonant_displacement_normalization (c x t : ℝ) (d k τ F G : ℂ)
    (hx : 4 ≤ x) (hd : Complex.normSq d = x) (hd₂ : d^2 = ((-x : ℝ) : ℂ))
    (hK : k = ((x-1 : ℝ) : ℂ)*F) (hτ : τ = d*((1-x : ℝ) : ℂ)*G)
    (hNonzero : k ≠ 0 ∨ τ ≠ 0) (hLin : stagedPressureLinearCompatible c x t k τ) :
    let a := stagedPressureAmplitude c x k
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    Complex.normSq F+Complex.normSq G = s ∧
      s^2*pressureUnitSquaredCost c x = (Complex.normSq F)^2*pressureRadialSquaredCost c x := by
  intro a s
  have hp := ((staged_pressure_linear_resonance_iff c x t hx).1 ⟨k,τ,hNonzero,hLin⟩).2
  obtain ⟨amp,_,hk,ht⟩ := staged_pressure_linear_polarization c x t hx k τ hNonzero hLin
  have hB : Complex.ofRealHom (stagedAxisB c) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pressure_torsion_coefficient_ne_zero c x hx hp)
  have hx₀ : -x ≠ 0 := by linarith
  have hd₀ : d^2 ≠ 0 := by rw [hd₂]; exact Complex.ofReal_ne_zero.mpr hx₀
  have hd₁ : d ≠ 0 := fun h => hd₀ (by simp [h])
  have hAmp : a*d^2 = amp := by
    change k/Complex.ofRealHom ((-x)*stagedAxisB c)*d^2 = amp
    rw [map_mul,hk,show Complex.ofRealHom (-x) = d^2 from hd₂.symm]
    field_simp [hd₁,hB]
  have hF : ((x-1 : ℝ) : ℂ)*F = a*d^2*((stagedAxisB c : ℝ) : ℂ) := by
    rw [← hK,hAmp]
    exact hk
  have hG : d*((1-x : ℝ) : ℂ)*G = -(a*d^2*((stagedAxisA c x : ℝ) : ℂ)) := by
    rw [← hτ,hAmp,ht,mul_neg]
    rfl
  have h := pressure_canonical_displacement_norm c x d a F G hx hd hF hG
  exact ⟨h,by simpa only [h] using pressure_canonical_scaledCosts_eq c x d a F G hx hp hd hF hG⟩

end

end GarrenBoozer.Pressure
