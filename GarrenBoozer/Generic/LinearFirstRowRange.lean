import GarrenBoozer.Generic.LinearQuadraticCurlSupport

/-! Sharp upper frequency support of the compensated first row. -/

namespace GarrenBoozer.Generic

open NearAxis LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K]

def circularFrequencyQuadraticCurl (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) : DiskPolynomial (constantBaseFrequencies K) :=
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  (circularFrequencyQuadraticParticular x y s k t).curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV

def circularFrequencyQuadraticFree (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) : constantBaseFrequencies K :=
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  transverseCoefficient (circularFrequencyQuadraticCurl x y s k t) 0 1*
    (a*constantBaseFrequencyOfScalar ((2*x.w)⁻¹))

def circularFrequencyQuadraticCompleted (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) : DiskJetData (constantBaseFrequencies K) :=
  let h := circularFrequencyQuadraticFree x y s k t
  circularFrequencyQuadraticParticular x y s k t+freeBinormalData 0 h (constantBaseFrequencyAngle s h)

theorem circularFrequencyQuadraticCurl_degree (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    DiskFrequencyLE 2 (circularFrequencyQuadraticCurl x y s k t) := by
  intro d e he
  have hh := circularFrequencyQuadraticRawCurl_trace_high x y s k t e (by omega) ha h2
  change diskFrequencyLinear e (circularFrequencyQuadraticCurl x y s k t) = 0 at hh
  simpa only [coeff_diskFrequencyLinear,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using
    congrArg (fun p : DiskPolynomial K => p.coeff d) hh

theorem circularFrequencyQuadraticCurl_binormal_degree (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    LinearDegreeLE 1 (transverseCoefficient (circularFrequencyQuadraticCurl x y s k t) 0 1) := by
  intro e he
  by_cases he' : e = 2
  · subst e
    have hh := circularFrequencyQuadraticRawCurl_trace_two x y s k t hs ha h2
    change diskFrequencyLinear 2 (circularFrequencyQuadraticCurl x y s k t) = _ at hh
    have hz := congrArg (fun p : DiskPolynomial K => transverseCoefficient p 0 1) hh
    simp only [transverseCoefficient,Finsupp.single_zero,zero_add] at hz ⊢
    rw [coeff_diskFrequencyLinear] at hz
    change frequencyLinear 2 ((circularFrequencyQuadraticCurl x y s k t).coeff (Finsupp.single 1 1)) = 0
    rw [hz]
    have hn : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
      intro h
      have he := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      simp at he
    simp only [uPoly,MvPolynomial.C_mul_X_eq_monomial,MvPolynomial.coeff_monomial,hn,Ne.symm hn,ite_false]
  · exact circularFrequencyQuadraticCurl_degree x y s k t ha h2 _ e (by omega)

theorem circularFrequencyQuadraticFree_degree (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    LinearDegreeLE 1 (circularFrequencyQuadraticFree x y s k t) := by
  have hI : LinearDegreeLE 1 (baseFrequencyInput 1 (-k) 0 (by decide)) :=
    (baseFrequencyInput_degree 1 (-k) 0 (by decide)).mono (by decide)
  exact (circularFrequencyQuadraticCurl_binormal_degree x y s k t hs ha h2).mul
    (((LinearDegreeLE.scalar _ _).mul hI).mul (LinearDegreeLE.scalar _ _))

set_option maxHeartbeats 500000 in
/-- The corrected quadratic row has support contained in `[-1,2]`. The
coefficient on which its derivative correction acts has degree at most one. -/
theorem circularLinearFrequencyFirstRow_range (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : K) ≠ 0) :
    LaurentRange (-1) 2 (circularLinearFrequencyRows x y s k t 0) := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let σ₀ := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s
  let σ := baseFrequencyInput 0 σ₀ (-1) (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let b := σ*c
  let D := constantBaseFrequencyAngle s
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) := AddMonoidAlgebra.map D
  let q := circularFrequencyQuadraticParticular x y s k t
  let F₂ := circularFrequencyQuadraticCurl x y s k t
  let h := circularFrequencyQuadraticFree x y s k t
  let b₀ := 2*b*constantBaseFrequencyOfScalar x.w-D c
  have hQ : q = circularParticularStep 1 constantBaseFrequencyOfScalar
      (leadingPlanarEllipse a b c (D a) (D b) (D c)) θ κ τ κInv c P :=
    circularFrequencyQuadraticParticular_eq x y s k t
  have hRaw (i j : ℕ) : LinearDegreeLE 2 (transverseCoefficient F₂ i j) :=
    circularFrequencyQuadraticCurl_degree x y s k t ha h2 _
  have hK : LinearDegreeLE 0 κ := baseFrequencyInput_degree 1 k 0 (by decide)
  have hσ : LinearDegreeLE 0 σ := (baseFrequencyInput_degree 0 σ₀ (-1) (by decide)).mono (by decide)
  have hc₀ : LinearDegreeLE 0 c := hK.mul (LinearDegreeLE.scalar _ _)
  have hb₀ : LinearDegreeLE 0 b := hσ.mul hc₀
  have hb₁ : LinearDegreeLE 1 b₀ := (((LinearDegreeLE.nat 1 2).mul (hb₀.mono (by decide))).mul
    (LinearDegreeLE.scalar _ _)).sub (hc₀.angle s)
  have hh : LinearDegreeLE 1 h := circularFrequencyQuadraticFree_degree x y s k t hs ha h2
  have he : LinearDegreeLE 2 (transverseCoefficient F₂ 1 0+2*(c*D h+b₀*h)) := (hRaw 1 0).add
    ((LinearDegreeLE.nat 2 2).mul (((hc₀.mono (by decide)).mul (hh.angle s)).add
      ((hb₁.mono (by decide)).mul (hh.mono (by decide)))))
  rw [← circularConstantBaseLinearRows_coe]
  apply LinearDegreeLE.range
  change LinearDegreeLE 2 (circularCompatibilityRows x y constantBaseFrequencyOfScalar D θ κ τ κInv σ 0)
  have hR : circularCompatibilityRows x y constantBaseFrequencyOfScalar D θ κ τ κInv σ 0 =
      transverseCoefficient F₂ 1 0+2*(c*D h+b₀*h) := by
    unfold circularCompatibilityRows
    dsimp only [Matrix.cons_val_zero]
    rw [← hQ]
    rfl
  rw [hR]
  exact he

end

end GarrenBoozer.Generic
