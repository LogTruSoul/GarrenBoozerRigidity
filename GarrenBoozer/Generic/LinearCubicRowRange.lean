import GarrenBoozer.Generic.LinearCubicPrincipal

/-! Support bounds for the compensated cubic compatibility rows. -/

namespace GarrenBoozer.Generic

open NearAxis LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]

def circularFrequencyCubicCurl (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) : DiskPolynomial (constantBaseFrequencies K) :=
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  (circularFrequencyCubicParticular x y s k t).curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV

theorem circularFrequencyCubicCurl_degree (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) : DiskFrequencyLE 4 (circularFrequencyCubicCurl x y s k t) := by
  intro d e he
  have hh := circularFrequencyCubicRawCurl_trace_high x y s k t e (by omega) hs ha
  change diskFrequencyLinear e (circularFrequencyCubicCurl x y s k t) = 0 at hh
  simpa only [coeff_diskFrequencyLinear,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using
    congrArg (fun p : DiskPolynomial K => p.coeff d) hh

set_option maxHeartbeats 600000 in
/-- The uncancelled cubic algebraic row is the (v^2) raw curl
coefficient of the same completed quadratic input. -/
theorem circularFrequencyCubicRows_eq (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) :
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
    let σ₀ := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s
    let σ := baseFrequencyInput 0 σ₀ (-1) (by decide)
    let a := constantBaseFrequencyOfScalar x.eta*κInv
    let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
    let b := σ*c
    let D := constantBaseFrequencyAngle s
    let F := circularFrequencyCubicCurl x y s k t
    let h := transverseCoefficient F 1 1*(a*constantBaseFrequencyOfScalar ((6*x.w)⁻¹))
    let b₀ := 2*b*constantBaseFrequencyOfScalar x.w-D c
    circularConstantBaseLinearRows x y s k t 1 = transverseCoefficient F 2 0+3*(c*D h+b₀*h) ∧
    circularConstantBaseLinearRows x y s k t 2 = transverseCoefficient F 0 2 := by
  intro κ κInv σ₀ σ a c b D F h b₀
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) := AddMonoidAlgebra.map D
  let q₂ := circularFrequencyQuadraticParticular x y s k t
  let q₃ := circularFrequencyCubicParticular x y s k t
  have hQ₂ : q₂ = circularParticularStep 1 constantBaseFrequencyOfScalar
      (leadingPlanarEllipse a b c (D a) (D b) (D c)) θ κ τ κInv c P :=
    circularFrequencyQuadraticParticular_eq x y s k t
  have hQ₃ : q₃ = circularParticularStep 2 constantBaseFrequencyOfScalar
      (circularFrequencyQuadraticCompleted x y s k t) θ κ τ κInv c P :=
    circularFrequencyCubicParticular_eq x y s k t
  have hComp (j : Fin 3) : circularConstantBaseLinearRows x y s k t j =
      circularCompatibilityRows x y constantBaseFrequencyOfScalar D θ κ τ κInv σ j := rfl
  rw [hComp 1,hComp 2]
  unfold circularCompatibilityRows
  dsimp only [Matrix.cons_val_one,Matrix.cons_val_two]
  rw [← hQ₂]
  have hC₂ : q₂+freeBinormalData 0
      (transverseCoefficient (q₂.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV) 0 1*
        (a*constantBaseFrequencyOfScalar ((2*x.w)⁻¹)))
      (D (transverseCoefficient (q₂.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV) 0 1*
        (a*constantBaseFrequencyOfScalar ((2*x.w)⁻¹)))) =
      circularFrequencyQuadraticCompleted x y s k t := rfl
  rw [hC₂,← hQ₃]
  exact ⟨rfl,rfl⟩

/-- The algebraic cubic row has no Laurent exponent above four. -/
theorem circularLinearFrequencyAlgebraicRow_range (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    LaurentRange (-1) 4 (circularLinearFrequencyRows x y s k t 2) := by
  rw [← circularConstantBaseLinearRows_coe,(circularFrequencyCubicRows_eq x y s k t).2]
  apply LinearDegreeLE.range
  exact circularFrequencyCubicCurl_degree x y s k t hs ha _

/-- The cubic differential correction raises the degree of its mixed
raw curl coefficient by at most one. -/
theorem circularLinearFrequencyDifferentialRow_range_of_mixed (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (n : ℤ) (hn : 4 ≤ n+1) (hn₀ : 0 ≤ n)
    (hs : s ≠ 0) (ha : x.eta ≠ 0)
    (hF : LinearDegreeLE n (transverseCoefficient (circularFrequencyCubicCurl x y s k t) 1 1)) :
    LaurentRange (-1) (n+1) (circularLinearFrequencyRows x y s k t 1) := by
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let σ₀ := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s
  let σ := baseFrequencyInput 0 σ₀ (-1) (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let b := σ*c
  let D := constantBaseFrequencyAngle s
  let F := circularFrequencyCubicCurl x y s k t
  let h := transverseCoefficient F 1 1*(a*constantBaseFrequencyOfScalar ((6*x.w)⁻¹))
  let b₀ := 2*b*constantBaseFrequencyOfScalar x.w-D c
  have hK : LinearDegreeLE 0 κ := baseFrequencyInput_degree 1 k 0 (by decide)
  have hI : LinearDegreeLE 0 κInv := baseFrequencyInput_degree 1 (-k) 0 (by decide)
  have hσ : LinearDegreeLE 0 σ := (baseFrequencyInput_degree 0 σ₀ (-1) (by decide)).mono (by decide)
  have hra : LinearDegreeLE 0 a := (LinearDegreeLE.scalar _ _).mul hI
  have hrc : LinearDegreeLE 0 c := hK.mul (LinearDegreeLE.scalar _ _)
  have hrb : LinearDegreeLE 0 b := hσ.mul hrc
  have hrb₀ : LinearDegreeLE 1 b₀ := (((LinearDegreeLE.nat 1 2).mul (hrb.mono (by decide))).mul
    (LinearDegreeLE.scalar _ _)).sub (hrc.angle s)
  have hh : LinearDegreeLE n h := hF.mul ((hra.mono hn₀).mul (LinearDegreeLE.scalar _ _))
  rw [← circularConstantBaseLinearRows_coe,(circularFrequencyCubicRows_eq x y s k t).1]
  apply LinearDegreeLE.range
  change LinearDegreeLE (n+1) (transverseCoefficient F 2 0+3*(c*D h+b₀*h))
  exact ((circularFrequencyCubicCurl_degree x y s k t hs ha _).mono hn).add
    ((LinearDegreeLE.nat _ 3).mul (((hrc.mono (by omega)).mul (hh.angle s)).add
      ((hrb₀.mono (by omega)).mul (hh.mono (by omega)))))

end

end GarrenBoozer.Generic
