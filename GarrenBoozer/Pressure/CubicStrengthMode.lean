import GarrenBoozer.Pressure.ModalStrengthResponse
import GarrenBoozer.NearAxis.ClosureCoefficients

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial

private noncomputable def cubicIndex (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i+Finsupp.single 1 j

private theorem cubicIndex_injective (i j k l : ℕ) :
    cubicIndex i j = cubicIndex k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    exact ⟨by simpa [cubicIndex,Finsupp.add_apply] using congrArg (fun a => a 0) h,
      by simpa [cubicIndex,Finsupp.add_apply] using congrArg (fun a => a 1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem cubicIndex_degree (i j : ℕ) : (cubicIndex i j).degree = i+j := by
  simp [cubicIndex]

private theorem cubicIndex_monomial (i j : ℕ) (a : ℂ) :
    C a*uPoly^i*vPoly^j = monomial (cubicIndex i j) a := by
  rw [uPoly,vPoly,C_mul_X_pow_eq_monomial,X_pow_eq_monomial,
    monomial_mul_monomial,mul_one,cubicIndex]

noncomputable section

/-- Coefficients in decreasing normal and increasing binormal powers. -/
def doubledCubicStrength (p : DiskPolynomial (AmplitudeTwo ℂ)) (j : Fin 4) : ℂ :=
  (transverseCoefficient p (3-j.val) j.val).quadratic

/-- If the retained cubic strength correction has zero reference
and linear terms in the chosen projection, its four quadratic
coefficients determine the entire retained correction. -/
theorem cubicStrengthMode_identify (p : DiskPolynomial (AmplitudeTwo ℂ))
    (hp : VanishesBelow 3 p)
    (h₀ : ∀ e : Fin 2 →₀ ℕ, e.degree = 3 → (p.coeff e).constant = 0)
    (h₁ : ∀ e : Fin 2 →₀ ℕ, e.degree = 3 → (p.coeff e).linear = 0) :
    JetEq 3 p (AmplitudeTwo.insertQuadraticDisk (cubicDiskForm (doubledCubicStrength p))) := by
  intro e he
  let i := e 0
  let j := e 1
  have heq : e = cubicIndex i j := by
    ext d
    fin_cases d <;> simp [i,j,cubicIndex,Finsupp.add_apply]
  rw [heq,cubicIndex_degree] at he
  rw [heq,AmplitudeTwo.coeff_insertQuadraticDisk]
  have hForm : cubicDiskForm (doubledCubicStrength p) =
      monomial (cubicIndex 3 0) (doubledCubicStrength p 0) +
      monomial (cubicIndex 2 1) (doubledCubicStrength p 1) +
      monomial (cubicIndex 1 2) (doubledCubicStrength p 2) +
      monomial (cubicIndex 0 3) (doubledCubicStrength p 3) := by
    simp only [cubicDiskForm,← cubicIndex_monomial,pow_zero,pow_one,mul_one]
  rw [hForm]
  by_cases hdeg : i+j = 3
  · have hdeg' : (cubicIndex i j).degree = 3 := by rw [cubicIndex_degree,hdeg]
    have hi : i = 3-j := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    refine AmplitudeTwo.ext (h₀ _ hdeg') (h₁ _ hdeg') ?_
    rcases hj with hj|hj|hj|hj <;>
      simp only [hi,hj,AmplitudeTwo.pureQuadratic,AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply,coeff_monomial,cubicIndex_injective] <;>
      norm_num <;> rfl
  · have hlt : (cubicIndex i j).degree < 3 := by rw [cubicIndex_degree]; omega
    have hnone (a b : ℕ) (hab : a+b = 3) : cubicIndex a b ≠ cubicIndex i j := by
      rw [ne_eq,cubicIndex_injective]
      rintro ⟨rfl,rfl⟩
      exact hdeg hab
    rw [hp _ hlt]
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_monomial,
      ite_eq_right (hnone 3 0 (by decide)),ite_eq_right (hnone 2 1 (by decide)),
      ite_eq_right (hnone 1 2 (by decide)),ite_eq_right (hnone 0 3 (by decide)),zero_add]
    rfl

/-- At second parameter order the strength correction only sees the
reference weight. In the normalized circular coordinates it is two. -/
theorem cubicStrengthMode_normalizedMetric (p : DiskPolynomial (AmplitudeTwo ℂ))
    (weight : AmplitudeTwo ℂ) (hw : weight.constant = 2)
    (hp : VanishesBelow 3 p)
    (h₀ : ∀ e : Fin 2 →₀ ℕ, e.degree = 3 → (p.coeff e).constant = 0)
    (h₁ : ∀ e : Fin 2 →₀ ℕ, e.degree = 3 → (p.coeff e).linear = 0) :
    JetEq 3 (C weight*p)
      (2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm (doubledCubicStrength p))) := by
  have h := (show JetEq 3 (C weight) (C weight) from fun _ _ => rfl).mul
    (cubicStrengthMode_identify p hp h₀ h₁)
  intro e he
  rw [h e he,show (2 : DiskPolynomial (AmplitudeTwo ℂ)) = C (2 : AmplitudeTwo ℂ) by
      rw [map_ofNat],
    AmplitudeTwo.mul_insertQuadraticDisk,AmplitudeTwo.mul_insertQuadraticDisk,map_C,map_C,
    AmplitudeTwo.constantHom_apply,AmplitudeTwo.constantHom_apply,hw,(by
      exact map_ofNat AmplitudeTwo.constantHom 2 :
      (2 : AmplitudeTwo ℂ).constant = 2)]

end

end GarrenBoozer.Pressure
