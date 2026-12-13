import GarrenBoozer.Vacuum.RealizedJets

namespace GarrenBoozer.Vacuum

open Polynomial

noncomputable section

/-- Up to order three, the analytic inverse of (1+ξ) is replaced by its
explicit polynomial. The input potential polynomial is already centered at (R=1). -/
def strengthPolynomial (x : ℂ) (p : ℂ[X]) : ℂ[X] :=
  -p.derivative - C x*((1-X+X^2-X^3)*p)

/-- The exact error of the cubic inverse approximation. -/
theorem strengthPolynomial_remainder (x ξ : ℂ) (p : ℂ[X]) (h : 1+ξ ≠ 0) :
    -p.derivative.eval ξ - x*p.eval ξ/(1+ξ) - (strengthPolynomial x p).eval ξ =
      -x*p.eval ξ*ξ^4/(1+ξ) := by
  simp [strengthPolynomial]
  field_simp
  ring

def strengthCoefficient (x : ℂ) (U : ℂ[X][X]) (i j : ℕ) : ℂ :=
  (strengthPolynomial x ((U.coeff j).taylor 1)).coeff i

set_option maxHeartbeats 700000 in
/-- The seven strength coefficients used in the vacuum bound come from
ordinary differentiation and analytic division by the physical radius. -/
theorem strengthPolynomial_cubicJet (x : ℂ) (U : ℂ[X][X]) :
    (potentialJetOf U).strength x =
      ⟨strengthCoefficient x U 2 0, strengthCoefficient x U 1 1,
       strengthCoefficient x U 0 2, strengthCoefficient x U 3 0,
       strengthCoefficient x U 2 1, strengthCoefficient x U 1 2,
       strengthCoefficient x U 0 3⟩ := by
  unfold PotentialJet.strength
  congr 1 <;> dsimp [potentialJetOf, meridionalCoeff, strengthCoefficient, strengthPolynomial]
  all_goals
    norm_num only [sub_mul, add_mul, one_mul, coeff_sub, coeff_add, coeff_neg,
      coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_X_mul_zero, coeff_derivative]
    simp only [ite_true, ite_false]
    ring

theorem strengthPolynomial_lowerZero (x : ℂ) (U : ℂ[X][X]) :
    (potentialJetOf U).LowerZero x ↔
      strengthCoefficient x U 0 0 = 0 ∧ strengthCoefficient x U 1 0 = 0 ∧
      strengthCoefficient x U 0 1 = 0 := by
  have e00 : strengthCoefficient x U 0 0 =
      -((potentialJetOf U).u10+x*(potentialJetOf U).u00) := by
    dsimp [potentialJetOf, meridionalCoeff, strengthCoefficient, strengthPolynomial]
    norm_num only [sub_mul, add_mul, one_mul, coeff_sub, coeff_add, coeff_neg,
      coeff_C_mul, coeff_X_pow_mul', coeff_X_mul_zero, coeff_derivative]
    simp only [ite_false]
    ring
  have e10 : strengthCoefficient x U 1 0 =
      -(2*(potentialJetOf U).u20+(x+1)*(potentialJetOf U).u10) +
        ((potentialJetOf U).u10+x*(potentialJetOf U).u00) := by
    dsimp [potentialJetOf, meridionalCoeff, strengthCoefficient, strengthPolynomial]
    norm_num only [sub_mul, add_mul, one_mul, coeff_sub, coeff_add, coeff_neg,
      coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative]
    simp only [ite_false]
    ring
  have e01 : strengthCoefficient x U 0 1 =
      -((potentialJetOf U).u11+x*(potentialJetOf U).u01) := by
    dsimp [potentialJetOf, meridionalCoeff, strengthCoefficient, strengthPolynomial]
    norm_num only [sub_mul, add_mul, one_mul, coeff_sub, coeff_add, coeff_neg,
      coeff_C_mul, coeff_X_pow_mul', coeff_X_mul_zero, coeff_derivative]
    simp only [ite_false]
    ring
  rw [e00,e10,e01]
  constructor
  · intro h
    simp [h.c00,h.c10,h.c01]
  · rintro ⟨a,b,c⟩
    exact ⟨by linear_combination -a, by linear_combination -a-b, by linear_combination -c⟩

end
end GarrenBoozer.Vacuum
