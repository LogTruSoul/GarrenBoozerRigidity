import GarrenBoozer.Generic.ChartSixQuadratic113Forcing
import GarrenBoozer.Generic.CircularModalConstantRows

namespace GarrenBoozer.Generic.ChartSixQuadratic113

open DiskCoefficientEvaluation NearAxis

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

/-- The constant coefficients of the verified modal computation give the static rows. -/
theorem chartSix_staticRows113 : circularConstantRows x y = 0 := by
  have hD (v : A) : (D v).constant = 0 := rfl
  have hb₀ : b₀.constant = 0 := by
    simp only [b₀, b, AmplitudeTwo.constant_sub, AmplitudeTwo.constant_mul, hD,
      show σ.constant = 0 from rfl, zero_mul, mul_zero, sub_zero]
  have hRow (j : Fin 3) : (rows x y E D κ τ ν σ j).constant = 0 := by
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · rw [rows_cubic_zero113, F₂10_checked]
      simp only [AmplitudeTwo.constant_add, AmplitudeTwo.constant_mul, hD, hb₀,
        zero_mul, mul_zero, add_zero] <;> ext i <;> fin_cases i <;> decide +kernel
    · rw [rows_cubic_later113.1, F₃20_checked]
      simp only [AmplitudeTwo.constant_add, AmplitudeTwo.constant_mul, hD, hb₀,
        zero_mul, mul_zero, add_zero] <;> ext i <;> fin_cases i <;> decide +kernel
    · rw [rows_cubic_later113.2, F₃02_checked]
      ext i <;> fin_cases i <;> decide +kernel
  funext j
  have h := (frequencyRows_constant_eq x y S d.val κ τ ν σ rfl rfl rfl rfl j).symm.trans (hRow j)
  exact congrArg (fun a : R => a.coeff 0) h

end GarrenBoozer.Generic.ChartSixQuadratic113
