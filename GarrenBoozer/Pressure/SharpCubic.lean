import GarrenBoozer.Foundations.ConstrainedNorm
import GarrenBoozer.Vacuum.PoloidalRMS
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace GarrenBoozer.Pressure

open scoped InnerProductSpace

noncomputable section

abbrev Coefficients := Fin 4 → ℂ

def strengthSq (z : Coefficients) : ℝ :=
  Vacuum.rmsSq (Vacuum.cubicTrace ⟨0,0,0,z 0,z 1,z 2,z 3⟩)

def cubicCoordinates (z : Coefficients) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![2*z 0, z 0+z 2, z 1+z 3, 2*z 3]

def cubicCoefficients (w : EuclideanSpace ℂ (Fin 4)) : Coefficients :=
  ![w 0/2, w 2-w 3/2, w 1-w 0/2, w 3/2]

theorem cubicCoordinates_cubicCoefficients (w : EuclideanSpace ℂ (Fin 4)) :
    cubicCoordinates (cubicCoefficients w) = w := by
  ext i
  fin_cases i <;> simp [cubicCoordinates, cubicCoefficients] <;> ring

theorem strengthSq_coordinates (z : Coefficients) :
    strengthSq z = ‖cubicCoordinates z‖^2/16 := by
  rw [strengthSq, Vacuum.cubic_rms, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four, cubicCoordinates, Vacuum.cubicSq, Vacuum.energy₃,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

def cubicCovector (q : Coefficients) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![star ((q 0-q 2)/2), star (q 2), star (q 1), star ((q 3-q 1)/2)]

def pairing (q z : Coefficients) : ℂ := ∑ i, q i*z i

theorem pairing_coordinates (q z : Coefficients) :
    ⟪cubicCovector q, cubicCoordinates z⟫_ℂ = pairing q z := by
  have htwo : (starRingEnd ℂ) 2 = 2 := star_ofNat 2
  simp [PiLp.inner_apply, Fin.sum_univ_four, cubicCovector, cubicCoordinates, pairing, htwo]
  ring

theorem cubicCovector_ne_zero (q : Coefficients) (hq : q ≠ 0) : cubicCovector q ≠ 0 := by
  intro hv
  apply hq
  have hi (i : Fin 4) := congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v i) hv
  have h1 := hi 2
  have h2 := hi 1
  have h0 := hi 0
  have h3 := hi 3
  simp [cubicCovector] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp_all

/-- The exact sharp cubic RMS for one complex obstruction row. The squared
dual norm is `16 * ‖cubicCovector q‖²` in the poloidal metric. -/
theorem sharp_cubic_constraint (q : Coefficients) (hq : q ≠ 0) (b : ℂ) :
    let v := cubicCovector q
    let z := cubicCoefficients ((b / ((‖v‖^2 : ℝ) : ℂ)) • v)
    pairing q z = b ∧ strengthSq z = Complex.normSq b / (16*‖v‖^2) ∧
      ∀ w : Coefficients, pairing q w = b → strengthSq z ≤ strengthSq w := by
  let v := cubicCovector q
  let p := (b / ((‖v‖^2 : ℝ) : ℂ)) • v
  let z := cubicCoefficients p
  obtain ⟨hp,hn,hmin⟩ := single_constraint_minimum v (cubicCovector_ne_zero q hq) b
  change ⟪v,p⟫_ℂ = b at hp
  change ‖p‖^2 = Complex.normSq b / ‖v‖^2 at hn
  change pairing q z = b ∧ strengthSq z = _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← pairing_coordinates, show cubicCoordinates z = p from cubicCoordinates_cubicCoefficients p]
    exact hp
  · rw [strengthSq_coordinates, show cubicCoordinates z = p from cubicCoordinates_cubicCoefficients p, hn]
    ring
  · intro w hw
    rw [strengthSq_coordinates, strengthSq_coordinates,
      show cubicCoordinates z = p from cubicCoordinates_cubicCoefficients p]
    exact div_le_div_of_nonneg_right
      (hmin (cubicCoordinates w) ((pairing_coordinates q w).trans hw)) (by norm_num)

end
end GarrenBoozer.Pressure
