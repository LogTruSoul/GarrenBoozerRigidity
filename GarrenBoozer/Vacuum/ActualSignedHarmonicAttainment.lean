import GarrenBoozer.Vacuum.ActualHarmonicAttainment
import GarrenBoozer.Vacuum.RealHarmonicRestoration
import Mathlib.Analysis.Calculus.Deriv.Star

namespace GarrenBoozer.Vacuum

open Polynomial
open scoped ComplexConjugate

/-- The normalized signed Fourier coefficient, namely (V_m/(im)). -/
noncomputable def realVacuumNormalizedMode (m : ℤ) (V : ℝ → ℝ → ℝ → ℝ)
    (R Z : ℝ) : ℂ :=
  geometricAngularMode m (V R Z) / ((m : ℂ)*Complex.I)

/-- The actual first-order fixed-label strength associated with the
normalized mode of a real harmonic potential. -/
noncomputable def realVacuumStrengthMode (m : ℤ) (V : ℝ → ℝ → ℝ → ℝ)
    (R Z : ℝ) : ℂ :=
  -deriv (fun r : ℝ => realVacuumNormalizedMode m V r Z) R -
    (m : ℂ)^2 * realVacuumNormalizedMode m V R Z / (R : ℂ)

private theorem real_deriv_conj (f : ℝ → ℂ) :
    deriv (fun t => conj (f t)) = fun t => conj (deriv f t) := by
  exact deriv.star' (f := f)

private theorem real_iteratedDeriv_conj (f : ℝ → ℂ) (n : ℕ) :
    iteratedDeriv n (fun t => conj (f t)) = fun t => conj (iteratedDeriv n f t) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [iteratedDeriv_succ,ih,real_deriv_conj]

private theorem evaluatedTaylorCoeff_conj (f : ℝ → ℝ → ℂ) (i j : ℕ) :
    evaluatedTaylorCoeff (fun r z => conj (f r z)) i j =
      conj (evaluatedTaylorCoeff f i j) := by
  unfold evaluatedTaylorCoeff
  simp_rw [real_iteratedDeriv_conj]
  simp

/-- The real restoration of an evaluated modal potential has exactly
the signed normalized coefficient and strength function corresponding
to the ordinary Taylor data. Negative frequencies conjugate both. -/
theorem restoredVacuumPotential_signed_functions (m : ℤ) (hm : m ≠ 0)
    (U : ℂ[X][X]) :
    let n := m.natAbs
    let V := restoredVacuumPotential n U
    let u := fun r z : ℝ => U.evalEval (r : ℂ) (z : ℂ)
    realVacuumNormalizedMode m V = (fun r z => if m < 0 then conj (u r z) else u r z) ∧
      realVacuumStrengthMode m V =
        (fun r z => if m < 0 then conj (evaluatedModalStrength n U r z)
          else evaluatedModalStrength n U r z) := by
  intro n V u
  have hn : n ≠ 0 := fun ht => hm (Int.natAbs_eq_zero.mp ht)
  have hd : (n : ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
  have hnZ : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hSquare : (m : ℂ)^2 = (n : ℂ)^2 := by
    rcases Int.natAbs_eq m with h | h
    · have hc : (m : ℂ) = (n : ℂ) := by exact_mod_cast (show m = (n : ℤ) from h)
      rw [hc]
    · have hc : (m : ℂ) = -(n : ℂ) := by exact_mod_cast (show m = -(n : ℤ) from h)
      rw [hc,neg_sq]
  have hU : realVacuumNormalizedMode m V = fun r z => if m < 0 then conj (u r z) else u r z := by
    funext r z
    rcases Int.natAbs_eq m with h | h
    · have h' : m = (n : ℤ) := h
      have hmPos : 0 ≤ m := h' ▸ hnZ.le
      rw [ite_eq_right (not_lt.mpr hmPos),realVacuumNormalizedMode,h']
      rw [show V = restoredVacuumPotential n U from rfl,restoredVacuumPotential_positiveMode n hn]
      push_cast
      exact mul_div_cancel_left₀ _ hd
    · have h' : m = -(n : ℤ) := h
      have hmNeg : m < 0 := by rw [h']; omega
      rw [ite_eq_left hmNeg,realVacuumNormalizedMode,h']
      rw [show V = restoredVacuumPotential n U from rfl,restoredVacuumPotential_negativeMode n hn]
      have hc : conj ((n : ℂ)*Complex.I) = -((n : ℂ)*Complex.I) := by simp
      push_cast
      rw [map_mul,hc,neg_mul (n : ℂ) Complex.I]
      exact mul_div_cancel_left₀ (conj (u r z)) (neg_ne_zero.mpr hd)
  refine ⟨hU,?_⟩
  unfold realVacuumStrengthMode
  rw [hU,hSquare]
  by_cases hmneg : m < 0
  · simp only [ite_eq_left hmneg,real_deriv_conj,evaluatedModalStrength,map_sub,map_neg,map_div₀,map_mul,
      map_pow,map_natCast,Complex.conj_ofReal,u]
  · simp only [ite_eq_right hmneg,evaluatedModalStrength,u]

/-- The actual strength and displacement Taylor coefficients at any
signed nonzero frequency are the exact modal optimizer data, with the
negative-mode conjugacy of a real field. -/
theorem restoredVacuumPotential_signed_Taylor (m : ℤ) (hm : m ≠ 0)
    (U : ℂ[X][X]) (i j : ℕ) :
    let n := m.natAbs
    let V := restoredVacuumPotential n U
    let u := fun r z : ℝ => U.evalEval (r : ℂ) (z : ℂ)
    evaluatedTaylorCoeff (realVacuumNormalizedMode m V) i j =
      (if m < 0 then conj (evaluatedTaylorCoeff u i j) else evaluatedTaylorCoeff u i j) ∧
    evaluatedTaylorCoeff (realVacuumStrengthMode m V) i j =
      (if m < 0 then conj (evaluatedTaylorCoeff (evaluatedModalStrength n U) i j)
        else evaluatedTaylorCoeff (evaluatedModalStrength n U) i j) := by
  intro n V u
  obtain ⟨hu,hg⟩ := restoredVacuumPotential_signed_functions m hm U
  dsimp only at hu hg
  rw [show V = restoredVacuumPotential m.natAbs U from rfl,hu,hg]
  split_ifs <;> simp [evaluatedTaylorCoeff_conj,u,n]

/-- Real restoration preserves both ordinary poloidal Taylor RMS values
at either of its signed frequencies. -/
theorem restoredVacuumPotential_signed_rms (m : ℤ) (hm : m ≠ 0)
    (U : ℂ[X][X]) :
    let V := restoredVacuumPotential m.natAbs U
    let g := evaluatedTaylorJet (realVacuumStrengthMode m V)
    let gPositive := evaluatedTaylorJet (evaluatedModalStrength m.natAbs U)
    rmsSq (quadraticTrace g) = rmsSq (quadraticTrace gPositive) ∧
      rmsSq (cubicTrace g) = rmsSq (cubicTrace gPositive) := by
  intro V g gPositive
  by_cases h : m < 0
  · have hg (i j : ℕ) := (restoredVacuumPotential_signed_Taylor m hm U i j).2
    simp only [ite_eq_left h] at hg
    have h₂ (t : ℝ) : quadraticTrace g t = conj (quadraticTrace gPositive t) := by
      simp only [quadraticTrace,g,gPositive,V,evaluatedTaylorJet,hg,map_add,map_mul,Complex.conj_ofReal]
    have h₃ (t : ℝ) : cubicTrace g t = conj (cubicTrace gPositive t) := by
      simp only [cubicTrace,g,gPositive,V,evaluatedTaylorJet,hg,map_add,map_mul,Complex.conj_ofReal]
    simp only [rmsSq,h₂,h₃,Complex.normSq_conj,and_self]
  · have hg := (restoredVacuumPotential_signed_functions m hm U).2
    simp only [ite_eq_right h] at hg
    simp only [g,gPositive,V,hg,and_self]

/-- The joint optimum with prescribed signed displacement amplitudes is
realized by the Taylor coefficients of a real, locally harmonic potential.
The `modalPde` witness implies harmonicity via
`restoredVacuumPotential_harmonic`. -/
theorem joint_actual_signed_harmonic_attainment (m : ℤ) (hm : 2 ≤ m.natAbs) (F G : ℂ) :
    ∃ U : ℂ[X][X], modalPde m.natAbs U ∧
      let V := restoredVacuumPotential m.natAbs U
      let u := realVacuumNormalizedMode m V
      let g := realVacuumStrengthMode m V
      evaluatedTaylorCoeff u 1 0 = F ∧ evaluatedTaylorCoeff u 0 1 = G ∧
        evaluatedTaylorCoeff g 0 0 = 0 ∧ evaluatedTaylorCoeff g 1 0 = 0 ∧
        evaluatedTaylorCoeff g 0 1 = 0 ∧
        rmsSq (quadraticTrace (evaluatedTaylorJet g)) + rmsSq (cubicTrace (evaluatedTaylorJet g)) =
          optimalSq ((m.natAbs : ℝ)^2) F G := by
  have hm' : m ≠ 0 := by omega
  let FPositive := if m < 0 then conj F else F
  let GPositive := if m < 0 then conj G else G
  obtain ⟨U,hU,⟨hF,hG,h0,h10,h01⟩,hSharp⟩ :=
    joint_actual_harmonic_attainment m.natAbs hm FPositive GPositive
  refine ⟨U,hU,?_⟩
  dsimp only at hSharp ⊢
  have hu (i j : ℕ) := (restoredVacuumPotential_signed_Taylor m hm' U i j).1
  have hg (i j : ℕ) := (restoredVacuumPotential_signed_Taylor m hm' U i j).2
  obtain ⟨h₂,h₃⟩ := restoredVacuumPotential_signed_rms m hm' U
  rw [hu 1 0,hu 0 1,hg 0 0,hg 1 0,hg 0 1,h₂,h₃,hSharp,hF,hG,h0,h10,h01]
  by_cases h : m < 0 <;>
    simp [FPositive,GPositive,h,optimalSq,Complex.normSq_conj]

end GarrenBoozer.Vacuum
