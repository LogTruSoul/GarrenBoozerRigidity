import GarrenBoozer.Foundations.QuarticDiscriminant
import GarrenBoozer.Pressure.ResonanceRoots

/-! The discriminant factorization and the isolated transition in the pressure resonance quartic. -/

namespace GarrenBoozer.Pressure

noncomputable section

def resonanceDiscriminantFactor (x : ℝ) : ℝ :=
  151319880234239472*x^9 - 6597855594294951672*x^8 - 31780603804780769904*x^7 +
  58257827129237435973*x^6 + 237900002869042148880*x^5 - 257306656882740204600*x^4 -
  235382632215347145312*x^3 + 49450108968613401552*x^2 - 57269422569422872704*x +
  176009068269651200

theorem resonancePolynomial_discr_factorization (x : ℝ) :
    (resonancePolynomial x).discr =
      159939757894389871700606976*(7*x+4)^2*resonanceDiscriminantFactor x := by
  have hcoeff :
      (resonancePolynomial x).coeff 4 = 448084224 ∧
      (resonancePolynomial x).coeff 3 = 74680704*x + 1059754752 ∧
      (resonancePolynomial x).coeff 2 = -18670176*x^2+143138016*x+866293344 ∧
      (resonancePolynomial x).coeff 1 = 1555848*x^2+72306360*x+278609520 ∧
      (resonancePolynomial x).coeff 0 = 1166886*x^3+4244184*x^2+6728862*x+26094521 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num only [resonancePolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
  obtain ⟨h₄, h₃, h₂, h₁, h₀⟩ := hcoeff
  rw [Polynomial.discr_of_natDegree_eq_four (resonancePolynomial_natDegree x)]
  rw [h₄, h₃, h₂, h₁, h₀, resonanceDiscriminantFactor]
  ring

private def discriminantInversePolynomial (z : ℝ) : ℝ :=
  151319880234239472 - 1150339905862330680*z - 155751731807297287536*z^2 -
  2973942709509491068923*z^3 - 27807935417553076459128*z^4 - 151415656633616857505352*z^5 -
  502756187975040565877472*z^6 - 1002363392103124913605296*z^7 -
  1101137949211551991735296*z^8 - 511561907983337233629184*z^9

private theorem discriminantInverse_strictAnti :
    StrictAntiOn discriminantInversePolynomial (Set.Ici 0) := by
  intro a ha b _ hab
  have hp₂ := pow_le_pow_left₀ ha hab.le 2
  have hp₃ := pow_le_pow_left₀ ha hab.le 3
  have hp₄ := pow_le_pow_left₀ ha hab.le 4
  have hp₅ := pow_le_pow_left₀ ha hab.le 5
  have hp₆ := pow_le_pow_left₀ ha hab.le 6
  have hp₇ := pow_le_pow_left₀ ha hab.le 7
  have hp₈ := pow_le_pow_left₀ ha hab.le 8
  have hp₉ := pow_le_pow_left₀ ha hab.le 9
  unfold discriminantInversePolynomial
  linarith only [hab, hp₂, hp₃, hp₄, hp₅, hp₆, hp₇, hp₈, hp₉]

private theorem resonanceDiscriminantFactor_shift (x : ℝ) (hx : x ≠ 4) :
    resonanceDiscriminantFactor x =
      (x-4)^9 * discriminantInversePolynomial ((x-4)⁻¹) := by
  unfold resonanceDiscriminantFactor discriminantInversePolynomial
  field_simp [sub_ne_zero.mpr hx]
  ring

private theorem resonanceDiscriminantFactor_exists_isolated :
    ∃ x : ℝ, x ∈ Set.Ioo (239/5) (287/6) ∧ resonanceDiscriminantFactor x = 0 := by
  have hl : resonanceDiscriminantFactor (239/5) < 0 := by
    norm_num [resonanceDiscriminantFactor]
  have hu : 0 < resonanceDiscriminantFactor (287/6) := by
    norm_num [resonanceDiscriminantFactor]
  have hc : Continuous resonanceDiscriminantFactor := by
    unfold resonanceDiscriminantFactor
    fun_prop
  have himage : (0 : ℝ) ∈ resonanceDiscriminantFactor '' Set.Icc (239/5) (287/6) :=
    intermediate_value_Icc (by norm_num) hc.continuousOn ⟨hl.le, hu.le⟩
  obtain ⟨z, hz, hz0⟩ := himage
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hz0⟩
  · intro e
    exact hl.ne (e.symm ▸ hz0)
  · intro e
    exact hu.ne' (e ▸ hz0)

private theorem resonanceDiscriminantFactor_unique_root :
    ∃! x : ℝ, 4 ≤ x ∧ resonanceDiscriminantFactor x = 0 := by
  obtain ⟨z, hz, hz0⟩ := resonanceDiscriminantFactor_exists_isolated
  have hz4 : (4 : ℝ) < z := lt_trans (by norm_num) hz.1
  refine ⟨z, ⟨hz4.le, hz0⟩, ?_⟩
  rintro x ⟨hx, hx0⟩
  have hx4 : (4 : ℝ) < x := by
    by_contra! h
    have h0 : x = 4 := le_antisymm h hx
    subst x
    norm_num [resonanceDiscriminantFactor] at hx0
  have hv (y : ℝ) (hy : 4 < y) (hy0 : resonanceDiscriminantFactor y = 0) :
      discriminantInversePolynomial ((y-4)⁻¹) = 0 := by
    rw [resonanceDiscriminantFactor_shift y hy.ne'] at hy0
    exact (mul_eq_zero.mp hy0).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hy.ne'))
  have hxe := hv x hx4 hx0
  have hze := hv z hz4 hz0
  have hposx : 0 < x-4 := sub_pos.mpr hx4
  have hposz : 0 < z-4 := sub_pos.mpr hz4
  have he : (x-4)⁻¹ = (z-4)⁻¹ :=
    discriminantInverse_strictAnti.injOn (inv_nonneg.mpr hposx.le)
      (inv_nonneg.mpr hposz.le) (hxe.trans hze.symm)
  have hsub : x-4 = z-4 := inv_injective he
  linarith only [hsub]

private theorem resonanceDiscriminantFactor_isolates_root (x : ℝ) (hx : 4 ≤ x)
    (hz : resonanceDiscriminantFactor x = 0) : 239/5 < x ∧ x < 287/6 := by
  obtain ⟨z, hzI, hz0⟩ := resonanceDiscriminantFactor_exists_isolated
  obtain ⟨w, _, hw⟩ := resonanceDiscriminantFactor_unique_root
  have hzw := hw z ⟨(by norm_num : (4 : ℝ) ≤ 239/5).trans hzI.1.le, hz0⟩
  have hxw := hw x ⟨hx, hz⟩
  exact (hxw.trans hzw.symm) ▸ hzI

private theorem resonancePolynomial_discr_eq_zero_iff (x : ℝ) (hx : 4 ≤ x) :
    (resonancePolynomial x).discr = 0 ↔ resonanceDiscriminantFactor x = 0 := by
  have hp : 0 < 7*x+4 := by linarith
  rw [resonancePolynomial_discr_factorization]
  have hscale : (159939757894389871700606976 : ℝ)*(7*x+4)^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ hp.ne')
  exact mul_eq_zero_iff_left hscale

theorem resonancePolynomial_discr_unique_root :
    ∃! x : ℝ, 4 ≤ x ∧ (resonancePolynomial x).discr = 0 := by
  obtain ⟨x, ⟨hx, hz⟩, hu⟩ := resonanceDiscriminantFactor_unique_root
  exact ⟨x, ⟨hx, (resonancePolynomial_discr_eq_zero_iff x hx).2 hz⟩,
    fun y hy => hu y ⟨hy.1, (resonancePolynomial_discr_eq_zero_iff y hy.1).1 hy.2⟩⟩

theorem resonancePolynomial_discr_root_isolated (x : ℝ) (hx : 4 ≤ x)
    (hz : (resonancePolynomial x).discr = 0) : 239/5 < x ∧ x < 287/6 :=
  resonanceDiscriminantFactor_isolates_root x hx
    ((resonancePolynomial_discr_eq_zero_iff x hx).1 hz)

theorem resonancePolynomial_discr_nonzero_at_natural_square (m : ℕ) (hm : 2 ≤ m) :
    (resonancePolynomial ((m : ℝ)^2)).discr ≠ 0 := by
  intro hz
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 4 ≤ (m : ℝ)^2 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hm₂ 2 using 1 <;> norm_num
  obtain ⟨hl, hu⟩ := resonancePolynomial_discr_root_isolated ((m : ℝ)^2) hx hz
  by_cases h : m ≤ 6
  · have h₆ : (m : ℝ) ≤ 6 := by exact_mod_cast h
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ m) h₆ 2
    linarith
  · have h₇ : (7 : ℝ) ≤ m := by exact_mod_cast (show 7 ≤ m by omega)
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) h₇ 2
    linarith

end

end GarrenBoozer.Pressure
