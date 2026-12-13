import GarrenBoozer.Vacuum.ModalPotential
import GarrenBoozer.Vacuum.FiniteVacuum

namespace GarrenBoozer.Vacuum

open Polynomial

noncomputable section

/-- Taylor coefficient of `ξ^i Z^j` in `U(1+ξ,Z)`. -/
def meridionalCoeff (U : ℂ[X][X]) (i j : ℕ) : ℂ := ((U.coeff j).taylor 1).coeff i

def potentialJetOf (U : ℂ[X][X]) : PotentialJet ℂ :=
  ⟨meridionalCoeff U 0 0, meridionalCoeff U 1 0, meridionalCoeff U 0 1,
   meridionalCoeff U 2 0, meridionalCoeff U 1 1, meridionalCoeff U 0 2,
   meridionalCoeff U 3 0, meridionalCoeff U 2 1, meridionalCoeff U 1 2,
   meridionalCoeff U 0 3, meridionalCoeff U 4 0, meridionalCoeff U 3 1,
   meridionalCoeff U 2 2, meridionalCoeff U 1 3, meridionalCoeff U 0 4⟩

/-- The six equations used at the vacuum jet interface are its actual Taylor
coefficients in the polynomial differential equation. -/
theorem polynomial_modal_jet (m : ℕ) (U : ℂ[X][X]) (h : modalPde m U) :
    (potentialJetOf U).Harmonic ((m : ℂ)^2) := by
  let q := fun j : ℕ => (U.coeff j).taylor (1 : ℂ)
  have hh (j : ℕ) :
      (X^2+C 2*X+1)*((q j).derivative.derivative +
        C (((j+2 : ℕ) : ℂ) * ((j+1 : ℕ) : ℂ)) * q (j+2)) +
      (X+1)*(q j).derivative - C ((m : ℂ)^2)*q j = 0 := by
    have hj := h j
    dsimp only at hj
    have hc : U.derivative.derivative.coeff j =
        C (((j+2 : ℕ) : ℂ) * ((j+1 : ℕ) : ℂ)) * U.coeff (j+2) := by
      rw [coeff_derivative, coeff_derivative, map_mul, C_eq_natCast, C_eq_natCast]
      change U.coeff (j+1+1) * ((j+1 : ℕ) + 1 : ℂ[X]) * ((j : ℕ) + 1 : ℂ[X]) = _
      push_cast
      ring
    rw [hc] at hj
    have ht := congrArg (Polynomial.taylor (1 : ℂ)) hj
    simp only [taylor_mul, taylor_pow, taylor_X, taylor_C, map_add, map_sub, map_zero,
      taylor_derivative, C_1] at ht
    have hR : ((X+1 : ℂ[X])^2) = X^2+C 2*X+1 := by
      rw [show (C (2 : ℂ) : ℂ[X]) = 2 from C_eq_natCast 2]
      ring
    rw [hR] at ht
    simpa only [q] using ht
  have hz (i j : ℕ) := congrArg (fun p : ℂ[X] => p.coeff i) (hh j)
  constructor
  case' c00 => have e := hz 0 0
  case' c10 => have e := hz 1 0
  case' c01 => have e := hz 0 1
  case' c20 => have e := hz 2 0
  case' c11 => have e := hz 1 1
  case' c02 => have e := hz 0 2
  all_goals
    norm_num only [q, add_mul, one_mul, mul_assoc (C (2 : ℂ)) X, coeff_add, coeff_sub,
      coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_X_mul_zero,
      coeff_derivative, coeff_zero] at e
    simp only [ite_true, ite_false] at e
    dsimp [potentialJetOf, meridionalCoeff]
    linear_combination e

/-- A fourth-order formal harmonic potential jet at the unit circle is
the Taylor jet of a polynomial solution of the exact modal PDE. -/
theorem realize_potentialJet (m : ℕ) (hm : 2 ≤ m) (p : PotentialJet ℂ)
    (hp : p.Harmonic ((m : ℂ)^2)) :
    ∃ U : ℂ[X][X], modalPde m U ∧ potentialJetOf U = p := by
  let f := fun i => [p.u00,p.u10,p.u20,p.u30,p.u40].getD i 0
  let g := fun i => [p.u01,p.u11,p.u21,p.u31].getD i 0
  obtain ⟨U,hf,hg,hU⟩ := exists_modal_harmonicPolynomial m hm f g
  refine ⟨U,hU,?_⟩
  let a := potentialJetOf U
  have f' (i : ℕ) (hi : i ≤ 4) : meridionalCoeff U i 0 = f i := hf i hi
  have g' (i : ℕ) (hi : i ≤ 3) : meridionalCoeff U i 1 = g i := by
    simpa [coeff_derivative, meridionalCoeff] using hg i hi
  have e00 : a.u00 = p.u00 := f' 0 (by decide)
  have e10 : a.u10 = p.u10 := f' 1 (by decide)
  have e20 : a.u20 = p.u20 := f' 2 (by decide)
  have e30 : a.u30 = p.u30 := f' 3 (by decide)
  have e40 : a.u40 = p.u40 := f' 4 (by decide)
  have e01 : a.u01 = p.u01 := g' 0 (by decide)
  have e11 : a.u11 = p.u11 := g' 1 (by decide)
  have e21 : a.u21 = p.u21 := g' 2 (by decide)
  have e31 : a.u31 = p.u31 := g' 3 (by decide)
  have ha : a.Harmonic ((m : ℂ)^2) := polynomial_modal_jet m U hU
  have e02 : a.u02 = p.u02 := by
    linear_combination (ha.c00 - hp.c00 - 2*e20 - e10 + (m : ℂ)^2*e00)/2
  have e12 : a.u12 = p.u12 := by
    linear_combination (ha.c10 - hp.c10 - 6*e30 - 6*e20 - 4*e02 - (1-(m : ℂ)^2)*e10)/2
  have e03 : a.u03 = p.u03 := by
    linear_combination (ha.c01 - hp.c01 - 2*e21 - e11 + (m : ℂ)^2*e01)/6
  have e22 : a.u22 = p.u22 := by
    linear_combination (ha.c20 - hp.c20 - 12*e40 - 15*e30 - 4*e12 -
      (4-(m : ℂ)^2)*e20 - 2*e02)/2
  have e13 : a.u13 = p.u13 := by
    linear_combination (ha.c11 - hp.c11 - 6*e31 - 6*e21 - 12*e03 - (1-(m : ℂ)^2)*e11)/6
  have e04 : a.u04 = p.u04 := by
    linear_combination (ha.c02 - hp.c02 - 2*e22 - e12 + (m : ℂ)^2*e02)/12
  change a = p
  cases ha' : a
  cases p
  simp_all

/-- An actual polynomial modal solution realizes the joint sharp strength
coefficients of Theorem 2 at every integer absolute mode at least two. -/
theorem joint_harmonic_attainment (m : ℕ) (hm : 2 ≤ m) (F G : ℂ) :
    ∃ U : ℂ[X][X], modalPde m U ∧
      let p := potentialJetOf U
      let g := p.strength ((m : ℂ)^2)
      p.u10 = F ∧ p.u01 = G ∧ p.LowerZero ((m : ℂ)^2) ∧
        rmsSq (quadraticTrace g) + rmsSq (cubicTrace g) = optimalSq ((m : ℝ)^2) F G := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  obtain ⟨p,pF,pG,hp,hl,hg⟩ := vacuum_jet_joint_sharp ((m : ℝ)^2) (pow_ne_zero _ hm') F G
  have hp' : p.Harmonic ((m : ℂ)^2) := by exact_mod_cast hp
  obtain ⟨U,hU,he⟩ := realize_potentialJet m hm p hp'
  refine ⟨U,hU,?_⟩
  dsimp only
  rw [he]
  exact ⟨pF,pG,by exact_mod_cast hl,by exact_mod_cast hg⟩

/-- A compatible pair of quadratic and cubic strength jets is realized by
the Taylor coefficients of a polynomial modal solution. -/
theorem realize_compatible_strength (m : ℕ) (hm : 2 ≤ m) (F G : ℂ) (g : Jets ℂ)
    (h1 : row1 g = ((m : ℂ)^2-1)*F)
    (h2 : row2 g = -((m : ℂ)^2-1)*(m : ℂ)^2*G)
    (h3 : row3 g = -((m : ℂ)^2-1)*(m : ℂ)^2*F) :
    ∃ U : ℂ[X][X], modalPde m U ∧
      let p := potentialJetOf U
      p.u10 = F ∧ p.u01 = G ∧ p.LowerZero ((m : ℂ)^2) ∧ p.strength ((m : ℂ)^2) = g := by
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  obtain ⟨p,pF,pG,hp,hl,hg⟩ := PotentialJet.realize_compatible_jet
    ((m : ℂ)^2) F G (pow_ne_zero _ hn) g h1 h2 h3
  obtain ⟨U,hU,he⟩ := realize_potentialJet m hm p hp
  exact ⟨U,hU,by dsimp only; rw [he]; exact ⟨pF,pG,hl,hg⟩⟩

/-- Pure radial displacement realizes the squared lower bound in degree two. -/
theorem quadratic_harmonic_attainment (m : ℕ) (hm : 2 ≤ m) (F : ℂ) :
    ∃ U : ℂ[X][X], modalPde m U ∧
      let p := potentialJetOf U
      p.u10 = F ∧ p.u01 = 0 ∧ p.LowerZero ((m : ℂ)^2) ∧
        rmsSq (quadraticTrace (p.strength ((m : ℂ)^2))) =
          ((m : ℝ)^2-1)^2*Complex.normSq F/4 := by
  let a := ((m : ℂ)^2-1)*F
  let w := -((m : ℂ)^2-1)*(m : ℂ)^2*F
  let g : Jets ℂ := ⟨a/2,0,a/2,0,0,w-7*a/2,0⟩
  obtain ⟨U,hU,pF,pG,hl,hg⟩ := realize_compatible_strength m hm F 0 g
    (by dsimp [g,row1]; ring) (by simp [g,row2]) (by dsimp [g,row3,w]; ring)
  refine ⟨U,hU,pF,pG,hl,?_⟩
  rw [hg, quadratic_rms]
  simp [g, a, quadraticSq, energy₂, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  ring

/-- Pure vertical displacement with zero degree two realizes the squared
lower bound in degree three. -/
theorem cubic_harmonic_attainment (m : ℕ) (hm : 2 ≤ m) (G : ℂ) :
    ∃ U : ℂ[X][X], modalPde m U ∧
      let p := potentialJetOf U
      let g := p.strength ((m : ℂ)^2)
      p.u10 = 0 ∧ p.u01 = G ∧ p.LowerZero ((m : ℂ)^2) ∧
      g.g20 = 0 ∧ g.g11 = 0 ∧ g.g02 = 0 ∧
        rmsSq (cubicTrace g) = ((m : ℝ)^2*((m : ℝ)^2-1))^2*Complex.normSq G/32 := by
  let b := -((m : ℂ)^2-1)*(m : ℂ)^2*G
  let g : Jets ℂ := ⟨0,0,0,0,b/4,0,b/4⟩
  obtain ⟨U,hU,pF,pG,hl,hg⟩ := realize_compatible_strength m hm 0 G g
    (by simp [g,row1]) (by dsimp [g,row2,b]; ring) (by simp [g,row3])
  refine ⟨U,hU,pF,pG,hl,?_⟩
  rw [hg,cubic_rms]
  refine ⟨rfl,rfl,rfl,?_⟩
  simp [g,b,cubicSq,energy₃,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  ring

end
end GarrenBoozer.Vacuum
