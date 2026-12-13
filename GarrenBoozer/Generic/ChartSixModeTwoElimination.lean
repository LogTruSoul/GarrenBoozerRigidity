import GarrenBoozer.Generic.FiniteModeSupport
import GarrenBoozer.Generic.SymmetricWitnessInputs

namespace GarrenBoozer.Generic.SixWitness

open WitnessData

noncomputable section

def modeTwoCurvatureModel (c t : ℝ) : Fin 3 → ℝ := ![
  42375*c/22666-26703529747/624731625,
  -1566230858280625*c^2/28481713664948+6683464894889379943*c/24749627046782400
    -14464000*t/19015619-1434037198612018997882017/193870325434546319580000,
  -3764731759668125*c^2/199371995654636+71814003802381881521*c/1212731725292337600
    -80000000*t/19015619-214547871109963302763757/9231920258787919980000]

def modeTwoTorsionModel (c t : ℝ) : Fin 3 → ℝ := ![
  37500*c/1619+95328179/4079880,
  -1605761109718750*c^2/7120428416237-58447294423220825*c/216559236659346
    -25600000*t/2716517-72170605642521252032213/1266091921205200454400,
  -127781250*c^2/2621161-193338288491*c/4623728004+42689650239104303/3262502479622400]

def modeTwoParameter (c : ℝ) : ℝ :=
  Pressure.evalInt c chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ)

/-- The first minor is affine with a constant rational pivot. -/
theorem modeTwo_modelDifferential_affine (c t : ℝ) :
    modeTwoTorsionModel c t 0 * modeTwoCurvatureModel c t 1 -
      modeTwoCurvatureModel c t 0 * modeTwoTorsionModel c t 1 =
        -(3526978121600 / 8385887979 : ℝ) * (t - modeTwoParameter c) := by
  norm_num [modeTwoCurvatureModel, modeTwoTorsionModel, modeTwoParameter,
    chart6WitnessTNumerator, chart6WitnessTDenominator, Pressure.evalInt, Pressure.evalCoeffs]
  ring

theorem modeTwo_modelDifferential_zero_iff (c t : ℝ) :
    modeTwoTorsionModel c t 0 * modeTwoCurvatureModel c t 1 -
      modeTwoCurvatureModel c t 0 * modeTwoTorsionModel c t 1 = 0 ↔ t = modeTwoParameter c := by
  have hpivot : -(3526978121600 / 8385887979 : ℝ) ≠ 0 := by norm_num
  rw [modeTwo_modelDifferential_affine, mul_eq_zero]
  simp [hpivot, sub_eq_zero]

theorem modeTwo_modelDifferential_elimination (c : ℝ) :
    let k := modeTwoCurvatureModel c (modeTwoParameter c)
    let s := modeTwoTorsionModel c (modeTwoParameter c)
    s 0*k 1-k 0*s 1 = 0 := (modeTwo_modelDifferential_zero_iff _ _).mpr rfl

theorem modeTwo_modelAlgebraic_elimination (c : ℝ) :
    let k := modeTwoCurvatureModel c (modeTwoParameter c)
    let s := modeTwoTorsionModel c (modeTwoParameter c)
    s 0*k 2-k 0*s 2 = Pressure.evalInt c chart6WitnessQuartic/1818502833629946738453495636272400000 := by
  norm_num [modeTwoCurvatureModel,modeTwoTorsionModel,modeTwoParameter,chart6WitnessQuartic,
    chart6WitnessTNumerator,chart6WitnessTDenominator,Pressure.evalInt,Pressure.evalCoeffs]
  ring

private theorem modeTwo_model_first_nonzero (c t : ℝ) :
    modeTwoTorsionModel c t 0 ≠ 0 ∨ modeTwoCurvatureModel c t 0 ≠ 0 := by
  by_contra! h
  norm_num [modeTwoCurvatureModel,modeTwoTorsionModel] at h
  linarith [h.1,h.2]

theorem modeTwo_kernel_of_verified_columns (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0)
    (hK : let x := coefficients c (modeTwoParameter c)
      let d := Units.mk0 ((2 : ℂ)*Complex.I) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      ∀ j, circularModeCurvatureColumn x (solveCircularCompletion x) Complex.ofRealHom d 1 j =
        (modeTwoCurvatureModel c (modeTwoParameter c) j : ℂ))
    (hS : let x := coefficients c (modeTwoParameter c)
      let d := Units.mk0 ((2 : ℂ)*Complex.I) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      ∀ j, circularModeTorsionColumn x (solveCircularCompletion x) Complex.ofRealHom d 1 j =
        (modeTwoTorsionModel c (modeTwoParameter c) j : ℂ)) :
    let x := coefficients c (modeTwoParameter c)
    ∃ k τ : ℂ, (k ≠ 0 ∨ τ ≠ 0) ∧ CircularFirstModeRows x (solveCircularCompletion x) 2 (by decide) k τ := by
  intro x
  let k := modeTwoCurvatureModel c (modeTwoParameter c)
  let s := modeTwoTorsionModel c (modeTwoParameter c)
  refine ⟨(s 0 : ℂ),-((k 0 : ℝ) : ℂ),?_,?_⟩
  · rcases modeTwo_model_first_nonzero c (modeTwoParameter c) with hs|hk
    · exact Or.inl (Complex.ofReal_ne_zero.mpr hs)
    · exact Or.inr (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hk))
  have h (j : Fin 3) : s 0*k j-k 0*s j = 0 := by
    fin_cases j
    · exact sub_eq_zero.mpr (mul_comm (s 0) (k 0))
    · exact modeTwo_modelDifferential_elimination c
    · have h' := modeTwo_modelAlgebraic_elimination c
      dsimp only at h'
      rwa [hc,zero_div] at h'
  intro j
  let d := Units.mk0 ((2 : ℂ)*Complex.I) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  change circularModeCurvatureColumn x (solveCircularCompletion x) Complex.ofRealHom d 1 j*(s 0 : ℂ)+
    circularModeTorsionColumn x (solveCircularCompletion x) Complex.ofRealHom d 1 j*(-(k 0 : ℂ)) = 0
  rw [hK j,hS j]
  change (k j : ℂ)*(s 0 : ℂ)+(s j : ℂ)*(-(k 0 : ℂ)) = 0
  have he := congrArg Complex.ofReal (h j)
  push_cast at he
  linear_combination he

end

end GarrenBoozer.Generic.SixWitness
