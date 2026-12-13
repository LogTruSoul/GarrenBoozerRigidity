import GarrenBoozer.Pressure.ModalStrengthBounds

/-! Arithmetic checks for the retained-jet diagnostic in the pressure statement audit. -/

namespace GarrenBoozer.Pressure

open scoped Matrix
open Coefficients

/-- Harmonic cubics have zero image under the linear retained strength response.
The entries are ordered as `u³`, `u²v`, `uv²`, `v³`. -/
theorem stagedCubicStrengthResponse_harmonic [Field R] [CharZero R] (d x a b : R)
    (hd : d^2 = -4*x) : stagedCubicStrengthResponse d ![a,-3*b,-3*a,b] = 0 := by
  rw [stagedCubicStrengthResponse_formula d x hd]
  funext i
  fin_cases i <;> simp [Matrix.head_cons,Matrix.tail_cons] <;> ring

/-- Reduced determinant increment in the retained-jet diagnostic for
`u³ - 3uv²` at the manuscript's mode-two pressure polarization. -/
noncomputable def harmonicCubicCosineCrossModeTwo (c : ℝ) : ℝ :=
  98869248*c^3 + (893638656/7)*c^2 - (2745795072/49)*c - 27248716672/343

/-- Imaginary part of the reduced increment for `v³ - 3u²v` in the same diagnostic. -/
noncomputable def harmonicCubicSineCrossImModeTwo (c : ℝ) : ℝ :=
  65912832*c^3 + (564547584/7)*c^2 - (3224112128/49)*c - 26877161728/343

theorem pressure_modeTwo_harmonicCubicCosineCross_ne_zero (c : ℝ)
    (hc : resonanceQuartic c 4 = 0) : harmonicCubicCosineCrossModeTwo c ≠ 0 := by
  intro hz
  have certificate :
      (7322722403860688513037552*c^2 + 4122168609647378427220440*c - 7374404468425445939757469) *
          resonanceQuartic c 4 +
        (-12384738562234184599231296*c^3 - 28527591739766107003189776*c^2 -
          10360301753997882007041756*c - 9051813124029168893708731) *
          ((343/128)*harmonicCubicCosineCrossModeTwo c) = 484539459061221799585995492458496 := by
    rw [resonanceQuartic_formula, harmonicCubicCosineCrossModeTwo]
    ring
  rw [hc, hz] at certificate
  norm_num at certificate

theorem pressure_modeTwo_harmonicCubicSineCrossIm_ne_zero (c : ℝ)
    (hc : resonanceQuartic c 4 = 0) : harmonicCubicSineCrossImModeTwo c ≠ 0 := by
  intro hz
  have certificate :
      (3711403253961109594533744*c^2 + 1728782671909039718571880*c - 5235185712890370611243833) *
          resonanceQuartic c 4 +
        (-18831012483185227204479936*c^3 - 42821129618398572639243696*c^2 -
          14348180205697183418308596*c - 14275273042585485733761401) *
          ((343/256)*harmonicCubicSineCrossImModeTwo c) = 474755549525450182958489751601152 := by
    rw [resonanceQuartic_formula, harmonicCubicSineCrossImModeTwo]
    ring
  rw [hc, hz] at certificate
  norm_num at certificate

/-- The phase-free cosine cross term in the three doubled rows of the diagnostic. -/
noncomputable def modeTwoCosineIncrement (c : ℝ) : Fin 3 → ℝ :=
  ![0, -28800*c-167712/7, -1920*c-16096/7]

/-- The phase-free sine cross term in the same rows. -/
noncomputable def modeTwoSineIncrementIm (c : ℝ) : Fin 3 → ℝ :=
  ![0, -20480*c-533504/21, -2560*c-45952/21]

set_option maxHeartbeats 1200000 in
theorem modeTwo_cosineIncrement_reduction (c : ℝ) :
    detThree ![stagedDoubledColumns c 4 (pressureT c 4) 0,
      stagedDoubledColumns c 4 (pressureT c 4) 1, modeTwoCosineIncrement c] =
      harmonicCubicCosineCrossModeTwo c + (-100*c/3087-487/64827)*resonanceQuartic c 4 := by
  rw [resonanceQuartic_formula, harmonicCubicCosineCrossModeTwo]
  simp only [pressureT, pressureTNum_formula, pressureTDen_formula]
  norm_num [detThree, stagedDoubledColumns, entryPart, columnScale, columnScales,
    columnEntries, modeTwoCosineIncrement, evalBivariate, evalInt, evalCoeffs]
  ring

set_option maxHeartbeats 1200000 in
theorem modeTwo_sineIncrementIm_reduction (c : ℝ) :
    detThree ![stagedDoubledColumns c 4 (pressureT c 4) 0,
      stagedDoubledColumns c 4 (pressureT c 4) 1, modeTwoSineIncrementIm c] =
      harmonicCubicSineCrossImModeTwo c + (-640*c/27783-1552/583443)*resonanceQuartic c 4 := by
  rw [resonanceQuartic_formula, harmonicCubicSineCrossImModeTwo]
  simp only [pressureT, pressureTNum_formula, pressureTDen_formula]
  norm_num [detThree, stagedDoubledColumns, entryPart, columnScale, columnScales,
    columnEntries, modeTwoSineIncrementIm, evalBivariate, evalInt, evalCoeffs]
  ring

theorem axis_compatible_after_forcing_adjustment [Field K] (u v F E : Fin 3 → K)
    (hv : v 0 ≠ 0) (hE : detThree ![u, v, E] ≠ 0) :
    ∃ a k τ : K, ∀ j, u j*k + v j*τ + F j + a*E j = 0 := by
  let a := -detThree ![u, v, F] / detThree ![u, v, E]
  have hadd (b : K) :
      detThree ![u, v, fun j => F j + b*E j] =
        detThree ![u, v, F] + b*detThree ![u, v, E] := by
    simp [detThree]
    ring
  have hzero : detThree ![u, v, fun j => F j + a*E j] = 0 := by
    rw [hadd a]
    dsimp only [a]
    field_simp
    ring
  obtain ⟨k, τ, h⟩ := (axis_compatible_iff_determinant_zero _ _ _ hv
    (axis_minors_nonzero_of_det u v E hv hE)).2 hzero
  exact ⟨a, k, τ, fun j => by simpa only [← add_assoc] using h j⟩

/-- The staged doubled rows are solvable with zero new cubic strength when the
first cubic cosine harmonic produces the indicated cross term. -/
theorem modeTwo_cosineIncrement_allows_staged_cancellation (c : ℝ)
    (hc : resonanceQuartic c 4 = 0) (F : Fin 3 → ℂ) :
    let M := stagedDoubledColumns c 4 (pressureT c 4)
    ∃ a k τ : ℂ, ∀ j, (M 0 j : ℂ)*k + (M 1 j : ℂ)*τ + F j +
      a*(modeTwoCosineIncrement c j : ℂ) = 0 := by
  intro M
  have hpivot : M 1 0 ≠ 0 := by
    dsimp only [M]
    rw [stagedDoubledColumns_torsionFirst]
    exact pressure_torsion_coefficient_ne_zero c 4 le_rfl hc
  have hdet : detThree ![M 0, M 1, modeTwoCosineIncrement c] ≠ 0 := by
    dsimp only [M]
    rw [modeTwo_cosineIncrement_reduction, hc, mul_zero, add_zero]
    exact pressure_modeTwo_harmonicCubicCosineCross_ne_zero c hc
  apply axis_compatible_after_forcing_adjustment
    (fun j => (M 0 j : ℂ)) (fun j => (M 1 j : ℂ)) F
    (fun j => (modeTwoCosineIncrement c j : ℂ))
  · exact Complex.ofReal_ne_zero.mpr hpivot
  · convert Complex.ofReal_ne_zero.mpr hdet using 1
    simp [detThree]

end GarrenBoozer.Pressure

