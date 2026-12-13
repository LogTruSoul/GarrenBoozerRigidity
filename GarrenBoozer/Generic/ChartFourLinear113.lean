import GarrenBoozer.Generic.ChartFourSplitCoordinates113
import GarrenBoozer.Generic.PolynomialNormReduction
import GarrenBoozer.Generic.SymmetricWitnessInputs
import GarrenBoozer.Generic.ChartFourLinear113AtOne
import GarrenBoozer.Generic.ChartFourLinear113AtNegOne
import GarrenBoozer.Generic.ChartFourLinear113AtTwenty
import GarrenBoozer.Generic.ChartFourLinear113AtNegTwenty
import GarrenBoozer.Generic.ChartFourLinear113AtThirty
import GarrenBoozer.Generic.ChartFourLinear113AtNegThirty

/-! The four-dimensional linear chart specialized from the actual recurrence
at the characteristic-113 pressure witness. -/

namespace GarrenBoozer.Generic

open Polynomial GoodReductionRing ChartFourLinear113

private instance : Fact (Nat.Prime 113) := ⟨by decide⟩
private abbrev x : CircularParameters F := ChartFourLinear113.parameters
private abbrev y : CircularCompletion F := ChartFourLinear113.completion

private theorem parameters_eq_pressureWitness :
    x = PressureWitness.coefficients (59 : F) 87 := rfl

private theorem minorEvaluation {d : Fˣ} {k t : Fin 3 → F}
    (h : columnsAt d k t) (j : Fin 3) :
    LaurentPolynomial.eval₂ (RingHom.id F) d (circularSignedLinearMinor x y 1 j) =
      t 0 * k j - k 0 * t j := by
  rw [circularSignedLinearMinor_eval₂, (h 0).2, (h j).1, (h 0).1, (h j).2]

private theorem evenFrequencyPolynomial_eval113 (p : LaurentPolynomial F)
    (hp : LaurentOrderAtLeast (-1) p) (d : F) (hd : d ≠ 0) :
    (evenFrequencyPolynomial p).eval d =
      (LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 d hd) p +
        LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 (-d) (neg_ne_zero.mpr hd)) p) / 2 := by
  let P := clearFrequencyPole p
  let A := P - P.comp (C (-1) * X)
  let E (v : F) (hv : v ≠ 0) := LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 v hv) p
  have hReg : LaurentOrderAtLeast 0 (LaurentPolynomial.T 1 * p) := by
    simpa using (laurentOrderAtLeast_T (R := F) 1).mul hp
  have hPL : P.toLaurent = LaurentPolynomial.T 1 * p :=
    toLaurent_trunc_of_regular hReg
  have hP (v : F) (hv : v ≠ 0) : P.eval v = v * E v hv := by
    have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 v hv)) hPL
    simpa only [E, LaurentPolynomial.eval₂_toLaurent, eval₂_id, map_mul,
      LaurentPolynomial.eval₂_T, zpow_one, Units.val_mk0] using h
  have h₀ : A.coeff 0 = 0 := by
    change (P - P.comp (C (-1) * X)).coeff 0 = 0
    rw [coeff_sub, comp_C_mul_X_coeff, pow_zero, mul_one, sub_self]
  have he := congrArg (Polynomial.eval d) (divX_mul_X_add A)
  rw [h₀, map_zero, add_zero, eval_mul, eval_X] at he
  change A.divX.eval d * d = (P - P.comp (C (-1) * X)).eval d at he
  rw [eval_sub, eval_comp, eval_mul, eval_C, eval_X, neg_one_mul, hP d hd,
    hP (-d) (neg_ne_zero.mpr hd)] at he
  have hA : A.divX.eval d = E d hd + E (-d) (neg_ne_zero.mpr hd) := by
    apply mul_right_cancel₀ hd
    calc
      A.divX.eval d * d = d * E d hd - (-d) * E (-d) (neg_ne_zero.mpr hd) := he
      _ = _ := by ring
  change (C (2⁻¹ : F) * A.divX).eval d = _
  rw [eval_mul, eval_C, hA, div_eq_mul_inv, mul_comm]

private theorem evenMinorEvaluation (d : F) (hd : d ≠ 0) {k t : Fin 3 → F}
    (hp : columnsAt (Units.mk0 d hd) k t)
    (hn : columnsAt (Units.mk0 (-d) (neg_ne_zero.mpr hd)) k t)
    (j : Fin 3) :
    (evenFrequencyPolynomial (circularSignedLinearMinor x y 1 j)).eval d =
      ((t 0 * k j - k 0 * t j) + (t 0 * k j - k 0 * t j)) / 2 := by
  rw [evenFrequencyPolynomial_eval113 _
    (circularSignedLinearMinor_simplePole x y 1 j) d hd,
    minorEvaluation hp j, minorEvaluation hn j]

private theorem evenMinor_eval_neg (d : F) (hd : d ≠ 0) (j : Fin 3) :
    (evenFrequencyPolynomial (circularSignedLinearMinor x y 1 j)).eval (-d) =
      (evenFrequencyPolynomial (circularSignedLinearMinor x y 1 j)).eval d := by
  have h := circularSignedLinearMinor_simplePole x y 1 j
  rw [evenFrequencyPolynomial_eval113 _ h (-d) (neg_ne_zero.mpr hd),
      evenFrequencyPolynomial_eval113 _ h d hd]
  simp only [neg_neg]
  rw [add_comm]

private theorem modulus_eval_neg (d : F) (hd : d ≠ 0) :
    (circularFrequencyChartFour x y 1).eval (-d) = (circularFrequencyChartFour x y 1).eval d := by
  simp only [circularFrequencyChartFour, circularFrequencyChartSix, circularFrequencyChartEvenBase,
    eval_sub, eval_mul, eval_C, evenMinor_eval_neg d hd]

private theorem modulus_at {d : F} (hd : d ≠ 0) {k t : Fin 3 → F}
    (hp : columnsAt (Units.mk0 d hd) k t)
    (hn : columnsAt (Units.mk0 (-d) (neg_ne_zero.mpr hd)) k t) :
    (circularFrequencyChartFour x y 1).eval d =
      ((t 0 * k 1 - k 0 * t 1) + (t 0 * k 1 - k 0 * t 1)) / 2 -
        4 * (((t 0 * k 2 - k 0 * t 2) + (t 0 * k 2 - k 0 * t 2)) / 2) := by
  have hFour : 2 * (1 + x.eta^4) = (4 : F) := by decide +kernel
  simp only [circularFrequencyChartFour, circularFrequencyChartSix, circularFrequencyChartEvenBase,
    eval_sub, eval_mul, eval_C, hFour, evenMinorEvaluation d hd hp hn]

private theorem anchor_minor {d : Fˣ} (h : anchorColumnsAt d ![0,89,46] 40) (j : Fin 3) :
    LaurentPolynomial.eval₂ (RingHom.id F) d (circularSignedLinearMinor x y 1 j) =
      40 * (![0,89,46] : Fin 3 → F) j := by
  rw [circularSignedLinearMinor_eval₂, h.2, h.1 j, h.1 0]
  simp only [Matrix.cons_val_zero, zero_mul, sub_zero]

private theorem anchor_modulus
    (hp : anchorColumnsAt (Units.mk0 1 (by decide)) ![0,89,46] 40)
    (hn : anchorColumnsAt (Units.mk0 (-1) (by decide)) ![0,89,46] 40) :
    (circularFrequencyChartFour x y 1).eval 1 = 42 := by
  have hEven (j : Fin 3) :
      (evenFrequencyPolynomial (circularSignedLinearMinor x y 1 j)).eval 1 =
        (40 * (![0,89,46] : Fin 3 → F) j + 40 * (![0,89,46] : Fin 3 → F) j) / 2 := by
    rw [evenFrequencyPolynomial_eval113 _ (circularSignedLinearMinor_simplePole x y 1 j)
      1 (by decide), anchor_minor hp j, anchor_minor hn j]
  have hFour : 2 * (1 + x.eta^4) = (4 : F) := by decide +kernel
  simp only [circularFrequencyChartFour, circularFrequencyChartSix, circularFrequencyChartEvenBase,
    eval_sub, eval_mul, eval_C, hFour, hEven] <;> decide +kernel

private theorem actualModulus_natDegree_le : (circularFrequencyChartFour x y 1).natDegree ≤ 4 := by
  classical
  have hcount := (Pressure.resonancePolynomial_low_frequency_two_simple_roots 4 (Or.inl rfl)).1
  obtain ⟨a,ha⟩ := Finset.card_pos.mp
    (show 0 < (Pressure.resonancePolynomial 4).roots.toFinset.card by
      rw [hcount]
      decide)
  have hne : Pressure.resonancePolynomial 4 ≠ 0 := by
    intro hz
    simp [hz] at hcount
  have hroot : Pressure.resonanceQuartic a 4 = 0 := by
    rw [← Pressure.eval_resonancePolynomial]
    exact (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp ha)
  let f := PressureWitness.exactReduction a ((chart4_quartic_is_pressure_resonance a).trans hroot)
  have hf := PressureWitness.exactReduction_injective a
    ((chart4_quartic_is_pressure_resonance a).trans hroot)
  have h := localized_residue_natDegree_le_exact
    (PressureWitness.reduction PressureWitness.root113) f hf
    ((PressureWitness.recurrence PressureWitness.root113 PressureWitness.goodConstants113).chartPolynomial .four)
  change _ ≤ (((PressureWitness.recurrence PressureWitness.root113
    PressureWitness.goodConstants113).chartPolynomial .four).map
    (PressureWitness.exactMap PressureWitness.root113 a
      ((chart4_quartic_is_pressure_resonance a).trans hroot))).natDegree at h
  rw [(PressureWitness.chart_map_residue113 .four).1,
    (PressureWitness.chart_map_exact PressureWitness.root113 PressureWitness.goodConstants113 a hroot .four).1] at h
  rw [← parameters_eq_pressureWitness] at h
  apply h.trans
  exact circularFrequencyChartFour_natDegree_le _ _ 1 (by norm_num)
    (by norm_num [Pressure.outwardPressureParameters])
    (by norm_num [Pressure.outwardPressureParameters, CircularParameters.w])

private def samples : Finset F := {1,-1,20,-20,30}

private theorem target_eval (d : F) :
    (C (88 : F) * monicModulus chartFourModulusTail113).eval d =
      88 * (d^4 + (95 + 56*d^2)) := by
  simp [monicModulus, lowPolynomial, Fin.sum_univ_four, chartFourModulusTail113]

/-- The actual four-chart modulus has the stated monic tail and leading
coefficient. -/
theorem chartFour_actual_modulus113 :
    CircularFrequencyChart.four.modulus (PressureWitness.coefficients (59 : F) 87) y 1 =
      C (88 : F) * monicModulus chartFourModulusTail113 := by
  rw [← parameters_eq_pressureWitness]
  change circularFrequencyChartFour x y 1 = _
  have hq : (C (88 : F) * monicModulus chartFourModulusTail113).natDegree ≤ 4 := by
    rw [natDegree_C_mul (by decide : (88 : F) ≠ 0), monicModulus_natDegree]
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ samples ?_
    ((max_le actualModulus_natDegree_le hq).trans_lt (by decide +kernel))
  intro d hd
  simp only [samples, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · rw [anchor_modulus columns_at_one columns_at_neg_one, target_eval]
    decide +kernel
  · rw [modulus_eval_neg 1 (by decide), anchor_modulus columns_at_one columns_at_neg_one, target_eval]
    decide +kernel
  · rw [modulus_at (by decide) columns_at_twenty columns_at_neg_twenty, target_eval]
    decide +kernel
  · rw [modulus_eval_neg 20 (by decide),
      modulus_at (by decide) columns_at_twenty columns_at_neg_twenty, target_eval]
    decide +kernel
  · rw [modulus_at (by decide) columns_at_thirty columns_at_neg_thirty, target_eval]
    decide +kernel

/-- Scalar values of the actual even second linear member at all split roots
of the actual characteristic-113 four-chart modulus. -/
theorem chartFour_actual_secondMember113 (d : F) (hd : d ∈ chartFourSplitRoots113) :
    LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 d (chartFourSplitRoots113_nonzero d hd))
      (CircularFrequencyChart.four.secondMember (PressureWitness.coefficients (59 : F) 87) y 1) =
        if d = 20 ∨ d = 93 then 86 else 0 := by
  rw [← parameters_eq_pressureWitness]
  change LaurentPolynomial.eval₂ _ _ (circularFrequencyChartEvenBase x y 1).toLaurent = _
  rw [LaurentPolynomial.eval₂_toLaurent, eval₂_id, Units.val_mk0]
  change (evenFrequencyPolynomial (circularSignedLinearMinor x y 1 2)).eval d = _
  simp only [chartFourSplitRoots113, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · rw [evenMinorEvaluation 20 (by decide) columns_at_twenty columns_at_neg_twenty]
    decide +kernel
  · rw [evenMinorEvaluation 30 (by decide) columns_at_thirty columns_at_neg_thirty]
    decide +kernel
  · rw [show (83 : F) = -30 by decide, evenMinor_eval_neg 30 (by decide),
      evenMinorEvaluation 30 (by decide) columns_at_thirty columns_at_neg_thirty]
    decide +kernel
  · rw [show (93 : F) = -20 by decide, evenMinor_eval_neg 20 (by decide),
      evenMinorEvaluation 20 (by decide) columns_at_twenty columns_at_neg_twenty]
    decide +kernel

end GarrenBoozer.Generic
