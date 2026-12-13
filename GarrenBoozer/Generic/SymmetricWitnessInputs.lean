import GarrenBoozer.Generic.AlgebraicWitnessReduction
import GarrenBoozer.Generic.CircularCompletionReduction
import GarrenBoozer.Generic.CircularChartReduction
import GarrenBoozer.Pressure.OutwardCircularCompletion

namespace GarrenBoozer.Generic

open GoodReductionRing WitnessData Polynomial

noncomputable section

namespace PressureWitness

variable {F : Type*} [Field F] {c : F}
  (hc : Pressure.evalInt c chart4WitnessQuartic = 0)

private theorem cosineRoot (h : Pressure.evalInt c chart4WitnessQuartic = 0) :
    (witnessQuartic chart4WitnessQuartic).eval₂ (Int.castRingHom F) c = 0 :=
  (chartFour_witnessQuartic_eval₂ c).trans h

private theorem leadingNonzero : chart4WitnessQuartic.getD 4 0 ≠ 0 := by decide

abbrev reduction : WitnessIntegers chart4WitnessQuartic →+* F :=
  witnessResidue chart4WitnessQuartic c (cosineRoot hc) leadingNonzero

local notation "L" => GoodReductionRing (reduction hc)

private def constFraction (a : ℤ) (b : ℕ) (hb : (b : F) ≠ 0) : L :=
  fraction (reduction hc) (a : WitnessIntegers chart4WitnessQuartic) (b : WitnessIntegers chart4WitnessQuartic)
    (by simpa using hb)

private theorem residue_constFraction (a : ℤ) (b : ℕ) (hb : (b : F) ≠ 0) :
    residue (reduction hc) (constFraction hc a b hb) = (a : F)/(b : F) := by
  rw [constFraction,residue_fraction,map_intCast,map_natCast]

structure GoodConstants (F : Type*) [Field F] : Prop where
  two : (2 : F) ≠ 0
  three : (3 : F) ≠ 0
  seven : (7 : F) ≠ 0
  quarticLead : (↑(chart4WitnessQuartic.getD 4 0) : F) ≠ 0
  elimination : (↑chart4WitnessTDenominator : F) ≠ 0

def parameters (h : GoodConstants F) : CircularParameters L :=
  ⟨constFraction hc (-1) 7 (by exact h.seven),constFraction hc 1 3 (by exact h.three),1,
    WitnessIntegers.cosine (cosineRoot hc) leadingNonzero h.quarticLead,
    WitnessIntegers.solvedParameter (cosineRoot hc) leadingNonzero h.quarticLead
      chart4WitnessTNumerator chart4WitnessTDenominator h.elimination,0,0,0,0,0⟩

def coefficients {S : Type*} [Field S] (c t : S) : CircularParameters S :=
  ⟨-1/7,1/3,1,c,t,0,0,0,0,0⟩

private theorem coefficients_pitch {S : Type*} [Field S] (c t : S) (hTwo : (2 : S) ≠ 0) :
    (coefficients c t).w = 1/3 := by
  simp only [coefficients,CircularParameters.w,one_pow,mul_one]
  have h : (1 : S)+1 = 2 := by norm_num
  rw [h,mul_comm,mul_div_cancel_right₀ _ hTwo]

theorem parameters_residue (h : GoodConstants F) :
    (parameters hc h).map (residue (reduction hc)) =
      coefficients c (Pressure.evalInt c chart4WitnessTNumerator/(chart4WitnessTDenominator : F)) := by
  simp [parameters,CircularParameters.map,coefficients,residue_constFraction,WitnessIntegers.residue_solvedParameter]

def exactReduction (a : ℝ) (ha : Pressure.evalInt a chart4WitnessQuartic = 0) :
    WitnessIntegers chart4WitnessQuartic →+* ℝ :=
  witnessExact chart4WitnessQuartic a (cosineRoot ha) leadingNonzero

theorem exactReduction_injective (a : ℝ) (ha : Pressure.evalInt a chart4WitnessQuartic = 0) :
    Function.Injective (exactReduction a ha) :=
  witnessExact_injective chart4WitnessQuartic a (cosineRoot ha) leadingNonzero
    chartFour_normalizedWitnessQuartic_irreducible

def exactMap (a : ℝ) (ha : Pressure.evalInt a chart4WitnessQuartic = 0) : L →+* ℝ :=
  exactValue (reduction hc) (exactReduction a ha) (exactReduction_injective a ha)

private theorem exact_constFraction (a : ℝ) (ha : Pressure.evalInt a chart4WitnessQuartic = 0)
    (i : ℤ) (j : ℕ) (hj : (j : F) ≠ 0) :
    exactMap hc a ha (constFraction hc i j hj) = (i : ℝ)/(j : ℝ) := by
  rw [exactMap,constFraction,exactValue_fraction,map_intCast,map_natCast]

theorem parameters_exact (h : GoodConstants F) (a : ℝ) (ha : Pressure.resonanceQuartic a 4 = 0) :
    (parameters hc h).map (exactMap hc a ((chart4_quartic_is_pressure_resonance a).trans ha)) =
      Pressure.outwardPressureParameters a (Pressure.pressureT a 4) := by
  let q := (chart4_quartic_is_pressure_resonance a).trans ha
  have he := WitnessIntegers.exact_solvedParameter (cosineRoot hc) leadingNonzero a (cosineRoot q)
    chartFour_normalizedWitnessQuartic_irreducible h.quarticLead chart4WitnessTNumerator
    chart4WitnessTDenominator h.elimination
  have hc' := WitnessIntegers.exact_cosine (cosineRoot hc) leadingNonzero a (cosineRoot q)
    chartFour_normalizedWitnessQuartic_irreducible h.quarticLead
  simp only [parameters,CircularParameters.map,Pressure.outwardPressureParameters,exact_constFraction,
    map_one,map_zero,Int.cast_neg,Int.cast_one,Nat.cast_ofNat]
  change exactMap hc a q _ = _ at he hc'
  rw [he,hc',chart4_witness_parameter_is_pressure_T]

private theorem powTwo_ne_zero {S : Type*} [Field S] (h : (2 : S) ≠ 0) :
    (4 : S) ≠ 0 ∧ (16 : S) ≠ 0 := by
  exact ⟨by simpa only [show (2 : S)^2 = 4 by norm_num] using pow_ne_zero 2 h,
    by simpa only [show (2 : S)^4 = 16 by norm_num] using pow_ne_zero 4 h⟩

private def gamma : Matrix (Fin 2) (Fin 2) L := !![-2,4;2,4]

def completion (h : GoodConstants F) : CircularCompletion L :=
  solveCircularCompletionWithPivots (parameters hc h) (constFraction hc 1 3 h.three) 3 1
    (constFraction hc 1 2 h.two) (constFraction hc 1 3 h.three)
    (constFraction hc (-3) 4 (powTwo_ne_zero h.two).1)
    (constFraction hc (-1) 16 (powTwo_ne_zero h.two).2) (gamma hc)

private theorem completion_map {S : Type*} [Field S] (h : GoodConstants F) (f : L →+* S)
    (v t : S) (hParams : (parameters hc h).map f = coefficients v t)
    (hTwo : (2 : S) ≠ 0) (hThree : (3 : S) ≠ 0)
    (hf : ∀ (a : ℤ) (b : ℕ) (hb : (b : F) ≠ 0), f (constFraction hc a b hb) = (a : S)/(b : S)) :
    (completion hc h).map f = solveCircularCompletion (coefficients v t) := by
  let x := coefficients v t
  have hw : x.w = 1/3 := coefficients_pitch v t hTwo
  have ha : x.alpha = -4/3 := by
    rw [CircularParameters.alpha,hw]
    simp [x,coefficients] <;> ring
  have hg : x.gamma = !![-2,4;2,4] := by
    rw [CircularParameters.gamma,hw,show x.eta = 1 from rfl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hThree] <;> ring
  have hDet : x.gamma.det = -16 := by rw [hg,Matrix.det_fin_two]; norm_num
  have he := solveCircularCompletionWithPivots_map (parameters hc h) f
    (constFraction hc 1 3 h.three) 3 1 (constFraction hc 1 2 h.two) (constFraction hc 1 3 h.three)
    (constFraction hc (-3) 4 (powTwo_ne_zero h.two).1)
    (constFraction hc (-1) 16 (powTwo_ne_zero h.two).2) (gamma hc)
    (by rw [hf,hParams,hw]; norm_num)
    (by rw [hf]; simp [one_div,map_ofNat])
    (by
      change f 1 = ((parameters hc h).map f).eta⁻¹
      rw [hParams]
      simp [coefficients])
    (by rw [hf]; simp [one_div])
    (by rw [hf]; simp [one_div])
    (by
      rw [hf,hParams,ha]
      simp [div_eq_mul_inv,mul_comm,inv_neg])
    (by rw [hParams,hg]; ext i j; fin_cases i <;> fin_cases j <;> simp [gamma,map_ofNat,map_neg])
    (by rw [hf,hParams,hDet]; simp [div_eq_mul_inv,inv_neg])
  rw [hParams] at he
  exact he

theorem completion_residue (h : GoodConstants F) :
    (completion hc h).map (residue (reduction hc)) =
      solveCircularCompletion
        (coefficients c (Pressure.evalInt c chart4WitnessTNumerator/(chart4WitnessTDenominator : F))) := by
  apply completion_map hc h _ _ _ (parameters_residue hc h) h.two h.three
  exact residue_constFraction hc

theorem completion_exact (h : GoodConstants F) (a : ℝ) (ha : Pressure.resonanceQuartic a 4 = 0) :
    (completion hc h).map (exactMap hc a ((chart4_quartic_is_pressure_resonance a).trans ha)) =
      solveCircularCompletion (Pressure.outwardPressureParameters a (Pressure.pressureT a 4)) := by
  apply completion_map hc h _ _ _ (parameters_exact hc h a ha) (by norm_num) (by norm_num)
  exact exact_constFraction hc a ((chart4_quartic_is_pressure_resonance a).trans ha)

def recurrence (h : GoodConstants F) : CircularRecurrenceScalars L :=
  CircularRecurrenceScalars.fromRing (parameters hc h) (completion hc h)
    (constFraction hc 1 3 h.three) 3 1 (constFraction hc 1 2 h.two) (constFraction hc 1 3 h.three)

private theorem chart_map {S : Type*} [Field S] (h : GoodConstants F) (f : L →+* S)
    (v t : S) (hParams : (parameters hc h).map f = coefficients v t)
    (hTwo : (2 : S) ≠ 0)
    (hf : ∀ (i : ℤ) (j : ℕ) (hj : (j : F) ≠ 0), f (constFraction hc i j hj) = (i : S)/(j : S))
    (chart : CircularFrequencyChart) :
    let x := (parameters hc h).map f
    let y := (completion hc h).map f
    ((recurrence hc h).chartPolynomial chart).map f = chart.modulus x y 1 ∧
      AddMonoidAlgebra.mapRingHom ℤ f ((recurrence hc h).chartRepresentative chart) =
        chart.secondMember x y 1+circularCanonicalObstructionRaw x y := by
  apply CircularRecurrenceScalars.fromRing_map_chart_pair (parameters hc h) (completion hc h) f
    (constFraction hc 1 3 h.three) 3 1 (constFraction hc 1 2 h.two) (constFraction hc 1 3 h.three)
  · rw [hf,hParams,coefficients_pitch v t hTwo]
    norm_num
  · rw [hf]
    simp [one_div,map_ofNat]
  · change f 1 = ((parameters hc h).map f).eta⁻¹
    rw [hParams]
    simp [coefficients]
  · rw [hf]
    simp [one_div]
  · rw [hf]
    simp [one_div]

theorem chart_map_exact (h : GoodConstants F) (a : ℝ) (ha : Pressure.resonanceQuartic a 4 = 0)
    (chart : CircularFrequencyChart) :
    let f := exactMap hc a ((chart4_quartic_is_pressure_resonance a).trans ha)
    let x := Pressure.outwardPressureParameters a (Pressure.pressureT a 4)
    let y := solveCircularCompletion x
    ((recurrence hc h).chartPolynomial chart).map f = chart.modulus x y 1 ∧
      AddMonoidAlgebra.mapRingHom ℤ f ((recurrence hc h).chartRepresentative chart) =
        chart.secondMember x y 1+circularCanonicalObstructionRaw x y := by
  intro f x y
  let hRoot := (chart4_quartic_is_pressure_resonance a).trans ha
  have he := chart_map hc h f a (Pressure.pressureT a 4) (parameters_exact hc h a ha)
    (by norm_num) (exact_constFraction hc a hRoot) chart
  have hX : (parameters hc h).map f = x := parameters_exact hc h a ha
  have hY : (completion hc h).map f = y := completion_exact hc h a ha
  simpa only [hX,hY] using he

structure CompletionDenominators (F : Type*) [Field F] : Prop where
  mean : (252 : F) ≠ 0
  cubic : (5292 : F) ≠ 0
  shear : (2646 : F) ≠ 0

private def closedCompletion (h : GoodConstants F) (hb : CompletionDenominators F) :
    CircularCompletion L :=
  let x := parameters hc h
  let c := x.cosineTwo
  let t := x.cubicUVV
  ⟨constFraction hc 661 252 hb.mean,
    (7056*c^2+61992*c-1764*t+54373)*constFraction hc 1 5292 hb.cubic,
    -(5292*c^2+8127*c+5513)*constFraction hc 1 2646 hb.shear⟩

private def closedCompletionCoefficients {K : Type*} [Field K] (c t : K) : CircularCompletion K :=
  ⟨661/252,(7056*c^2+61992*c-1764*t+54373)/5292,-(5292*c^2+8127*c+5513)/2646⟩

private theorem closedCompletion_map {S : Type*} [Field S] (h : GoodConstants F)
    (hb : CompletionDenominators F) (f : L →+* S)
    (hf : ∀ (i : ℤ) (j : ℕ) (hj : (j : F) ≠ 0), f (constFraction hc i j hj) = (i : S)/(j : S)) :
    (closedCompletion hc h hb).map f = closedCompletionCoefficients
      (f (parameters hc h).cosineTwo) (f (parameters hc h).cubicUVV) := by
  simp only [closedCompletion,CircularCompletion.map,map_add,map_sub,map_mul,map_neg,map_pow,
    map_ofNat,hf,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,closedCompletionCoefficients,one_div,
    div_eq_mul_inv,one_mul]

private theorem completion_map_injective {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (hf : Function.Injective f) :
    Function.Injective (fun y : CircularCompletion S => y.map f) := by
  intro y z h
  have h₁ := hf (congrArg CircularCompletion.mean h)
  have h₂ := hf (congrArg CircularCompletion.cubicU h)
  have h₃ := hf (congrArg CircularCompletion.shear h)
  cases y
  cases z
  simp_all

theorem exists_pressure_modeTwo_root : ∃ a : ℝ, Pressure.resonanceQuartic a 4 = 0 := by
  classical
  have h := (Pressure.resonancePolynomial_low_frequency_two_simple_roots 4 (Or.inl rfl)).1
  have hn : 0 < (Pressure.resonancePolynomial 4).roots.toFinset.card := by rw [h]; decide
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hn
  have ha' := Multiset.mem_toFinset.mp ha
  have hp : Pressure.resonancePolynomial 4 ≠ 0 := by
    intro hz
    simp [hz] at h
  exact ⟨a,by
    rw [← Pressure.eval_resonancePolynomial]
    exact (Polynomial.mem_roots hp).mp ha'⟩

private theorem completion_eq_closedCompletion (h : GoodConstants F) (hb : CompletionDenominators F) :
    completion hc h = closedCompletion hc h hb := by
  obtain ⟨a,ha⟩ := exists_pressure_modeTwo_root
  let ha' := (chart4_quartic_is_pressure_resonance a).trans ha
  let f := exactMap hc a ha'
  have hX := parameters_exact hc h a ha
  have hc₀ : f (parameters hc h).cosineTwo = a :=
    congrArg CircularParameters.cosineTwo hX
  have ht₀ : f (parameters hc h).cubicUVV = Pressure.pressureT a 4 :=
    congrArg CircularParameters.cubicUVV hX
  apply completion_map_injective f (exactValue_injective _ _ (exactReduction_injective a ha'))
  change (completion hc h).map f = (closedCompletion hc h hb).map f
  rw [show (completion hc h).map f = _ from completion_exact hc h a ha,
    closedCompletion_map hc h hb f (exact_constFraction hc a ha'),hc₀,ht₀,
    ← Pressure.outwardPressureCompletion_eq_solve]
  rfl

local instance : Fact (Nat.Prime 73) := ⟨by decide⟩
local instance : Fact (Nat.Prime 113) := ⟨by decide⟩

theorem goodConstants73 : GoodConstants (ZMod 73) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem goodConstants113 : GoodConstants (ZMod 113) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem root73 : Pressure.evalInt (14 : ZMod 73) chart4WitnessQuartic = 0 :=
  chart4_reduction_73.root

theorem root113 : Pressure.evalInt (59 : ZMod 113) chart4WitnessQuartic = 0 :=
  chart4_reduction_113.root

theorem parameters73 :
    (parameters root73 goodConstants73).map
      (residue (reduction root73)) = coefficients (14 : ZMod 73) 2 := by
  refine (parameters_residue root73 goodConstants73).trans ?_
  exact congrArg (coefficients 14)
    ((div_eq_iff chart4_reduction_73.parameterDenominator).2 chart4_reduction_73.parameter)

theorem parameters113 :
    (parameters root113 goodConstants113).map
      (residue (reduction root113)) = coefficients (59 : ZMod 113) 87 := by
  refine (parameters_residue root113 goodConstants113).trans ?_
  exact congrArg (coefficients 59)
    ((div_eq_iff chart4_reduction_113.parameterDenominator).2 chart4_reduction_113.parameter)

private theorem completionConstants73 : CompletionDenominators (ZMod 73) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem completionConstants113 : CompletionDenominators (ZMod 113) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem completion73 : solveCircularCompletion (coefficients (14 : ZMod 73) 2) = ⟨51,35,9⟩ := by
  let h := root73
  let r := residue (reduction h)
  have hp := completion_map h goodConstants73 r 14 2 parameters73
    goodConstants73.two goodConstants73.three (residue_constFraction h)
  rw [← hp,completion_eq_closedCompletion h goodConstants73 completionConstants73,
    closedCompletion_map h goodConstants73 completionConstants73 r (residue_constFraction h)]
  have hc₀ : r (parameters h goodConstants73).cosineTwo = 14 :=
    congrArg CircularParameters.cosineTwo parameters73
  have ht₀ : r (parameters h goodConstants73).cubicUVV = 2 :=
    congrArg CircularParameters.cubicUVV parameters73
  rw [hc₀,ht₀]
  unfold closedCompletionCoefficients
  congr 1 <;> decide +kernel

theorem completion113 : solveCircularCompletion (coefficients (59 : ZMod 113) 87) = ⟨108,7,51⟩ := by
  let h := root113
  let r := residue (reduction h)
  have hp := completion_map h goodConstants113 r 59 87 parameters113
    goodConstants113.two goodConstants113.three (residue_constFraction h)
  rw [← hp,completion_eq_closedCompletion h goodConstants113 completionConstants113,
    closedCompletion_map h goodConstants113 completionConstants113 r (residue_constFraction h)]
  have hc₀ : r (parameters h goodConstants113).cosineTwo = 59 :=
    congrArg CircularParameters.cosineTwo parameters113
  have ht₀ : r (parameters h goodConstants113).cubicUVV = 87 :=
    congrArg CircularParameters.cubicUVV parameters113
  rw [hc₀,ht₀]
  unfold closedCompletionCoefficients
  congr 1 <;> decide +kernel

theorem chart_map_residue73 (chart : CircularFrequencyChart) :
    let f := residue (reduction root73)
    let x := coefficients (14 : ZMod 73) 2
    let y : CircularCompletion (ZMod 73) := ⟨51,35,9⟩
    ((recurrence root73 goodConstants73).chartPolynomial chart).map f = chart.modulus x y 1 ∧
      AddMonoidAlgebra.mapRingHom ℤ f ((recurrence root73 goodConstants73).chartRepresentative chart) =
        chart.secondMember x y 1+circularCanonicalObstructionRaw x y := by
  intro f x y
  have hx : (parameters root73 goodConstants73).map f = x := parameters73
  have ht : Pressure.evalInt (14 : ZMod 73) chart4WitnessTNumerator / (chart4WitnessTDenominator : ZMod 73) = 2 :=
    (div_eq_iff chart4_reduction_73.parameterDenominator).2 chart4_reduction_73.parameter
  have hs := completion_residue root73 goodConstants73
  rw [ht] at hs
  have hy : (completion root73 goodConstants73).map f = y :=
    hs.trans completion73
  have h := chart_map root73 goodConstants73 f 14 2 hx goodConstants73.two
    (residue_constFraction root73) chart
  rw [hx,hy] at h
  exact h

theorem chart_map_residue113 (chart : CircularFrequencyChart) :
    let f := residue (reduction root113)
    let x := coefficients (59 : ZMod 113) 87
    let y : CircularCompletion (ZMod 113) := ⟨108,7,51⟩
    ((recurrence root113 goodConstants113).chartPolynomial chart).map f = chart.modulus x y 1 ∧
      AddMonoidAlgebra.mapRingHom ℤ f ((recurrence root113 goodConstants113).chartRepresentative chart) =
        chart.secondMember x y 1+circularCanonicalObstructionRaw x y := by
  intro f x y
  have hx : (parameters root113 goodConstants113).map f = x := parameters113
  have ht : Pressure.evalInt (59 : ZMod 113) chart4WitnessTNumerator / (chart4WitnessTDenominator : ZMod 113) = 87 :=
    (div_eq_iff chart4_reduction_113.parameterDenominator).2 chart4_reduction_113.parameter
  have hs := completion_residue root113 goodConstants113
  rw [ht] at hs
  have hy : (completion root113 goodConstants113).map f = y :=
    hs.trans completion113
  have h := chart_map root113 goodConstants113 f 59 87 hx goodConstants113.two
    (residue_constFraction root113) chart
  rw [hx,hy] at h
  exact h

end PressureWitness

namespace SixWitness

variable {F : Type*} [Field F] {c : F}
  (hc : Pressure.evalInt c chart6WitnessQuartic = 0)

private theorem cosineRoot (h : Pressure.evalInt c chart6WitnessQuartic = 0) :
    (witnessQuartic chart6WitnessQuartic).eval₂ (Int.castRingHom F) c = 0 :=
  (chartSix_witnessQuartic_eval₂ c).trans h

private theorem leadingNonzero : chart6WitnessQuartic.getD 4 0 ≠ 0 := by decide

abbrev reduction : WitnessIntegers chart6WitnessQuartic →+* F :=
  witnessResidue chart6WitnessQuartic c (cosineRoot hc) leadingNonzero

local notation "L" => GoodReductionRing (reduction hc)

private def constFraction (a : ℤ) (b : ℕ) (hb : (b : F) ≠ 0) : L :=
  fraction (reduction hc) (a : WitnessIntegers chart6WitnessQuartic) (b : WitnessIntegers chart6WitnessQuartic)
    (by simpa using hb)

private theorem residue_constFraction (a : ℤ) (b : ℕ) (hb : (b : F) ≠ 0) :
    residue (reduction hc) (constFraction hc a b hb) = (a : F)/(b : F) := by
  rw [constFraction,residue_fraction,map_intCast,map_natCast]

structure GoodConstants (F : Type*) [Field F] : Prop where
  five : (5 : F) ≠ 0
  nine : (9 : F) ≠ 0
  current : (2800 : F) ≠ 0
  quarticLead : (↑(chart6WitnessQuartic.getD 4 0) : F) ≠ 0
  elimination : (↑chart6WitnessTDenominator : F) ≠ 0

def parameters (h : GoodConstants F) : CircularParameters L :=
  ⟨constFraction hc (-1) 9 h.nine,constFraction hc 881 2800 h.current,constFraction hc 4 5 h.five,
    WitnessIntegers.cosine (cosineRoot hc) leadingNonzero h.quarticLead,
    WitnessIntegers.solvedParameter (cosineRoot hc) leadingNonzero h.quarticLead
      chart6WitnessTNumerator chart6WitnessTDenominator h.elimination,0,0,0,0,0⟩

def coefficients {S : Type*} [Field S] (c t : S) : CircularParameters S :=
  ⟨-1/9,881/2800,4/5,c,t,0,0,0,0,0⟩

theorem parameters_residue (h : GoodConstants F) :
    (parameters hc h).map (residue (reduction hc)) =
      coefficients c (Pressure.evalInt c chart6WitnessTNumerator/(chart6WitnessTDenominator : F)) := by
  simp [parameters,CircularParameters.map,coefficients,residue_constFraction,WitnessIntegers.residue_solvedParameter]

def exactReduction (a : ℝ) (ha : Pressure.evalInt a chart6WitnessQuartic = 0) :
    WitnessIntegers chart6WitnessQuartic →+* ℝ :=
  witnessExact chart6WitnessQuartic a (cosineRoot ha) leadingNonzero

theorem exactReduction_injective (a : ℝ) (ha : Pressure.evalInt a chart6WitnessQuartic = 0) :
    Function.Injective (exactReduction a ha) :=
  witnessExact_injective chart6WitnessQuartic a (cosineRoot ha) leadingNonzero
    chartSix_normalizedWitnessQuartic_irreducible

def exactMap (a : ℝ) (ha : Pressure.evalInt a chart6WitnessQuartic = 0) : L →+* ℝ :=
  exactValue (reduction hc) (exactReduction a ha) (exactReduction_injective a ha)

private theorem exact_constFraction (a : ℝ) (ha : Pressure.evalInt a chart6WitnessQuartic = 0)
    (i : ℤ) (j : ℕ) (hj : (j : F) ≠ 0) :
    exactMap hc a ha (constFraction hc i j hj) = (i : ℝ)/(j : ℝ) := by
  rw [exactMap,constFraction,exactValue_fraction,map_intCast,map_natCast]

theorem parameters_exact (h : GoodConstants F) (a : ℝ) (ha : Pressure.evalInt a chart6WitnessQuartic = 0) :
    (parameters hc h).map (exactMap hc a ha) =
      coefficients a (Pressure.evalInt a chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ)) := by
  have he := WitnessIntegers.exact_solvedParameter (cosineRoot hc) leadingNonzero a (cosineRoot ha)
    chartSix_normalizedWitnessQuartic_irreducible h.quarticLead chart6WitnessTNumerator
    chart6WitnessTDenominator h.elimination
  have hc' := WitnessIntegers.exact_cosine (cosineRoot hc) leadingNonzero a (cosineRoot ha)
    chartSix_normalizedWitnessQuartic_irreducible h.quarticLead
  simp only [parameters,CircularParameters.map,coefficients,exact_constFraction,
    map_one,map_zero,Int.cast_neg,Int.cast_one,Int.cast_ofNat,Nat.cast_ofNat]
  change exactMap hc a ha _ = _ at he hc'
  rw [he,hc']

local instance : Fact (Nat.Prime 73) := ⟨by decide⟩
local instance : Fact (Nat.Prime 113) := ⟨by decide⟩

theorem goodConstants73 : GoodConstants (ZMod 73) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem goodConstants113 : GoodConstants (ZMod 113) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem root73 : Pressure.evalInt (8 : ZMod 73) chart6WitnessQuartic = 0 :=
  chart6_reduction_73.root

theorem root113 : Pressure.evalInt (42 : ZMod 113) chart6WitnessQuartic = 0 :=
  chart6_reduction_113.root

theorem parameters73 :
    (parameters root73 goodConstants73).map
      (residue (reduction root73)) = coefficients (8 : ZMod 73) 26 := by
  refine (parameters_residue root73 goodConstants73).trans ?_
  exact congrArg (coefficients 8)
    ((div_eq_iff chart6_reduction_73.parameterDenominator).2 chart6_reduction_73.parameter)

theorem parameters113 :
    (parameters root113 goodConstants113).map
      (residue (reduction root113)) = coefficients (42 : ZMod 113) 60 := by
  refine (parameters_residue root113 goodConstants113).trans ?_
  exact congrArg (coefficients 42)
    ((div_eq_iff chart6_reduction_113.parameterDenominator).2 chart6_reduction_113.parameter)

def PivotDenominators (F : Type*) [Field F] : Prop :=
  ∀ n : ℕ, n ∈ [2,3,4,7,40,112,400,1619,8149551] → (n : F) ≠ 0

theorem pivotDenominators73 : PivotDenominators (ZMod 73) := by
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem pivotDenominators113 : PivotDenominators (ZMod 113) := by
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private def localGamma (h : PivotDenominators F) : Matrix (Fin 2) (Fin 2) L :=
  !![constFraction hc (-213) 40 (h 40 (by decide)),constFraction hc 2131 400 (h 400 (by decide));
     constFraction hc 375 112 (h 112 (by decide)),constFraction hc 1393 400 (h 400 (by decide))]

def completion (h : GoodConstants F) (hb : PivotDenominators F) : CircularCompletion L :=
  solveCircularCompletionWithPivots (parameters hc h)
    (constFraction hc 2 7 (hb 7 (by decide))) (constFraction hc 7 2 (hb 2 (by decide)))
    (constFraction hc 5 4 (hb 4 (by decide))) (constFraction hc 1 2 (hb 2 (by decide)))
    (constFraction hc 1 3 (hb 3 (by decide))) (constFraction hc (-560) 1619 (hb 1619 (by decide)))
    (constFraction hc (-224000) 8149551 (hb 8149551 (by decide))) (localGamma hc hb)

private structure PivotValues (S : Type*) [Field S] : Prop where
  pitch : (coefficients (0 : S) 0).w = 2/7
  alphaInv : (coefficients (0 : S) 0).alpha⁻¹ = -560/1619
  gamma : (coefficients (0 : S) 0).gamma = !![-213/40,2131/400;375/112,1393/400]
  detInv : (coefficients (0 : S) 0).gamma.det⁻¹ = -224000/8149551

private theorem pivotValuesReal : PivotValues ℝ := by
  have hG : (coefficients (0 : ℝ) 0).gamma = !![-213/40,2131/400;375/112,1393/400] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [coefficients,CircularParameters.gamma,CircularParameters.w]
  refine ⟨?_,?_,hG,?_⟩
  · norm_num [coefficients,CircularParameters.w]
  · norm_num [coefficients,CircularParameters.w,CircularParameters.alpha]
  · rw [hG,Matrix.det_fin_two]
    norm_num

private theorem pivotValues73 : PivotValues (ZMod 73) := by
  have hG : (coefficients (0 : ZMod 73) 0).gamma = !![-213/40,2131/400;375/112,1393/400] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,hG,?_⟩
  rw [hG,Matrix.det_fin_two]
  decide +kernel

private theorem pivotValues113 : PivotValues (ZMod 113) := by
  have hG : (coefficients (0 : ZMod 113) 0).gamma = !![-213/40,2131/400;375/112,1393/400] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,hG,?_⟩
  rw [hG,Matrix.det_fin_two]
  decide +kernel

private theorem completion_map {S : Type*} [Field S] (h : GoodConstants F) (hb : PivotDenominators F)
    (f : L →+* S) (v t : S) (hx : (parameters hc h).map f = coefficients v t)
    (hv : PivotValues S)
    (hf : ∀ (i : ℤ) (j : ℕ) (hj : (j : F) ≠ 0), f (constFraction hc i j hj) = (i : S)/(j : S)) :
    (completion hc h hb).map f = solveCircularCompletion (coefficients v t) := by
  let x := coefficients v t
  have hW : x.w = 2/7 := hv.pitch
  have hA : x.alpha⁻¹ = -560/1619 := hv.alphaInv
  have hG : x.gamma = !![-213/40,2131/400;375/112,1393/400] := hv.gamma
  have hD : x.gamma.det⁻¹ = -224000/8149551 := hv.detInv
  have hx' : (parameters hc h).map f = x := hx
  have hEta : x.eta = 4/5 := rfl
  have hC := solveCircularCompletionWithPivots_map (parameters hc h) f
    (constFraction hc 2 7 (hb 7 (by decide))) (constFraction hc 7 2 (hb 2 (by decide)))
    (constFraction hc 5 4 (hb 4 (by decide))) (constFraction hc 1 2 (hb 2 (by decide)))
    (constFraction hc 1 3 (hb 3 (by decide))) (constFraction hc (-560) 1619 (hb 1619 (by decide)))
    (constFraction hc (-224000) 8149551 (hb 8149551 (by decide))) (localGamma hc hb)
    (by rw [hf,hx',hW]; norm_num)
    (by rw [hf,hf]; simp [div_eq_mul_inv,mul_comm])
    (by rw [hf,show f (parameters hc h).eta = x.eta from congrArg CircularParameters.eta hx',hEta]
        simp [div_eq_mul_inv,mul_comm])
    (by rw [hf]; simp [one_div])
    (by rw [hf]; simp [one_div])
    (by rw [hf,hx',hA]; norm_num)
    (by rw [hx',hG]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [localGamma,hf])
    (by rw [hf,hx',hD]; norm_num)
  rw [hx] at hC
  exact hC

theorem completion_exact (h : GoodConstants F) (hb : PivotDenominators F) (a : ℝ)
    (ha : Pressure.evalInt a chart6WitnessQuartic = 0) :
    (completion hc h hb).map (exactMap hc a ha) = solveCircularCompletion
      (coefficients a (Pressure.evalInt a chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ))) :=
  completion_map hc h hb _ _ _ (parameters_exact hc h a ha) pivotValuesReal (exact_constFraction hc a ha)

theorem completion_residue73 :
    (completion root73 goodConstants73 pivotDenominators73).map (residue (reduction root73)) =
      solveCircularCompletion (coefficients (8 : ZMod 73) 26) :=
  completion_map root73 goodConstants73 pivotDenominators73 _ _ _ parameters73 pivotValues73
    (residue_constFraction root73)

theorem completion_residue113 :
    (completion root113 goodConstants113 pivotDenominators113).map (residue (reduction root113)) =
      solveCircularCompletion (coefficients (42 : ZMod 113) 60) :=
  completion_map root113 goodConstants113 pivotDenominators113 _ _ _ parameters113 pivotValues113
    (residue_constFraction root113)

def recurrence (h : GoodConstants F) (hb : PivotDenominators F) : CircularRecurrenceScalars L :=
  CircularRecurrenceScalars.fromRing (parameters hc h) (completion hc h hb)
    (constFraction hc 2 7 (hb 7 (by decide))) (constFraction hc 7 2 (hb 2 (by decide)))
    (constFraction hc 5 4 (hb 4 (by decide))) (constFraction hc 1 2 (hb 2 (by decide)))
    (constFraction hc 1 3 (hb 3 (by decide)))

private theorem chart_map {S : Type*} [Field S] (h : GoodConstants F) (hb : PivotDenominators F)
    (f : L →+* S) (x : CircularParameters S)
    (hx : (parameters hc h).map f = x) (hy : (completion hc h hb).map f = solveCircularCompletion x)
    (hw : x.w = 2/7) (he : x.eta = 4/5)
    (hf : ∀ (i : ℤ) (j : ℕ) (hj : (j : F) ≠ 0), f (constFraction hc i j hj) = (i : S)/(j : S))
    (chart : CircularFrequencyChart) :
    ((recurrence hc h hb).chartPolynomial chart).map f = chart.modulus x (solveCircularCompletion x) 1 ∧
      AddMonoidAlgebra.mapRingHom ℤ f ((recurrence hc h hb).chartRepresentative chart) =
        chart.secondMember x (solveCircularCompletion x) 1+circularCanonicalObstructionRaw x (solveCircularCompletion x) := by
  have hChart := CircularRecurrenceScalars.fromRing_map_chart_pair (parameters hc h) (completion hc h hb) f
    (constFraction hc 2 7 (hb 7 (by decide))) (constFraction hc 7 2 (hb 2 (by decide)))
    (constFraction hc 5 4 (hb 4 (by decide))) (constFraction hc 1 2 (hb 2 (by decide)))
    (constFraction hc 1 3 (hb 3 (by decide)))
    (by rw [hf,hx,hw]; norm_num)
    (by rw [hf,hf]; simp [div_eq_mul_inv,mul_comm])
    (by rw [hf,show f (parameters hc h).eta = x.eta from congrArg CircularParameters.eta hx,he]
        simp [div_eq_mul_inv,mul_comm])
    (by rw [hf]; simp [one_div])
    (by rw [hf]; simp [one_div]) chart
  dsimp only at hChart
  rw [hx,hy] at hChart
  exact hChart

theorem chart_map_exact (h : GoodConstants F) (hb : PivotDenominators F) (a : ℝ)
    (ha : Pressure.evalInt a chart6WitnessQuartic = 0) (chart : CircularFrequencyChart) :
    let f := exactMap hc a ha
    let x := coefficients a (Pressure.evalInt a chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ))
    ((recurrence hc h hb).chartPolynomial chart).map f = chart.modulus x (solveCircularCompletion x) 1 ∧
      AddMonoidAlgebra.mapRingHom ℤ f ((recurrence hc h hb).chartRepresentative chart) =
        chart.secondMember x (solveCircularCompletion x) 1+circularCanonicalObstructionRaw x (solveCircularCompletion x) :=
  chart_map hc h hb _ _ (parameters_exact hc h a ha) (completion_exact hc h hb a ha)
    pivotValuesReal.pitch rfl (exact_constFraction hc a ha) chart

theorem chart_map_residue73 (chart : CircularFrequencyChart) :
    let f := residue (reduction root73)
    let x := coefficients (8 : ZMod 73) 26
    ((recurrence root73 goodConstants73 pivotDenominators73).chartPolynomial chart).map f =
      chart.modulus x (solveCircularCompletion x) 1 ∧
      AddMonoidAlgebra.mapRingHom ℤ f ((recurrence root73 goodConstants73 pivotDenominators73).chartRepresentative chart) =
        chart.secondMember x (solveCircularCompletion x) 1+circularCanonicalObstructionRaw x (solveCircularCompletion x) :=
  chart_map root73 goodConstants73 pivotDenominators73 _ _ parameters73 completion_residue73
    pivotValues73.pitch rfl (residue_constFraction root73) chart

theorem chart_map_residue113 (chart : CircularFrequencyChart) :
    let f := residue (reduction root113)
    let x := coefficients (42 : ZMod 113) 60
    ((recurrence root113 goodConstants113 pivotDenominators113).chartPolynomial chart).map f =
      chart.modulus x (solveCircularCompletion x) 1 ∧
      AddMonoidAlgebra.mapRingHom ℤ f ((recurrence root113 goodConstants113 pivotDenominators113).chartRepresentative chart) =
        chart.secondMember x (solveCircularCompletion x) 1+circularCanonicalObstructionRaw x (solveCircularCompletion x) :=
  chart_map root113 goodConstants113 pivotDenominators113 _ _ parameters113 completion_residue113
    pivotValues113.pitch rfl (residue_constFraction root113) chart

end SixWitness

end

end GarrenBoozer.Generic
