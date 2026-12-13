import GarrenBoozer.Generic.CircularChartLocalization
import GarrenBoozer.Generic.LinearChartCoordinateNorm
import GarrenBoozer.Generic.LinearPhysicalPolarization
import GarrenBoozer.Generic.QuotientCoordinateReduction

namespace GarrenBoozer.Generic

open Polynomial FrequencyQuotientCoordinates

noncomputable section

local notation "A" => CircularCoordinateRing
local notation "R" => RegularCircularCoordinateRing

def CircularFrequencyChart.degreeIndex : CircularFrequencyChart → ℕ
  | .six => 5
  | .four => 3
  | .seven => 6

theorem CircularFrequencyChart.modulus_natDegree_le {K : Type*} [Field K] [CharZero K]
    (chart : CircularFrequencyChart) (x : CircularParameters K) (y : CircularCompletion K)
    (hx : x.Regular) : (chart.modulus x y 1).natDegree ≤ chart.degreeIndex+1 := by
  have h := x.regular_pivots hx
  cases chart
  · exact evenFrequencyPolynomial_natDegree_le _
      (circularSignedLinearMinor_range x y 1 one_ne_zero h.1 1)
  · exact circularFrequencyChartFour_natDegree_le x y 1 one_ne_zero h.1 h.2.1
  · exact clearFrequencyPole_natDegree_le _
      (circularSignedLinearMinor_range x y 1 one_ne_zero h.1 1)

private def CircularFrequencyChart.gate (chart : CircularFrequencyChart) : R :=
  chart.localizedModulus.coeff (chart.degreeIndex+1)*chart.localizedModulus.coeff 0

private abbrev ChartRing (chart : CircularFrequencyChart) := Localization.Away chart.gate

private def chartEval {K : Type*} [Field K] [CharZero K] (chart : CircularFrequencyChart)
    (x : CircularParameters K) (hx : x.Regular) (hg : regularCircularParameterEval x hx chart.gate ≠ 0) :
    ChartRing chart →+* K :=
  IsLocalization.Away.lift (g := regularCircularParameterEval x hx) chart.gate
    (isUnit_iff_ne_zero.mpr hg)

private theorem gateNumeratorUnit (chart : CircularFrequencyChart) :
    IsUnit (algebraMap R (ChartRing chart) (chart.localizedModulus.coeff (chart.degreeIndex+1))) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := ChartRing chart) chart.gate
  change IsUnit (algebraMap R (ChartRing chart)
    (chart.localizedModulus.coeff (chart.degreeIndex+1)*chart.localizedModulus.coeff 0)) at h
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private def normalizedTail (chart : CircularFrequencyChart) :
    Fin (chart.degreeIndex+1) → ChartRing chart :=
  fun i => ↑(gateNumeratorUnit chart).unit⁻¹ *
    algebraMap R (ChartRing chart) (chart.localizedModulus.coeff i.val)

private theorem tailZero_unit (chart : CircularFrequencyChart) : IsUnit (normalizedTail chart 0) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := ChartRing chart) chart.gate
  change IsUnit (algebraMap R (ChartRing chart)
    (chart.localizedModulus.coeff (chart.degreeIndex+1)*chart.localizedModulus.coeff 0)) at h
  rw [map_mul] at h
  exact ((gateNumeratorUnit chart).unit⁻¹).isUnit.mul (isUnit_of_mul_isUnit_right h)

private def localizedFrequencyRoot (chart : CircularFrequencyChart) [Nontrivial (ChartRing chart)] :
    (FrequencyQuotientCoordinates (normalizedTail chart))ˣ :=
  let h := tailZero_unit chart
  frequencyRootUnitWith (normalizedTail chart) (↑h.unit⁻¹)
    ((congrArg (fun c => c * (↑h.unit⁻¹ : ChartRing chart)) h.unit_spec.symm).trans h.unit.mul_inv)

private def normInChart (chart : CircularFrequencyChart) [Nontrivial (ChartRing chart)] :
    ChartRing chart :=
  let a := normalizedTail chart
  let q := AddMonoidAlgebra.mapRingHom ℤ (algebraMap R (ChartRing chart))
    (chart.localizedSecondMember+regularCircularRecurrence.canonicalDet)
  (quotientMulMatrix a (LaurentPolynomial.eval₂ (scalarHom a) (localizedFrequencyRoot chart) q).coeff).det

private def normInChartTotal (chart : CircularFrequencyChart) : ChartRing chart := by
  classical
  exact if h : Nontrivial (ChartRing chart) then @normInChart chart h else 0

private theorem gate_eval {K : Type*} [Field K] [CharZero K] (chart : CircularFrequencyChart)
    (x : CircularParameters K) (hx : x.Regular) :
    regularCircularParameterEval x hx chart.gate =
      (chart.modulus x (solveCircularCompletion x) 1).coeff (chart.degreeIndex+1)*
      (chart.modulus x (solveCircularCompletion x) 1).coeff 0 := by
  have h := chart.localizedModulus_eval x hx
  rw [CircularFrequencyChart.gate,map_mul,← coeff_map,h,← coeff_map,h]

private theorem normInChart_eval {K : Type*} [Field K] [CharZero K] (chart : CircularFrequencyChart)
    (x : CircularParameters K) (hx : x.Regular) (hg : regularCircularParameterEval x hx chart.gate ≠ 0)
    (hd : (chart.modulus x (solveCircularCompletion x) 1).natDegree = chart.degreeIndex+1)
    (h₀ : (chart.modulus x (solveCircularCompletion x) 1).coeff 0 ≠ 0) :
    chartEval chart x hx hg (normInChartTotal chart) =
      chart.canonicalCoordinateDetRaw x (solveCircularCompletion x) chart.degreeIndex h₀ := by
  classical
  let f := chartEval chart x hx hg
  let e := regularCircularParameterEval x hx
  let a := normalizedTail chart
  let p := chart.modulus x (solveCircularCompletion x) 1
  let hS := f.domain_nontrivial
  have hMapHom : f.comp (algebraMap R (ChartRing chart)) = e :=
    IsLocalization.Away.lift_comp _ _
  have hMap (r : R) : f (algebraMap R (ChartRing chart) r) = e r :=
    congrFun (congrArg DFunLike.coe hMapHom) r
  have hcf (i : ℕ) : e (chart.localizedModulus.coeff i) = p.coeff i := by
    rw [← coeff_map,chart.localizedModulus_eval]
  have ha : f ∘ a = normalizedFrequencyCoefficients p chart.degreeIndex := by
    funext i
    change f (↑(gateNumeratorUnit chart).unit⁻¹ * algebraMap R (ChartRing chart)
      (chart.localizedModulus.coeff i.val)) = _
    rw [map_mul,show f (↑(gateNumeratorUnit chart).unit⁻¹) =
      (f ↑(gateNumeratorUnit chart).unit)⁻¹ from Units.val_inv_eq_inv_val
        ((gateNumeratorUnit chart).unit.map f.toMonoidHom),IsUnit.unit_spec,hMap,hMap,hcf,hcf]
    have hTop : p.coeff (chart.degreeIndex+1) = p.leadingCoeff := congrArg p.coeff hd.symm
    rw [hTop]
    rfl
  have ha₀ : f (a 0) ≠ 0 := by
    change (f ∘ a) 0 ≠ 0
    rw [ha]
    exact normalizedFrequencyCoefficients_zero_ne _ h₀
  let q := chart.localizedSecondMember+regularCircularRecurrence.canonicalDet
  let d := @localizedFrequencyRoot chart hS
  simp only [normInChartTotal,dite_eq_left hS,normInChart]
  change f (quotientMulMatrix a (LaurentPolynomial.eval₂ (scalarHom a) d
    (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R (ChartRing chart)) q)).coeff).det = _
  rw [coordinateNorm_map f a d rfl ha₀]
  have hq : AddMonoidAlgebra.mapRingHom ℤ f
      (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R (ChartRing chart)) q) =
      chart.secondMember x (solveCircularCompletion x) 1+
        circularCanonicalObstructionRaw x (solveCircularCompletion x) := by
    change ((AddMonoidAlgebra.mapRingHom ℤ f).comp
      (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R (ChartRing chart)))) q = _
    rw [← AddMonoidAlgebra.mapRingHom_comp,hMapHom]
    change AddMonoidAlgebra.mapRingHom ℤ e (_+_) = _
    rw [map_add,chart.localizedSecondMember_eval,regularCircularObstruction_eval]
  rw [hq]
  let qK := chart.secondMember x (solveCircularCompletion x) 1+
    circularCanonicalObstructionRaw x (solveCircularCompletion x)
  let norm (b : Fin (chart.degreeIndex+1) → K) :=
    if h : b 0 ≠ 0 then (quotientMulMatrix b (coordinateLaurentEvaluation b h qK).coeff).det else 0
  have ha' : (f ∘ a) 0 ≠ 0 := ha₀
  have hb : normalizedFrequencyCoefficients p chart.degreeIndex 0 ≠ 0 :=
    normalizedFrequencyCoefficients_zero_ne _ h₀
  have h := congrArg norm ha
  simp only [norm,dite_eq_left ha',dite_eq_left hb] at h
  exact h

private def awayNumerator {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (g : B) [IsLocalization.Away g S] (z : S) : B :=
  (IsLocalization.surj (Submonoid.powers g) z).choose.1

private theorem awayNumerator_eval_ne_zero
    {B S K : Type*} [CommRing B] [CommRing S] [Algebra B S] [Field K]
    (g : B) [IsLocalization.Away g S] (z : S) (f : S →+* K) :
    f (algebraMap B S (awayNumerator g z)) ≠ 0 ↔ f z ≠ 0 := by
  let w := IsLocalization.surj (Submonoid.powers g) z
  have h := congrArg f w.choose_spec
  change f (z*algebraMap B S w.choose.2) = f (algebraMap B S (awayNumerator g z)) at h
  rw [← h,map_mul]
  have hu := (IsLocalization.map_units S w.choose.2).map f
  exact mul_ne_zero_iff_right hu.ne_zero

/-- All regularity, leading and constant coefficient, and norm conditions
for this frequency chart are expressed by one rational polynomial. -/
def CircularFrequencyChart.openPolynomial (chart : CircularFrequencyChart) : A :=
  circularRegularityPolynomial*
    awayNumerator circularRegularityPolynomial chart.gate*
    awayNumerator circularRegularityPolynomial (awayNumerator chart.gate (normInChartTotal chart))

def CircularFrequencyChart.Valid {K : Type*} [Field K] [CharZero K]
    (chart : CircularFrequencyChart) (x : CircularParameters K) : Prop :=
  ∃ (hx : x.Regular) (h₀ : (chart.modulus x (solveCircularCompletion x) 1).coeff 0 ≠ 0),
    (chart.modulus x (solveCircularCompletion x) 1).natDegree = chart.degreeIndex+1 ∧
      chart.canonicalCoordinateDet x (solveCircularCompletion x) hx chart.degreeIndex h₀ ≠ 0

theorem CircularFrequencyChart.openPolynomial_eval_ne_zero {K : Type*} [Field K] [CharZero K]
    (chart : CircularFrequencyChart) (x : CircularParameters K) :
    MvPolynomial.eval₂Hom (algebraMap ℚ K) x.coordinates chart.openPolynomial ≠ 0 ↔ chart.Valid x := by
  let p := chart.modulus x (solveCircularCompletion x) 1
  let e := MvPolynomial.eval₂Hom (algebraMap ℚ K) x.coordinates
  have he (hx : x.Regular) (a : A) :
      regularCircularParameterEval x hx (algebraMap A R a) = e a :=
    IsLocalization.Away.lift_eq _ _ a
  have hgate (hx : x.Regular) :
      e (awayNumerator circularRegularityPolynomial chart.gate) ≠ 0 ↔
        regularCircularParameterEval x hx chart.gate ≠ 0 := by
    rw [← he hx]
    exact awayNumerator_eval_ne_zero _ _ _
  have hnorm (hx : x.Regular) (hg : regularCircularParameterEval x hx chart.gate ≠ 0) :
      e (awayNumerator circularRegularityPolynomial (awayNumerator chart.gate (normInChartTotal chart))) ≠ 0 ↔
        chartEval chart x hx hg (normInChartTotal chart) ≠ 0 := by
    have hc (r : R) : chartEval chart x hx hg (algebraMap R (ChartRing chart) r) =
        regularCircularParameterEval x hx r := IsLocalization.Away.lift_eq _ _ r
    rw [← he hx,(awayNumerator_eval_ne_zero _ _ _),← hc]
    exact awayNumerator_eval_ne_zero _ _ (chartEval chart x hx hg)
  change e chart.openPolynomial ≠ 0 ↔ _
  simp only [openPolynomial,map_mul,mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨hreg,hg⟩,hn⟩
    have hx := (circularRegularityPolynomial_eval_ne_zero x).1 hreg
    have hg' := (hgate hx).1 hg
    have hcf : p.coeff (chart.degreeIndex+1) ≠ 0 ∧ p.coeff 0 ≠ 0 := by
      rw [gate_eval,mul_ne_zero_iff] at hg'
      exact hg'
    have hd := natDegree_eq_of_le_of_coeff_ne_zero
      (chart.modulus_natDegree_le x (solveCircularCompletion x) hx) hcf.1
    refine ⟨hx,hcf.2,hd,?_⟩
    have hc := (hnorm hx hg').1 hn
    rwa [normInChart_eval chart x hx hg' hd hcf.2,canonicalCoordinateDetRaw_eq chart _ _ hx] at hc
  · rintro ⟨hx,h₀,hd,hn⟩
    change p.coeff 0 ≠ 0 at h₀
    have hp : p ≠ 0 := by intro h; exact h₀ (by rw [h,coeff_zero])
    have htop : p.coeff (chart.degreeIndex+1) ≠ 0 := by
      rw [← show p.natDegree = _ from hd,← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hp
    have hg : regularCircularParameterEval x hx chart.gate ≠ 0 := by
      rw [gate_eval]
      exact mul_ne_zero htop h₀
    refine ⟨⟨(circularRegularityPolynomial_eval_ne_zero x).2 hx,(hgate hx).2 hg⟩,(hnorm hx hg).2 ?_⟩
    rwa [normInChart_eval chart x hx hg hd h₀,canonicalCoordinateDetRaw_eq chart _ _ hx]

def circularRigidityOpen : Set (PrimeSpectrum A) :=
  ⋃ chart : CircularFrequencyChart, PrimeSpectrum.basicOpen chart.openPolynomial

theorem circularRigidityOpen_isOpen : IsOpen circularRigidityOpen :=
  isOpen_iUnion (fun _ => PrimeSpectrum.isOpen_basicOpen)

theorem circularRigidityOpen_mem (x : CircularParameters ℝ) :
    realPoint x.coordinates ∈ circularRigidityOpen ↔ ∃ chart : CircularFrequencyChart, chart.Valid x := by
  simp only [circularRigidityOpen,Set.mem_iUnion]
  exact exists_congr (fun chart => chart.openPolynomial_eval_ne_zero x)

/-- The same open set suffices for every nonzero integer frequency. -/
theorem toroidalMode_rigidity_on_circularRigidityOpen (x : CircularParameters ℝ)
    (hx : realPoint x.coordinates ∈ circularRigidityOpen) (m : ℤ) (hm : m ≠ 0)
    (k t k₂ t₂ : ℂ) :
    let y := solveCircularCompletion x
    let d := (m : ℂ)*Complex.I
    let u := Units.mk0 d (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero)
    let U := circularModeCurvatureColumn x y Complex.ofRealHom u 1
    let V := circularModeTorsionColumn x y Complex.ofRealHom u 1
    let U₂ := circularModeCurvatureColumn x y Complex.ofRealHom u 2
    let V₂ := circularModeTorsionColumn x y Complex.ofRealHom u 2
    let F := circularModeForcing x y Complex.ofRealHom d
    (∀ j : Fin 3, U j*k+V j*t=0) →
    (∀ j : Fin 3, U₂ j*k₂+V₂ j*t₂+F k t j=0) → k=0 ∧ t=0 := by
  obtain ⟨chart,hreg,h₀,hdeg,hn⟩ := (circularRigidityOpen_mem x).1 hx
  exact chart.toroidalMode_rigidity x (solveCircularCompletion x) hreg chart.degreeIndex
    hdeg h₀ hn m hm k t k₂ t₂

theorem circularRigidityOpen_dense_of_witness {K : Type*} [Field K] [CharZero K]
    (chart : CircularFrequencyChart) (x : CircularParameters K) (hx : chart.Valid x) :
    Dense circularRigidityOpen := by
  have hp := (chart.openPolynomial_eval_ne_zero x).2 hx
  exact (chartUnion_open_dense (fun c : CircularFrequencyChart => c.openPolynomial)
    ⟨chart,fun h => hp (by rw [h,map_zero])⟩).2

def circularSymmetricRestriction : A →+* MvPolynomial (Fin 7) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if h : i.val < 7 then MvPolynomial.X ⟨i.val,h⟩ else 0)

private theorem circularSymmetricRestriction_eval {K : Type*} [Field K] [CharZero K]
    (x : CircularParameters K) (hx : x.reflectionSymmetric) :
    (MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun i : Fin 7 => x.coordinates (Fin.castLE (by decide) i))).comp
      circularSymmetricRestriction = MvPolynomial.eval₂Hom (algebraMap ℚ K) x.coordinates := by
  rcases hx with ⟨hs,hj,hl⟩
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [circularSymmetricRestriction,MvPolynomial.eval₂Hom_C]
  · intro i
    fin_cases i <;> simp [circularSymmetricRestriction,MvPolynomial.eval₂Hom_X',
      CircularParameters.coordinates,hs,hj,hl]

def circularSymmetricRigidityOpen : Set (PrimeSpectrum (MvPolynomial (Fin 7) ℚ)) :=
  ⋃ chart : CircularFrequencyChart, PrimeSpectrum.basicOpen
    (circularSymmetricRestriction chart.openPolynomial)

theorem circularSymmetricRigidityOpen_mem (x : CircularParameters ℝ) (hs : x.reflectionSymmetric) :
    realPoint (fun i : Fin 7 => x.coordinates (Fin.castLE (by decide) i)) ∈
      circularSymmetricRigidityOpen ↔ realPoint x.coordinates ∈ circularRigidityOpen := by
  rw [circularRigidityOpen_mem]
  simp only [circularSymmetricRigidityOpen,Set.mem_iUnion]
  apply exists_congr
  intro chart
  refine (realPoint_mem_principalOpen _ _).trans ?_
  have h := congrArg (fun f : A →+* ℝ => f chart.openPolynomial) (circularSymmetricRestriction_eval x hs)
  exact (Iff.of_eq (congrArg (· ≠ (0 : ℝ)) h)).trans (chart.openPolynomial_eval_ne_zero x)

theorem circularSymmetricRigidityOpen_open_dense_of_witness {K : Type*} [Field K] [CharZero K]
    (chart : CircularFrequencyChart) (x : CircularParameters K)
    (hs : x.reflectionSymmetric) (hx : chart.Valid x) :
    IsOpen circularSymmetricRigidityOpen ∧ Dense circularSymmetricRigidityOpen := by
  apply chartUnion_dense_on_slice circularSymmetricRestriction
  refine ⟨chart,fun h => (chart.openPolynomial_eval_ne_zero x).2 hx ?_⟩
  have hcomp := congrArg (fun f : A →+* K => f chart.openPolynomial)
    (circularSymmetricRestriction_eval x hs)
  rw [RingHom.comp_apply,h,map_zero] at hcomp
  exact hcomp.symm

end

end GarrenBoozer.Generic
