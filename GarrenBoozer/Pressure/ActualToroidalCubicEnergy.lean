import GarrenBoozer.Pressure.ActualPressureCubicFamily
import GarrenBoozer.Pressure.ToroidalCubicEnergy
import GarrenBoozer.NearAxis.ClosureCoefficients
import GarrenBoozer.NearAxis.PeriodicDiskGerm
import GarrenBoozer.NearAxis.ScalarDiskCoefficientTraces
import GarrenBoozer.NearAxis.UniformAmplitude
import GarrenBoozer.Vacuum.ChartFamilyBounds

namespace GarrenBoozer.Pressure

open AddCircle Geometry NearAxis Filter Set Matrix MvPolynomial
open scoped ComplexConjugate Topology

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

local notation "Trace" => C(AddCircle T, ℂ)

private def meanRemoval : Trace →L[ℝ] Trace :=
  ContinuousLinearMap.id ℝ Trace -
    (ContinuousLinearMap.const ℝ (AddCircle T)).comp ((fourierCoefficientCLM 0).restrictScalars ℝ)

private theorem meanRemoval_apply (w : Trace) (θ : AddCircle T) :
    meanRemoval w θ = w θ - fourierCoeff (w : AddCircle T → ℂ) 0 := by
  simp [meanRemoval, fourierCoefficientCLM_apply]

private theorem fourierCoeff_meanRemoval (w : Trace) (n : ℤ) :
    fourierCoeff (⇑(meanRemoval w)) n = if n = 0 then 0 else fourierCoeff (⇑w) n := by
  let L := (fourierCoefficientCLM (T := T) n).restrictScalars ℝ
  change L (meanRemoval w) = _
  have h : L (meanRemoval w) = fourierCoeff (⇑w) n -
      fourierCoeff (⇑((ContinuousLinearMap.const ℝ (AddCircle T)) (fourierCoeff (⇑w) 0))) n := by
    simp [meanRemoval, map_sub, L, fourierCoefficientCLM_apply]
  rw [h]
  rw [show ⇑((ContinuousLinearMap.const ℝ (AddCircle T)) (fourierCoeff (⇑w) 0)) =
    fun _ => fourierCoeff (⇑w) 0 from rfl, fourierCoeff_const]
  split_ifs with h <;> simp [h]

private theorem meanRemoval_real (w : Trace) (hw : ∀ θ, conj (w θ) = w θ) :
    ∀ θ, conj (meanRemoval w θ) = meanRemoval w θ := by
  intro θ
  have h := fourierCoeff_neg_of_real (w : AddCircle T → ℂ) hw 0
  rw [neg_zero] at h
  rw [meanRemoval_apply, map_sub, hw, ← h]

private theorem meanRemoval_eq_zero_of_constant (w : Trace) (hw : ∀ θ, w θ = w 0) :
    meanRemoval w = 0 := by
  ext θ
  rw [meanRemoval_apply, hw θ, show (w : AddCircle T → ℂ) = fun _ => w 0 from funext hw]
  simp [fourierCoeff_const]

private def cubicGramTraces : (Fin 4 → Trace) →L[ℝ] (Fin 4 → Trace) :=
  let p (j : Fin 4) : (Fin 4 → Trace) →L[ℝ] Trace := ContinuousLinearMap.proj j
  ContinuousLinearMap.pi ![2 • p 0, p 0 + p 2, p 1 + p 3, 2 • p 3]

omit [Fact (0 < T)] in
private theorem cubicGramTraces_apply (a : Fin 4 → Trace) (j : Fin 4) (θ : AddCircle T) :
    cubicGramTraces a j θ = cubicCoordinates (fun i => a i θ) j := by
  fin_cases j <;> simp [cubicGramTraces, cubicCoordinates, two_smul, two_mul]

private theorem cubicCoordinates_injective : Function.Injective cubicCoordinates := by
  intro a b h
  have h₀ := congrArg (fun w : EuclideanSpace ℂ (Fin 4) => w 0) h
  have h₁ := congrArg (fun w : EuclideanSpace ℂ (Fin 4) => w 1) h
  have h₂ := congrArg (fun w : EuclideanSpace ℂ (Fin 4) => w 2) h
  have h₃ := congrArg (fun w : EuclideanSpace ℂ (Fin 4) => w 3) h
  change 2 * a 0 = 2 * b 0 at h₀
  change a 0 + a 2 = b 0 + b 2 at h₁
  change a 1 + a 3 = b 1 + b 3 at h₂
  change 2 * a 3 = 2 * b 3 at h₃
  ext i
  fin_cases i
  · change a 0 = b 0
    linear_combination h₀/2
  · change a 1 = b 1
    linear_combination h₂-h₃/2
  · change a 2 = b 2
    linear_combination h₁-h₀/2
  · change a 3 = b 3
    linear_combination h₃/2

private theorem cubicCoordinates_zero : cubicCoordinates 0 = 0 := by
  ext i
  fin_cases i <;> simp [cubicCoordinates]

/-- Squared cubic RMS in both angular variables after removing toroidal
means, with the normalization of a single positive mode. -/
def centeredCubicEnergy (a : Fin 4 → Trace) : ℝ :=
  toroidalCubicGramEnergy (cubicGramTraces (fun j => meanRemoval (a j)))

theorem centeredCubicEnergy_eq_half_strength (a : Fin 4 → Trace) :
    centeredCubicEnergy a =
      (∫ θ, strengthSq (fun j => a j θ - fourierCoeff (⇑(a j)) 0)
        ∂haarAddCircle)/2 := by
  apply toroidalCubicGramEnergy_eq_half_strength
  intro j θ
  rw [cubicGramTraces_apply]
  simp_rw [meanRemoval_apply]

private def centeredCubicGramMap : (Fin 4 → Trace) →L[ℝ] (Fin 4 → Trace) :=
  cubicGramTraces.comp
    (ContinuousLinearMap.pi fun j : Fin 4 => meanRemoval.comp (ContinuousLinearMap.proj j))

/-- The total bound for uncentered coefficient traces. The selected mode
estimate is needed only when the first coefficient variation is constant. -/
theorem centeredCubicEnergy_eventually_lower
    (a : ℝ → Fin 4 → Trace) (ha : ∀ δ j θ, conj (a δ j θ) = a δ j θ)
    (hReg : ContDiffAt ℝ 2 a 0)
    (hRef : ∀ j θ, a 0 j θ = a 0 j 0)
    (n : ℤ) (hn : n ≠ 0) (C : ℝ)
    (hBound : (∀ j θ, deriv a 0 j θ = deriv a 0 j 0) →
      C ≤ strengthSq (fun j => fourierCoeff (⇑(((1/2 : ℝ) • iteratedDeriv 2 a 0) j)) n)) :
    ∀ c < C, ∀ᶠ δ in 𝓝[≠] 0, c*δ^4 ≤ centeredCubicEnergy (a δ) := by
  let g (δ : ℝ) := centeredCubicGramMap (a δ)
  let E (j : Fin 4) : (Fin 4 → Trace) →L[ℝ] Trace :=
    (ContinuousLinearMap.proj j).comp centeredCubicGramMap
  have hg₁ (j : Fin 4) : deriv (fun δ => g δ j) 0 = E j (deriv a 0) :=
    ((E j).hasFDerivAt.comp_hasDerivAt 0 (hReg.differentiableAt (by norm_num)).hasDerivAt).deriv
  refine totalCubicEnergy_eventually_lower_of_contDiffAt g ?_ ?_ ?_ n hn C ?_ ?_
  · intro δ j θ
    change conj (cubicGramTraces (fun i => meanRemoval (a δ i)) j θ) =
      cubicGramTraces (fun i => meanRemoval (a δ i)) j θ
    simp only [cubicGramTraces_apply]
    have h i := meanRemoval_real (a δ i) (ha δ i) θ
    fin_cases j <;> simp [cubicCoordinates, two_mul, map_add, h]
  · exact fun j => (E j).contDiff.contDiffAt.comp 0 hReg
  · intro j
    change cubicGramTraces (fun i => meanRemoval (a 0 i)) j = 0
    simp only [meanRemoval_eq_zero_of_constant _ (hRef _), ← Pi.zero_def, map_zero, Pi.zero_apply]
  · intro j
    rw [hg₁]
    change fourierCoeff (⇑(cubicGramTraces (fun i => meanRemoval (deriv a 0 i)) j)) 0 = 0
    have hw (i : Fin 4) := fourierCoeff_meanRemoval (deriv a 0 i) 0
    simp only [ite_true] at hw
    have hEq : cubicGramModeSq (cubicGramTraces (fun i => meanRemoval (deriv a 0 i))) 0 =
        strengthSq (0 : Coefficients) := by
      rw [cubicGramModeSq_eq_strength _ _ (cubicGramTraces_apply _) _]
      simp only [hw]
      rfl
    rw [strengthSq_coordinates, cubicCoordinates_zero] at hEq
    have hZero :
      ‖(WithLp.toLp 2 (fun i => fourierCoeff
        (⇑(cubicGramTraces (fun k => meanRemoval (deriv a 0 k)) i)) 0) :
        EuclideanSpace ℂ (Fin 4))‖ = 0 := by
      change _ ^ 2 / 16 = _ at hEq
      simpa using hEq
    have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v j) (norm_eq_zero.mp hZero)
    exact hcoord
  · intro hzero
    have hcenter (θ : AddCircle T) :
        cubicCoordinates (fun j => meanRemoval (deriv a 0 j) θ) = cubicCoordinates 0 := by
      ext j
      have h := congrArg (fun w : Trace => w θ) (hzero j)
      rw [hg₁] at h
      change cubicGramTraces (fun i => meanRemoval (deriv a 0 i)) j θ = 0 at h
      rw [cubicGramTraces_apply] at h
      rw [cubicCoordinates_zero]
      exact h
    have hFirst j θ : deriv a 0 j θ = deriv a 0 j 0 := by
      have h (t : AddCircle T) := congrFun (cubicCoordinates_injective (hcenter t)) j
      simp only [Pi.zero_apply, meanRemoval_apply] at h
      exact sub_left_inj.mp ((h θ).trans (h 0).symm)
    let a₂ : Fin 4 → Trace := (1/2 : ℝ) • iteratedDeriv 2 a 0
    have hSecond j : ((1/2 : ℝ) • iteratedDeriv 2 (fun δ => g δ j) 0) = E j a₂ := by
      ext θ
      let ev : Trace →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ θ
      have hReg' := (E j).contDiff.contDiffAt.comp 0 hReg
      have h := (secondDeriv_continuousTraceApply (ev.comp (E j)) hReg).symm.trans
        (secondDeriv_continuousTraceApply ev (f := fun δ => g δ j) hReg')
      change Complex.ofReal (1/2 : ℝ) * ev (iteratedDeriv 2 (fun δ => g δ j) 0) =
        ev (E j a₂)
      rw [← h]
      simp [a₂, Complex.real_smul]
    have hEq : cubicGramModeSq (fun j => (1/2 : ℝ) • iteratedDeriv 2 (fun δ => g δ j) 0) n =
        strengthSq (fun j => fourierCoeff (⇑(a₂ j)) n) := by
      simp_rw [hSecond]
      change cubicGramModeSq (cubicGramTraces (fun j => meanRemoval (a₂ j))) n = _
      rw [cubicGramModeSq_eq_strength _ _ (cubicGramTraces_apply _) _]
      simp [fourierCoeff_meanRemoval, hn]
    rw [hEq]
    exact hBound hFirst

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

local notation "Angle" => AddCircle (2*Real.pi)

/-- Transfer the total estimate to the actual disk Taylor coefficients, with
the same conditional mode estimate as the normalized physical theorem. -/
theorem centeredCubicEnergy_of_diskFamily
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {D : Set Transverse}
    {b : ℝ → Vec3 ℝ → ℝ} (hs : IsOpen s) (h₀ : (0 : ℝ) ∈ s)
    (hD : IsOpen D) (hD₀ : (0 : Transverse) ∈ D)
    (hb : CompactSpatialDerivativeTraces K s 4 b)
    (hK : ∀ φ ∈ Icc (0 : ℝ) (2*Real.pi), transverseSlice φ 0 ∈ K)
    (hbPer : ∀ δ ∈ s, ∀ u ∈ D,
      Function.Periodic (fun φ => b δ (transverseSlice φ u)) (2*Real.pi))
    (hbSlice : ∀ δ ∈ s, ∀ φ, ContDiffAt ℝ 3 (b δ) (transverseSlice φ 0))
    (hRef : ∀ φ : ℝ, diskTaylor (b 0 ∘ transverseSlice φ) 3 =
      diskTaylor (b 0 ∘ transverseSlice 0) 3)
    (hLower : ∀ δ ∈ s, ∀ φ : ℝ,
      diskTaylor (b δ ∘ transverseSlice φ) 2 = diskTaylor (b δ ∘ transverseSlice 0) 2)
    (n : ℤ) (hn : n ≠ 0) (C : ℝ) :
    let coef (j : Fin 4) (δ φ : ℝ) :=
      transverseCoefficient (diskTaylor (b δ ∘ transverseSlice φ) 3) (3-j.val) j.val
    ((∀ e (φ : ℝ),
        deriv (fun δ => (diskTaylor (b δ ∘ transverseSlice φ) 3).coeff e) 0 =
        deriv (fun δ => (diskTaylor (b δ ∘ transverseSlice 0) 3).coeff e) 0) →
      C ≤ strengthSq (fun j => Vacuum.geometricAngularMode n
        (fun φ => iteratedDeriv 2 (fun δ => coef j δ φ) 0 / 2))) →
    ∃ a : ℝ → Fin 4 → C(Angle, ℂ),
      (∀ δ ∈ s, ∀ j (φ : ℝ), a δ j (φ : Angle) = (coef j δ φ : ℂ)) ∧
      ∀ c < C, ∀ᶠ δ in 𝓝[≠] 0, c*δ^4 ≤ centeredCubicEnergy (a δ) := by
  classical
  intro coef hBound
  have hNear : ∀ᶠ δ : ℝ in 𝓝 0, δ ∈ s := hs.mem_nhds h₀
  let exponent (j : Fin 4) := Finsupp.single (0 : Fin 2) (3-j.val) + Finsupp.single 1 j.val
  have hGerm δ (hδ : δ ∈ s) φ :=
    periodicDiskGerm_of_periodicTube (hD.mem_nhds hD₀) (hbPer δ hδ) φ
  choose r hReg hEq using
    fun j => scalarDiskCoefficientTraces_of_compactFamily hb 3 (by decide) hK hGerm hbSlice
      (exponent j)
  let L := compactTracePostcompose (K := Angle) Complex.ofRealCLM
  let a (δ : ℝ) (j : Fin 4) := if δ ∈ s then L (r j δ) else 0
  have hr (j : Fin 4) : ContDiffAt ℝ 2 (fun δ => a δ j) 0 := by
    apply (L.contDiff.contDiffAt.comp 0 ((hReg j).contDiffAt hNear)).congr_of_eventuallyEq
    filter_upwards [hNear] with δ hδ
    simp [a, hδ]
  have hActual δ (hδ : δ ∈ s) j (φ : ℝ) :
      a δ j (φ : Angle) = (coef j δ φ : ℂ) := by
    rw [show a δ j = L (r j δ) from ite_eq_left hδ, compactTracePostcompose_apply, hEq j δ hδ φ]
    rfl
  refine ⟨a, hActual, ?_⟩
  have hReal δ (j : Fin 4) (θ : Angle) : conj (a δ j θ) = a δ j θ := by
    by_cases hδ : δ ∈ s
    · obtain ⟨φ,_,rfl⟩ := AddCircle.eq_coe_Ico θ
      rw [hActual δ hδ]
      exact Complex.conj_ofReal _
    · change conj ((if δ ∈ s then L (r j δ) else 0) θ) = _
      simp [a, hδ]
  have hReg' : ContDiffAt ℝ 2 a 0 := contDiffAt_pi.mpr hr
  have hReference j (θ : Angle) : a 0 j θ = a 0 j 0 := by
    obtain ⟨φ,_,rfl⟩ := AddCircle.eq_coe_Ico θ
    rw [hActual 0 h₀, ← AddCircle.coe_zero, hActual 0 h₀]
    simp [coef, hRef]
  apply centeredCubicEnergy_eventually_lower a hReal hReg' hReference n hn C
  intro hFirst
  let eval (j : Fin 4) (θ : Angle) : (Fin 4 → C(Angle, ℂ)) →L[ℝ] ℂ :=
    (ContinuousMap.evalCLM ℝ θ).comp (ContinuousLinearMap.proj j)
  have hEval j (φ : ℝ) : (fun δ => eval j (φ : Angle) (a δ)) =ᶠ[𝓝 0]
      fun δ => Complex.ofRealCLM (coef j δ φ) :=
    hNear.mono (fun δ hδ => hActual δ hδ j φ)
  have hCoefReg j (φ : ℝ) : ContDiffAt ℝ 2 (fun δ => coef j δ φ) 0 := by
    apply ((Complex.reCLM.comp (eval j (φ : Angle))).contDiff.contDiffAt.comp (0 : ℝ) hReg').congr_of_eventuallyEq
    filter_upwards [hEval j φ] with δ hδ
    exact (congrArg Complex.re hδ).symm
  have hFirstEval j (φ : ℝ) :
      Complex.ofReal (deriv (fun δ => coef j δ φ) 0) = (deriv a 0 j) (φ : Angle) := by
    have h := (hEval j φ).deriv_eq
    rw [deriv_continuousTraceApply (eval j (φ : Angle)) (hReg'.differentiableAt (by norm_num)),
      deriv_continuousTraceApply Complex.ofRealCLM ((hCoefReg j φ).differentiableAt (by norm_num))] at h
    exact h.symm
  have hTang (e : Fin 2 →₀ ℕ) (φ : ℝ) :
      deriv (fun δ => (diskTaylor (b δ ∘ transverseSlice φ) 3).coeff e) 0 =
      deriv (fun δ => (diskTaylor (b δ ∘ transverseSlice 0) 3).coeff e) 0 := by
    by_cases hsmall : e.degree ≤ 2
    · apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hNear] with δ hδ
      have h := congrArg (fun p : DiskPolynomial ℝ => p.coeff e) (hLower δ hδ φ)
      rw [← truncate_diskTaylor _ (by decide : 2 ≤ 3),
        ← truncate_diskTaylor _ (by decide : 2 ≤ 3), coeff_truncate, coeff_truncate,
        ite_eq_left hsmall, ite_eq_left hsmall] at h
      exact h
    · by_cases he : e.degree = 3
      · have hsum : e 0 + e 1 = 3 := by rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at he
        let j : Fin 4 := ⟨e 1, by omega⟩
        have heq : e = exponent j := by
          ext i
          fin_cases i
          · change e 0 = exponent j 0
            simp [exponent, j, Finsupp.add_apply]
            omega
          · change e 1 = exponent j 1
            simp [exponent, j, Finsupp.add_apply]
        have hf : Complex.ofReal (deriv (fun δ => coef j δ φ) 0) =
            Complex.ofReal (deriv (fun δ => coef j δ 0) 0) := by
          rw [hFirstEval, hFirstEval, hFirst, AddCircle.coe_zero]
        rw [heq]
        exact Complex.ofReal_injective hf
      · apply Filter.EventuallyEq.deriv_eq
        exact Eventually.of_forall fun δ => by
          have hgt : 3 < e.degree := by omega
          change (diskTaylor (b δ ∘ transverseSlice φ) 3).coeff e =
            (diskTaylor (b δ ∘ transverseSlice 0) 3).coeff e
          rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt
                ((diskTaylor_totalDegree _ _).trans_lt hgt),
              MvPolynomial.coeff_eq_zero_of_totalDegree_lt
                ((diskTaylor_totalDegree _ _).trans_lt hgt)]
  have hSecond j (φ : ℝ) :
      ((1/2 : ℝ) • iteratedDeriv 2 a 0) j (φ : Angle) =
      (iteratedDeriv 2 (fun δ => coef j δ φ) 0 / 2 : ℝ) := by
    have h := Filter.EventuallyEq.iteratedDeriv_eq 2 (hEval j φ)
    rw [secondDeriv_continuousTraceApply (eval j (φ : Angle)) hReg',
      secondDeriv_continuousTraceApply Complex.ofRealCLM (hCoefReg j φ)] at h
    change Complex.ofReal (1/2 : ℝ) * eval j (φ : Angle) (iteratedDeriv 2 a 0) = _
    rw [h]
    change Complex.ofReal (1/2 : ℝ) * Complex.ofReal (iteratedDeriv 2 (fun δ => coef j δ φ) 0) = _
    push_cast
    ring
  have hz j := Vacuum.traceMode_eq_geometricAngularMode n (hSecond j)
  simp_rw [← hz, fourierCoefficientCLM_apply] at hBound
  exact hBound hTang

/-- The same two constants bound the total centered cubic strength for
actual equilibria with QA strength through transverse degree two. -/
theorem outwardPressure_totalCubicBounds_of_normalized_Boozer_family
    {K : Set (Vec3 ℝ)} [CompactSpace K] {s : Set ℝ} {D : Set Transverse} {physical : Set (Vec3 ℝ)}
    (hs : IsOpen s) (h₀ : (0 : ℝ) ∈ s) (hD : IsOpen D) (hD₀ : (0 : Transverse) ∈ D)
    (hPhysical : IsOpen physical)
    {X B : ℝ → Vec3 ℝ → Vec3 ℝ} {p b β : ℝ → Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ → ℝ} {B₀ strength₀ : ℝ → ℝ} {a : ℝ}
    (c t B₂₀ b₃₀ : ℝ) (ha : 0 < a)
    (hB₀pos : ∀ δ ∈ s, 0 < B₀ δ) (hBRef : B₀ 0 = 1) (hbRef : strength₀ 0 = 1)
    (hGPos : 0 < G 0 0)
    (hX : CompactSpatialDerivativeTraces K s 4 X)
    (hb : CompactSpatialDerivativeTraces K s 4 b)
    (hβ : CompactSpatialDerivativeTraces K s 2 β)
    (hK : ∀ φ ∈ Icc (0 : ℝ) (2*Real.pi), transverseSlice φ 0 ∈ K)
    (hXPer : ∀ δ ∈ s, ∀ φ : ℝ,
      (fun z => X δ ((2*Real.pi) • basisPhi + z)) =ᶠ[𝓝 (transverseSlice φ 0)] X δ)
    (hbPer : ∀ δ ∈ s, ∀ u ∈ D,
      Function.Periodic (fun φ => b δ (transverseSlice φ u)) (2*Real.pi))
    (hβPer : ∀ δ ∈ s, ∀ u ∈ D,
      Function.Periodic (fun φ => β δ (transverseSlice φ u)) (2*Real.pi))
    (hChart : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ, ContDiffAt ℝ 4 (X δ) (transverseSlice φ u))
    (hbTube : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ, ContDiffAt ℝ 3 (b δ) (transverseSlice φ u))
    (hβTube : ∀ δ ∈ s, ∀ u ∈ D, ∀ φ, ContDiffAt ℝ 2 (β δ) (transverseSlice φ u))
    (hInv : ∀ δ ∈ s, ∀ φ, (fderiv ℝ (X δ) (transverseSlice φ 0)).IsInvertible)
    (hCurv : ∀ δ ∈ s, ∀ φ, let v := deriv (curveAxisTangent (diskAxisCurve (X δ))) φ; 0 < v ⬝ᵥ v)
    (hB : ∀ δ ∈ s, ∀ φ, ContinuousAt (B δ) (X δ (transverseSlice φ 0)))
    (hStrengthRef : ∀ u ∈ D, ∀ φ : ℝ, b 0 (transverseSlice φ u) = b 0 (transverseSlice 0 u))
    (hQuadraticQA : ∀ δ ∈ s, ∀ φ : ℝ,
      diskTaylor (b δ ∘ transverseSlice φ) 2 = diskTaylor (b δ ∘ transverseSlice 0) 2)
    (hAxisStrength : ∀ δ ∈ s, b δ (transverseSlice 0 0) = strength₀ δ)
    (hAxisNonzero : ∀ δ ∈ s, strength₀ δ ≠ 0)
    (hAxisReg : ContDiffAt ℝ 2 strength₀ 0) (hB₀ : ContDiffAt ℝ 2 B₀ 0)
    (hι₀ : ContDiffAt ℝ 2 (fun δ => ι δ 0) 0) (hG₀ : ContDiffAt ℝ 2 (fun δ => G δ 0) 0)
    (h₂ : ∀ f ∈ ({ι,I,G} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 1 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0) 0)
    (h₄ : ∀ f ∈ ({I,G} : Set (ℝ → ℝ → ℝ)), ContDiffAt ℝ 2
      (fun δ => iteratedDerivWithin 2 (fun q => f δ (B₀ δ*q/2)) (Icc 0 a) 0/2) 0)
    (hι : ∀ δ ∈ s, ContDiffOn ℝ 1 (ι δ) (Icc 0 (B₀ δ*a/2)))
    (hI : ∀ δ ∈ s, ContDiffOn ℝ 2 (I δ) (Icc 0 (B₀ δ*a/2)))
    (hG : ∀ δ ∈ s, ContDiffOn ℝ 2 (G δ) (Icc 0 (B₀ δ*a/2)))
    (hP : ∀ δ ∈ s, ContDiffOn ℝ 2 (P δ) (Icc 0 (B₀ δ*a/2)))
    (hCurrent : iteratedDerivWithin 1 (fun q : ℝ => I 0 (q/2)) (Icc 0 a) 0 = 1/3)
    (hCurrent₄ : iteratedDerivWithin 2 (fun q : ℝ => I 0 (q/2)) (Icc 0 a) 0/2 = 0)
    (hPressure : iteratedDerivWithin 1 (fun q : ℝ => P 0 (q/2)) (Icc 0 a) 0 = -1/7)
    (hReferenceJet : diskTaylor (b 0 ∘ transverseSlice 0) 3 =
      1+C 1*uPoly+(C (B₂₀+c)*uPoly^2+C (B₂₀-c)*vPoly^2)+
        (C b₃₀*uPoly^3+C t*uPoly*vPoly^2))
    (hAxis : diskAxisCurve (X 0) = circleRadial)
    (hRefMap : ∀ u ∈ D, ∀ φ : ℝ, X 0 (transverseSlice φ u) ∈ physical)
    (hRefInv : ∀ u ∈ D, ∀ φ : ℝ, (fderiv ℝ (X 0) (transverseSlice φ u)).IsInvertible)
    (hRefRadius : ∀ x ∈ physical, x 0^2+x 1^2 ≠ 0)
    (hRefPeriod : ∀ u ∈ D, Function.Periodic (fun φ => X 0 (transverseSlice φ u)) (2*Real.pi))
    (hRefB : ContDiffOn ℝ 2 (B 0) physical)
    (hRefBNonzero : ∀ x ∈ physical, B 0 x ≠ 0)
    (hRefSymmetry : ToroidallyEquivariantOn (B 0) physical)
    (hRefMagnitude : ∀ u ∈ D, ∀ φ : ℝ, b 0 (transverseSlice φ u) =
      physicalMagneticStrength (B 0) (X 0 (transverseSlice φ u)))
    (hTube : ∀ δ ∈ s, ∀ u ∈ D, u ≠ 0 → ∀ φ : ℝ, ∃ χ ρ,
      BoozerEquilibriumAt (B δ) (X δ) (p δ) (b δ) (β δ) χ ρ
        (ι δ) (I δ) (G δ) (P δ) (transverseSlice φ u) (B₀ δ) 0)
    (hMean : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      (∫ θ : Angle, (β 0 (transverseSlice 0 (u • poloidalUnitDirection θ)) : ℂ)
        ∂AddCircle.haarAddCircle).re = 0)
    (hTilt : let axis := diskAxisCurve (X 0)
      let frame φ := ![curveAxisNormal axis φ,curveAxisBinormal axis φ,curveAxisTangent axis φ]
      let q := actualDiskJetData (physicalFrameOffsets (X 0) axis frame) 0
      (q.truncateShapeCubic.partial 0 1).coeff 0 = 0) :
    let η φ := deriv (fun δ => diskAxisCurve (X δ) φ) 0
    let F n := Vacuum.geometricAngularMode n (fun φ => circularDisplacementComponents η φ 0)
    let Gdisp n := Vacuum.geometricAngularMode n (fun φ => circularDisplacementComponents η φ 2)
    ∀ m : ℤ, 2 ≤ m.natAbs →
      (∀ n : ℤ, n ∉ Finset.Icc (-|m|) |m| → F n = 0 ∧ Gdisp n = 0) →
      F m ≠ 0 ∨ Gdisp m ≠ 0 →
      let x := (m : ℝ)^2
      let C := max
        ((Complex.normSq (F m)+Complex.normSq (Gdisp m))^2*pressureUnitSquaredCost c x)
        ((Complex.normSq (F m))^2*pressureRadialSquaredCost c x)
      ∃ A : ℝ → Fin 4 → C(Angle, ℂ),
        (∀ δ ∈ s, ∀ j (φ : ℝ), A δ j (φ : Angle) =
          Complex.ofReal (transverseCoefficient (diskTaylor (b δ ∘ transverseSlice φ) 3)
            (3-j.val) j.val)) ∧
        ∀ C' < C, ∀ᶠ δ in 𝓝[≠] 0, C'*δ^4 ≤ centeredCubicEnergy (A δ) := by
  intro η F Gdisp m hm hSupport hNonzero x C
  have hNearD : ∀ᶠ u : Transverse in 𝓝 0, u ∈ D := hD.mem_nhds hD₀
  have hbStatic (φ : ℝ) : diskTaylor (b 0 ∘ transverseSlice φ) 3 =
      diskTaylor (b 0 ∘ transverseSlice 0) 3 :=
    diskTaylor_congr_nearAxis 3 (hNearD.mono (fun u hu => hStrengthRef u hu φ))
  refine centeredCubicEnergy_of_diskFamily hs h₀ hD hD₀ hb hK hbPer
    (fun δ hδ φ => hbTube δ hδ 0 hD₀ φ) hbStatic hQuadraticQA (2*m) (by omega) C ?_
  intro hTangentQA
  have h := outwardPressure_cubicBounds_of_normalized_Boozer_family hs h₀ hD hD₀ hPhysical c t B₂₀ b₃₀ ha
    hB₀pos hBRef hbRef hGPos hX hb hβ hK hXPer hbPer hβPer hChart hbTube hβTube hInv hCurv hB
    hStrengthRef hQuadraticQA hTangentQA hAxisStrength hAxisNonzero hAxisReg hB₀ hι₀ hG₀ h₂ h₄
    hι hI hG hP hCurrent hCurrent₄ hPressure hReferenceJet hAxis hRefMap hRefInv hRefRadius
    hRefPeriod hRefB hRefBNonzero hRefSymmetry hRefMagnitude hTube hMean hTilt m hm hSupport hNonzero
  exact max_le h.1 h.2

end

end GarrenBoozer.Pressure
