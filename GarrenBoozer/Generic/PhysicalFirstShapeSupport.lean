import GarrenBoozer.Generic.PhysicalFirstModes

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial AddCircle
open scoped ComplexConjugate

noncomputable section

private theorem map_leadingEllipse {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c a' b' c' : R) :
    (leadingPlanarEllipse a b c a' b' c').map f =
      leadingPlanarEllipse (f a) (f b) (f c) (f a') (f b') (f c') := by
  apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
    simp [leadingPlanarEllipse,uPoly,vPoly]

theorem circularModalShape_map {K R S : Type*} [Field K] [CommRing R] [CommRing S]
    (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (f : R →+* S) (D : R →+ R) (E : S →+ S)
    (hAngle : ∀ a, f (D a) = E (f a)) (κ τ κInv σ : R) :
    (circularModalShape x y ι D κ τ κInv σ).map f =
      circularModalShape x y (f.comp ι) E (f κ) (f τ) (f κInv) (f σ) := by
  have hMap (p : DiskPolynomial R) :
      MvPolynomial.map f (AddMonoidAlgebra.map D p) =
        AddMonoidAlgebra.map E (MvPolynomial.map f p) := by
    ext1 j
    simpa only [coeff_map,coeff_addMonoidAlgebraMap] using hAngle (p.coeff j)
  simp [circularModalShape,DiskJetData.map_add,map_leadingEllipse,
    circularParticularStep_map f _ ι _ _ _ hMap,hAngle,map_diskCurlRow,map_freeBinormalData,
    map_transverseCoefficient,circularTargets_map]

private abbrev FirstMode := TrivSqZeroExt ℂ ℂ

private def dropFirst : FirstMode →+* FirstMode where
  toFun z := ⟨z.fst,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' z u := TrivSqZeroExt.ext rfl (zero_add _).symm
  map_mul' z u := by
    apply TrivSqZeroExt.ext
    · rfl
    · let p : FirstMode := ⟨z.fst,0⟩
      let r : FirstMode := ⟨u.fst,0⟩
      have hp : p.snd = 0 := rfl
      have hr : r.snd = 0 := rfl
      change (0 : ℂ) = (p*r).snd
      simp [TrivSqZeroExt.snd_mul,hp,hr]

/-- With vanishing curvature and torsion in a nonzero mode, the
reconstructed first-order geometry has no coefficient at that mode.
The modal curvature and torsion inputs are the constant jets. -/
theorem circularFirstShape_zero_of_normalizedModalJet
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular)
    (d : ℂ) (hd : d ≠ 0) (q : DiskJetData FirstMode) (hq : q.VanishesBelow 1)
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3)
    (hTilt : ((q.partial 0 1).coeff 0).fst = 0) :
    let D := linearCoefficientAngle d
    let ι := (TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom
    let P := circularTargets x y ι
    (∀ i, q.toroidal i = AddMonoidAlgebra.map D (q.shape i)) →
    (⟨q,1,1,0,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
      RetainedGeometricJet FirstMode).Compatible →
    ∀ i j, ((q.shape i).coeff j).snd = 0 := by
  intro D ι P hAngle hRows
  let a := ι x.eta*(1 : FirstMode)
  let σ := a*(q.partial 0 1).coeff 0
  have ha : a.snd = 0 := by
    change (ι x.eta*(1 : FirstMode)).snd = 0
    rw [mul_one]
    rfl
  have hσ : σ.fst = 0 := by change a.fst*((q.partial 0 1).coeff 0).fst = 0; rw [hTilt,mul_zero]
  obtain ⟨hLead,hRic⟩ := circularLeading_of_modalJet x y hx ι q D hq hAngle (firstCoefficientAngle_mul d)
    (1 : FirstMode) 0 1 (one_mul 1) hRows
  change D σ+ι x.w*(1+σ^2+a^4)-2*a^2*(ι x.currentTwo-0) = 0 at hRic
  have he := congrArg TrivSqZeroExt.snd hRic
  change (linearCoefficientAngle d σ+ι x.w*(1+σ^2+a^4)-2*a^2*(ι x.currentTwo-0)).snd = 0 at he
  rw [firstRiccatiCoefficient d (ι x.w) (ι x.currentTwo) a 0 σ rfl rfl rfl hσ,ha] at he
  have hz : d*σ.snd = 0 := by simpa using he
  have hs : σ = 0 := TrivSqZeroExt.ext hσ ((mul_eq_zero.mp hz).resolve_left hd)
  change modalShapeCut 1 q = leadingPlanarEllipse a (σ*(1*ι x.eta⁻¹)) (1*ι x.eta⁻¹)
    (D a) (D (σ*(1*ι x.eta⁻¹))) (D (1*ι x.eta⁻¹)) at hLead
  rw [hs] at hLead
  have hShape := (circularShapeAndRows_of_modalJet x y hx ι q D hq hAngle hDegree
    (1 : FirstMode) 0 1 0 (one_mul 1) hLead hRows).1
  have hι : dropFirst.comp ι = ι := by
    apply RingHom.ext
    intro r
    rfl
  have hDA (z : FirstMode) : dropFirst (D z) = D (dropFirst z) := by
    apply TrivSqZeroExt.ext
    · rfl
    · change (0 : ℂ) = d*0
      simp
  have hMap := circularModalShape_map x y ι dropFirst D D hDA (1 : FirstMode) 0 1 0
  rw [hι,map_one,map_zero] at hMap
  have hqMap : q.map dropFirst = q := by
    rw [hShape]
    exact hMap
  intro i j
  have hCoeff := congrArg (fun r : DiskJetData FirstMode => (r.shape i).coeff j) hqMap
  change (MvPolynomial.map dropFirst (q.shape i)).coeff j = _ at hCoeff
  rw [coeff_map] at hCoeff
  exact (congrArg TrivSqZeroExt.snd hCoeff).symm

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

local notation "Angular" => constantBackgroundAmplitudes (2*Real.pi)

/-- A nonzero Fourier mode absent from both axis invariants is absent
from every actual cubic shape coefficient of the same angular jet. -/
theorem circularFirstShape_zero_of_angularProjection
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular)
    (m : ℤ) (hm : m ≠ 0)
    (q : RetainedGeometricJet Angular) (hq : q.data.VanishesBelow 1)
    (hRows : q.Compatible) (hDegree : ∀ i, (q.data.shape i).totalDegree ≤ 3)
    (hAngle : ∀ (i : Fin 3) (j : Fin 2 →₀ ℕ),
      let u := ((q.data.shape i).coeff j).1
      let v := ((q.data.toroidal i).coeff j).1
      v.constant 0 = 0 ∧ fourierCoefficientCLM m v.linear = ((m : ℂ)*Complex.I)*fourierCoefficientCLM m u.linear)
    (hκ₀ : q.curvature.1.constant 0 = 1) (hτ₀ : q.torsion.1.constant 0 = 0)
    (hTilt : ((q.data.partial 0 1).coeff 0).1.constant 0 = 0) :
    let f := firstFourierAmplitudeHom (T := 2*Real.pi) m
    let P := circularTargets x y ((TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom)
    f q.speed = 1 →
    MvPolynomial.map f q.pitch = P.pitch →
    JetEq 2 (MvPolynomial.map f q.jacobian) P.jacobian →
    JetEq 3 (MvPolynomial.map f q.metric) P.metric →
    JetEq 3 (MvPolynomial.map f q.covariantU) P.covariantU →
    JetEq 3 (MvPolynomial.map f q.covariantV) P.covariantV →
    fourierCoefficientCLM m q.curvature.1.linear = 0 →
    fourierCoefficientCLM m q.torsion.1.linear = 0 →
    ∀ i j, fourierCoefficientCLM m ((q.data.shape i).coeff j).1.linear = 0 := by
  intro f P hL hPitch hJ hS hA hC hk ht
  let r := q.data.map f
  obtain ⟨hr,hDeg,hTilt',hAngle',h⟩ := circularModalJet_of_angularProjection x y m q hq
    hRows hDegree hAngle hκ₀ hτ₀ hTilt hL hPitch hJ hS hA hC
  let k := fourierCoefficientCLM m q.curvature.1.linear
  let t := fourierCoefficientCLM m q.torsion.1.linear
  let κ : FirstMode := ⟨1,k⟩
  let τ : FirstMode := ⟨0,t⟩
  have hκ : κ = 1 := TrivSqZeroExt.ext rfl hk
  have hτ : τ = 0 := TrivSqZeroExt.ext rfl ht
  change (⟨r,1,κ,τ,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
    RetainedGeometricJet FirstMode).Compatible at h
  rw [hκ,hτ] at h
  have hZero := circularFirstShape_zero_of_normalizedModalJet x y hx ((m : ℂ)*Complex.I)
    (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero) r hr hDeg hTilt' hAngle' h
  intro i j
  change (f ((q.data.shape i).coeff j)).snd = 0
  simpa only [r,DiskJetData.map,coeff_map] using hZero i j

/-- The generic frequency polynomial bounds the actual spectrum.
The highest axis frequency bounds every retained first-order shape
coefficient and its toroidal derivative. -/
theorem CircularFrequencyChart.exists_highestRetainedSpectrum
    (chart : CircularFrequencyChart) (x : CircularParameters ℝ) (y : CircularCompletion ℝ)
    (hPolynomial : chart.modulus x y 1 ≠ 0)
    (q : DiskJetData (AngularAmplitude (2*Real.pi))) (k t : C(AddCircle (2*Real.pi),ℂ))
    (hk : ∀ φ, conj (k φ) = k φ) (ht : ∀ φ, conj (t φ) = t φ)
    (hMode : ∀ m : ℤ, 2 ≤ m.natAbs → ∀ hm : m ≠ 0,
      CircularFirstModeRows x y m hm (fourierCoefficientCLM m k) (fourierCoefficientCLM m t))
    (hAxis : ∃ m : ℤ, 2 ≤ m.natAbs ∧
      (fourierCoefficientCLM m k ≠ 0 ∨ fourierCoefficientCLM m t ≠ 0))
    (hShape : ∀ m : ℤ, m ≠ 0 → fourierCoefficientCLM m k = 0 → fourierCoefficientCLM m t = 0 →
      ∀ i j, fourierCoefficientCLM m ((q.shape i).coeff j).linear = 0)
    (hAngle : ∀ (m : ℤ) i j, fourierCoefficientCLM m ((q.toroidal i).coeff j).linear =
      ((m : ℂ)*Complex.I)*fourierCoefficientCLM m ((q.shape i).coeff j).linear) :
    ∃ M : ℤ, 2 ≤ M ∧ supportedWithin M k ∧ supportedWithin M t ∧
      (∀ i j, supportedWithin M ((q.shape i).coeff j).linear ∧
        supportedWithin M ((q.toroidal i).coeff j).linear) ∧
      (fourierCoefficientCLM M k ≠ 0 ∨ fourierCoefficientCLM M t ≠ 0) := by
  have hFinite := chart.finite_toroidal_firstSupport x y hPolynomial k t hMode
  obtain ⟨M,hM,hkM,htM,hNonzero⟩ :=
    exists_highest_fourier_frequency_of_finite k t hk ht hFinite hAxis
  refine ⟨M,hM,hkM,htM,?_,hNonzero⟩
  intro i j
  have hQ : supportedWithin M ((q.shape i).coeff j).linear := by
    intro m hm
    have hm₀ : m ≠ 0 := by
      intro he
      subst m
      exact hm (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    exact hShape m hm₀ (hkM m hm) (htM m hm) i j
  exact ⟨hQ,fun m hm => by rw [hAngle,hQ m hm,mul_zero]⟩

end
end GarrenBoozer.Generic
