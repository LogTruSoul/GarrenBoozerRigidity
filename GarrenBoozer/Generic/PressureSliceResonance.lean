import GarrenBoozer.Generic.CircularShapeRecovery
import GarrenBoozer.Generic.LinearCoefficientSpecialization
import GarrenBoozer.Generic.PhysicalFirstModes
import GarrenBoozer.Pressure.FirstModalRawRows
import GarrenBoozer.Pressure.OutwardCircularCompletion
import GarrenBoozer.Pressure.RawLinearResonance

namespace GarrenBoozer.Generic

open NearAxis Pressure MvPolynomial Matrix

noncomputable section

private theorem fieldLineJetEq_of_pitch {R : Type*} [CommRing R] {n : ℕ}
    (q : DiskJetData R) (L κ τ : R) {w w' : DiskPolynomial R} (h : JetEq n w w') (i : Fin 3) :
    JetEq (n+1) (q.fieldLine L κ τ w i) (q.fieldLine L κ τ w' i) := by
  have he (r : DiskPolynomial R) : JetEq (n+1) r r := fun _ _ => rfl
  have hu : VanishesBelow 1 (uPoly : DiskPolynomial R) :=
    vanishesBelow_of_homogeneous (isHomogeneous_X _ _)
  have hv : VanishesBelow 1 (vPoly : DiskPolynomial R) :=
    vanishesBelow_of_homogeneous (isHomogeneous_X _ _)
  have hl := h.mul_right_of_order
    ((hu.mul (vanishesBelow_zero (q.partial 1 i))).sub (hv.mul (vanishesBelow_zero (q.partial 0 i))))
  simpa only [DiskJetData.fieldLine, DiskJetData.fieldLineChange, Pi.add_apply] using
    (he ((![0,0,C L] : ShapeVector R) i)).add ((he (q.toroidalChange L κ τ i)).add hl)

private theorem rawCovariantHom_eq_of_targetJets {R : Type*} [CommRing R] {n m : ℕ}
    (q : DiskJetData R) (L κ τ : R) {w w' U U' : DiskPolynomial R} (i : Fin 2)
    (hPitch : JetEq n w w') (hU : JetEq m U U') (hm : m ≤ n+1) :
    homogeneousComponent m (q.rawCovariant L κ τ w U i) =
      homogeneousComponent m (q.rawCovariant L κ τ w' U' i) := by
  refine JetEq.homogeneous_eq (n := m) ?_ le_rfl
  intro e he
  have hLine := fieldLineJetEq_of_pitch q L κ τ hPitch
  have hr (p : DiskPolynomial R) : JetEq (n+1) p p := fun _ _ => rfl
  have hDot := (((hLine 0).mul (hr (q.partial i 0))).add ((hLine 1).mul (hr (q.partial i 1)))).add
    ((hLine 2).mul (hr (q.partial i 2)))
  simp only [DiskJetData.rawCovariant, dotProduct, Fin.sum_univ_three, coeff_sub,
    hU e he, hDot e (he.trans hm)]

private theorem shapeStepCompatible_of_targetJets
    {R : Type*} [CommRing R] {n : ℕ}
    (q : DiskJetData R) (s : HomogeneousShapeStep R (n+1))
    (D : DiskPolynomial R → DiskPolynomial R) (L κ τ : R)
    (P P' : CircularTargets R)
    (hPitch : JetEq n P.pitch P'.pitch) (hA : JetEq n P.covariantU P'.covariantU)
    (hC : JetEq n P.covariantV P'.covariantV) (hS : JetEq (n+1) P.metric P'.metric)
    (hJ : JetEq n P.jacobian P'.jacobian)
    (h : s.Compatible q D L κ τ P.pitch P.covariantU P.covariantV P.metric P.jacobian) :
    s.Compatible q D L κ τ P'.pitch P'.covariantU P'.covariantV P'.metric P'.jacobian := by
  let p := s.apply q D
  have hLine := fieldLineJetEq_of_pitch p L κ τ hPitch
  have hCov (i : Fin 2) (U U' : DiskPolynomial R) (hU : JetEq n U U') :=
    rawCovariantHom_eq_of_targetJets p L κ τ i hPitch hU (Nat.le_succ n)
  have hMet : homogeneousComponent (n+1) (p.rawMetric L κ τ P.pitch P.metric) =
      homogeneousComponent (n+1) (p.rawMetric L κ τ P'.pitch P'.metric) := by
    refine JetEq.homogeneous_eq (n := n+1) ?_ le_rfl
    intro m hm
    have hDot := (((hLine 0).mul (hLine 0)).add ((hLine 1).mul (hLine 1))).add ((hLine 2).mul (hLine 2))
    simp only [DiskJetData.rawMetric, dotProduct, Fin.sum_univ_three, coeff_sub, hS m hm, hDot m hm]
  have hJac : homogeneousComponent n (p.rawJacobian L κ τ P.jacobian) =
      homogeneousComponent n (p.rawJacobian L κ τ P'.jacobian) := by
    simp only [DiskJetData.rawJacobian, map_sub, hJ.homogeneous_eq le_rfl]
  exact ⟨(hCov 0 _ _ hA).symm.trans h.1, (hCov 1 _ _ hC).symm.trans h.2.1,
    hMet.symm.trans h.2.2.1, hJac.symm.trans h.2.2.2⟩

private theorem pressureModalPitch_jetOne (c : ℂ) :
    JetEq 1 (C (AmplitudeTwo.scalar (1/3))) (circularPressureModalPitch c) := by
  let W : DiskPolynomial SecondShapeJet := C (AmplitudeTwo.scalar (1/3))
  let Z : DiskPolynomial SecondShapeJet :=
    C (AmplitudeTwo.scalar (-(5292*c^2+8127*c+5513)/2646))*(uPoly^2+vPoly^2)
  change JetEq 1 W (W+Z)
  have hu : (uPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
  have hz : VanishesBelow 2 Z := vanishesBelow_of_homogeneous (((hu.pow 2).add (hv.pow 2)).C_mul _)
  intro m hm
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hz m (by omega),add_zero]

private theorem pressureQuadraticStep_pureU_zero (c d k k₂ σ σ₂ : ℂ) :
    (circularPressureSecondParticularQuadraticStep c d k k₂ σ σ₂).binormal.coeff
      (Finsupp.single 0 2) = 0 := by
  change (C (0 : SecondShapeJet)*uPoly^2+C _*uPoly*vPoly+C _*vPoly^2 :
    DiskPolynomial SecondShapeJet).coeff (Finsupp.single 0 2) = 0
  rw [map_zero,zero_mul,zero_add,AddMonoidAlgebra.coeff_add]
  have hUV : Finsupp.single (0 : Fin 2) 1+Finsupp.single 1 1 ≠ Finsupp.single 0 2 := by
    intro h
    have he := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simp [Finsupp.add_apply] at he
  have hV : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := by
    intro h
    have he := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simp at he
  have he (a : SecondShapeJet) : C a*uPoly*vPoly = monomial
      (Finsupp.single 0 1+Finsupp.single 1 1) a := by
    rw [uPoly,vPoly,C_mul_X_eq_monomial,
      show (X 1 : DiskPolynomial SecondShapeJet) = monomial (Finsupp.single 1 1) 1 from rfl,
      monomial_mul_monomial,mul_one]
  rw [he, vPoly,C_mul_X_pow_eq_monomial]
  simp [coeff_monomial, hUV, hV]

/-- The particular degree-two pressure shape is the degree-two step of
the ten-parameter recurrence on the outward-pressure slice. -/
theorem outwardPressure_particularQuadraticStep_eq (c t : ℝ) (d k k₂ σ σ₂ : ℂ) :
    let x := outwardPressureParameters c t
    let ι := AmplitudeTwo.scalar.comp Complex.ofRealHom
    let a := circularModalEllipseFactor k k₂
    let κ := circularModalCurvature k k₂
    let τ := circularModalTorsion d k σ σ₂
    circularParticularStep 1 ι (circularPressureSecondLeadingShape d k k₂ σ σ₂)
      (diskAmplitudeAngle d) κ τ a κ (circularTargets x (solveCircularCompletion x) ι) =
        circularPressureSecondAmplitudeShape c d k k₂ σ σ₂ := by
  intro x ι a κ τ
  let q := circularPressureSecondLeadingShape d k k₂ σ σ₂
  let s := circularPressureSecondParticularQuadraticStep c d k k₂ σ σ₂
  let P := circularTargets x (solveCircularCompletion x) ι
  let W : DiskPolynomial SecondShapeJet := C (AmplitudeTwo.scalar (1/3))
  let S : DiskPolynomial SecondShapeJet := 1-2*uPoly+
    C (AmplitudeTwo.scalar (-247/126-2*(c : ℂ)))*uPoly^2+
    C (AmplitudeTwo.scalar (-625/126+2*(c : ℂ)))*vPoly^2
  let M : CircularTargets SecondShapeJet :=
    ⟨W,S,circularPressureModalJacobian c,circularPressureModalCovariantU c,circularPressureModalCovariantV c⟩
  have hOld : s.Compatible q (diskAmplitudeAngle d) 1 κ τ M.pitch M.covariantU M.covariantV
      M.metric M.jacobian := circularPressureSecondParticularQuadraticStep_compatible c d k k₂ σ σ₂
  obtain ⟨hW,hJ,hS,hA,hC⟩ := outwardPressureTargets_match_modal c t
  rw [outwardPressureCompletion_eq_solve] at hW hJ hS hA hC
  have hW₀ : JetEq 1 M.pitch P.pitch := by
    rw [show P.pitch = circularPressureModalPitch c from hW]
    exact pressureModalPitch_jetOne c
  have hS₀ : JetEq 2 M.metric P.metric := by
    let b := (7056*(c : ℂ)^2+61992*(c : ℂ)-1764*(t : ℂ)+54373)/5292
    let Z : DiskPolynomial SecondShapeJet := C (AmplitudeTwo.scalar (67/6+6*(c : ℂ)-2*b))*uPoly^3+
      C (AmplitudeTwo.scalar (91/6-6*(c : ℂ)-2*(t : ℂ)))*uPoly*vPoly^2
    have hz : VanishesBelow 3 Z := by
      have hu : (uPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
      have hv : (vPoly : DiskPolynomial SecondShapeJet).IsHomogeneous 1 := isHomogeneous_X _ _
      exact vanishesBelow_of_homogeneous (((hu.pow 3).C_mul _).add ((hu.C_mul _).mul (hv.pow 2)))
    have hMetric : circularPressureModalMetric c t = S+Z := by
      change S+_+_ = S+(_+_)
      rw [add_assoc]
    intro m hm
    have h := hS m (by omega)
    change (P.metric).coeff m = (circularPressureModalMetric c t).coeff m at h
    rw [hMetric,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hz m (by omega),add_zero] at h
    exact h.symm
  have hRows := shapeStepCompatible_of_targetJets q s (diskAmplitudeAngle d) 1 κ τ M P hW₀
    (fun i hi => (hA i (by omega)).symm) (fun i hi => (hC i (by omega)).symm)
    hS₀ (fun i hi => (hJ i (by omega)).symm) hOld
  let b : SecondShapeJet := ⟨0,σ,σ₂+k*σ⟩
  have hEq : q = leadingPlanarEllipse a b κ (AmplitudeTwo.angle d a) (AmplitudeTwo.angle d b)
      (AmplitudeTwo.angle d κ) := rfl
  have hq : q.VanishesBelow 1 := by
    rw [hEq]
    exact leadingPlanarEllipse_order a b κ (AmplitudeTwo.angle d a) (AmplitudeTwo.angle d b)
      (AmplitudeTwo.angle d κ)
  have hu : (q.partial 0 0).coeff 0 = a := by
    rw [hEq]
    simp [leadingPlanarEllipse, DiskJetData.partial, uPoly, pderiv_X]
  have hv : (q.partial 1 0).coeff 0 = 0 := by
    rw [hEq]
    simp [leadingPlanarEllipse, DiskJetData.partial, uPoly, pderiv_X]
  have hκ : κ*a = 1 := circularModalCurvature_mul_ellipseFactor k k₂
  have hStep := circularParticularStep_addFree_of_compatible 0 ι q s (diskAmplitudeAngle d)
    (AmplitudeTwo.angle d) (fun _ hp => diskAmplitudeAngle_homogeneous d hp) (diskAmplitudeAngle_add d)
    (fun r => diskAmplitudeAngle_C_mul_u_pow d r 2) a κ τ a κ P hq hu hv hκ
    (by rw [mul_comm]; exact hκ) hRows
  dsimp only [] at hStep
  rw [show s.binormal.coeff (Finsupp.single 0 (0+2)) = 0 from
    pressureQuadraticStep_pureU_zero c d k k₂ σ σ₂] at hStep
  have hZero : AmplitudeTwo.angle d (0 : SecondShapeJet) = 0 := by
    apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle]
  rw [hZero, circularPressureSecondParticularQuadraticStep_apply] at hStep
  have hFree (r : DiskJetData SecondShapeJet) : r+freeBinormalData 0 0 0 = r := by
    apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
      simp [freeBinormalData]
  rw [hFree] at hStep
  exact hStep.symm

private theorem homogeneousLinear_evalCoefficients {R : Type*} [CommRing R]
    (p : DiskPolynomial R) (hp : p.IsHomogeneous 1) :
    eval (![1,0] : Fin 2 → R) p = transverseCoefficient p 1 0 ∧
      eval (![0,1] : Fin 2 → R) p = transverseCoefficient p 0 1 := by
  have hd (i : Fin 2) : (pderiv i p).coeff 0 = p.coeff (Finsupp.single i 1) := by
    simp [coeff_pderiv]
  have hf := (homogeneousComponent_isHomogeneous 1 p).sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, one_nsmul, ← homogeneousComponent_pderiv,
    homogeneousComponent_zero, hd] at hf
  rw [homogeneousComponent_eq_self hp] at hf
  constructor
  all_goals
    conv_lhs => rw [← hf]
    simp only [map_add,map_mul,eval_X,eval_C,cons_val_zero,cons_val_one,zero_mul,one_mul,zero_add,
      add_zero,transverseCoefficient,Finsupp.single_zero]

private theorem homogeneousQuadratic_evalCoefficients {R : Type*} [CommRing R]
    (p : DiskPolynomial R) (hp : p.IsHomogeneous 2) :
    eval (![1,0] : Fin 2 → R) p = transverseCoefficient p 2 0 ∧
    eval (![0,1] : Fin 2 → R) p = transverseCoefficient p 0 2 ∧
    eval (![1,1] : Fin 2 → R) p - eval (![1,0] : Fin 2 → R) p -
      eval (![0,1] : Fin 2 → R) p = transverseCoefficient p 1 1 := by
  classical
  let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let e₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1+Finsupp.single 1 1
  let e₂ : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let E : Finset (Fin 2 →₀ ℕ) := {e₀,e₁,e₂}
  have hSub : p.support ⊆ E := by
    intro e he
    have hd : e.degree = 2 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp he)
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_two] at hd
    have hCases : (e 0 = 2 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 2) := by omega
    rcases hCases with ⟨h₀,h₁⟩|⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · have h : e = e₀ := by ext i; fin_cases i <;> simp [e₀,h₀,h₁]
      simp [E,h]
    · have h : e = e₁ := by ext i; fin_cases i <;> simp [e₁,Finsupp.add_apply,h₀,h₁]
      simp [E,h]
    · have h : e = e₂ := by ext i; fin_cases i <;> simp [e₂,h₀,h₁]
      simp [E,h]
  have hn (e : Fin 2 →₀ ℕ) (he : e ∉ p.support) : monomial e (p.coeff e) = 0 := by
    have h : p.coeff e = 0 := by
      by_contra hn
      exact he (mem_support_iff.mpr hn)
    rw [h,monomial_zero]
  have e01 : e₀ ≠ e₁ := by
    intro h
    have h' := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simp [e₀,e₁,Finsupp.add_apply] at h'
  have e02 : e₀ ≠ e₂ := by
    intro h
    have h' := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simp [e₀,e₂] at h'
  have e12 : e₁ ≠ e₂ := by
    intro h
    have h' := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simp [e₁,e₂,Finsupp.add_apply] at h'
  have hPoly : p = monomial e₀ (p.coeff e₀)+monomial e₁ (p.coeff e₁)+monomial e₂ (p.coeff e₂) := by
    calc
      p = ∑ e ∈ p.support, monomial e (p.coeff e) := p.as_sum
      _ = ∑ e ∈ E, monomial e (p.coeff e) := Finset.sum_subset hSub (fun e _ he => hn e he)
      _ = _ := by simp [E,e01,e02,e12,add_assoc]
  have he (a b : R) : eval (![a,b] : Fin 2 → R) p =
      p.coeff e₀*a^2+p.coeff e₁*a*b+p.coeff e₂*b^2 := by
    conv_lhs => rw [hPoly]
    have hM (i j : ℕ) (c : R) : monomial (Finsupp.single 0 i+Finsupp.single 1 j) c =
        C c*uPoly^i*vPoly^j := by
      rw [uPoly,vPoly,C_mul_X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,mul_one]
    rw [show e₀ = Finsupp.single 0 2+Finsupp.single 1 0 by simp [e₀],
      show e₂ = Finsupp.single 0 0+Finsupp.single 1 2 by simp [e₂]]
    simp only [e₁,hM,map_add,map_mul,map_pow,eval_C,uPoly,vPoly,eval_X,cons_val_zero,cons_val_one,
      pow_zero,pow_one,mul_one]
  refine ⟨?_,?_,?_⟩
  · simpa [e₀,transverseCoefficient] using he 1 0
  · simpa [e₂,transverseCoefficient] using he 0 1
  · rw [he 1 1,he 1 0,he 0 1]
    simp only [one_pow,zero_pow (by decide : 2 ≠ 0),mul_one,mul_zero,zero_add,add_zero]
    change p.coeff e₀+p.coeff e₁+p.coeff e₂-p.coeff e₀-p.coeff e₂ = p.coeff e₁
    ring

/-- The mixed curl prescribes the same pure-u binormal term in the
common evaluator and in the explicit pressure recurrence. Consequently
both cubic steps start on the identical solved quadratic shape. -/
theorem outwardPressure_quadraticClosureBase_eq (c t : ℝ) (d k k₂ σ σ₂ : ℂ) :
    let x := outwardPressureParameters c t
    let ι := AmplitudeTwo.scalar.comp Complex.ofRealHom
    let a := circularModalEllipseFactor k k₂
    let κ := circularModalCurvature k k₂
    let τ := circularModalTorsion d k σ σ₂
    let P := circularTargets x (solveCircularCompletion x) ι
    let q := circularParticularStep 1 ι (circularPressureSecondLeadingShape d k k₂ σ σ₂)
      (diskAmplitudeAngle d) κ τ a κ P
    let F := q.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV
    let h := transverseCoefficient F 0 1*(a*ι ((2*x.w)⁻¹))
    q+freeBinormalData 0 h (AmplitudeTwo.angle d h) =
      circularPressureSecondSolvedQuadraticShape c d k k₂ σ σ₂ := by
  intro x ι a κ τ P q F h
  let q' := circularPressureSecondAmplitudeShape c d k k₂ σ σ₂
  let F' := circularPressureSecondParticularQuadraticCurl c d k k₂ σ σ₂
  let h' := circularPressureSecondAmplitudeBinormal c d k k₂ σ σ₂
  let W : DiskPolynomial SecondShapeJet := C (AmplitudeTwo.scalar (1/3))
  have hQ : q = q' := outwardPressure_particularQuadraticStep_eq c t d k k₂ σ σ₂
  obtain ⟨hW,_,_,hA,hC⟩ := outwardPressureTargets_match_modal c t
  rw [outwardPressureCompletion_eq_solve] at hW hA hC
  have hPitch : JetEq 1 W P.pitch := by
    rw [show P.pitch = circularPressureModalPitch c from hW]
    exact pressureModalPitch_jetOne c
  have hCovU : JetEq 2 (circularPressureModalCovariantU c) P.covariantU :=
    fun e he => (hA e (by omega)).symm
  have hCovV : JetEq 2 (circularPressureModalCovariantV c) P.covariantV :=
    fun e he => (hC e (by omega)).symm
  have hF : F = F' := by
    change q.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV =
      q'.curlRow 2 1 κ τ W (circularPressureModalCovariantU c) (circularPressureModalCovariantV c)
    rw [hQ]
    unfold DiskJetData.curlRow
    rw [rawCovariantHom_eq_of_targetJets q' 1 κ τ 0 hPitch hCovU le_rfl,
      rawCovariantHom_eq_of_targetJets q' 1 κ τ 1 hPitch hCovV le_rfl]
  have hFOrder : F'.IsHomogeneous 1 := by
    change (q'.curlRow 2 1 κ τ W (circularPressureModalCovariantU c)
      (circularPressureModalCovariantV c)).IsHomogeneous 1
    simp only [DiskJetData.curlRow,transverseCurl,← homogeneousComponent_pderiv,← map_sub]
    apply homogeneousComponent_isHomogeneous
  have hBin := circularPressureSecondAmplitudeBinormal_eq c d k k₂ σ σ₂
  change eval (![0,1] : Fin 2 → SecondShapeJet) F' = AmplitudeTwo.scalar (2/3)*κ*h' at hBin
  rw [(homogeneousLinear_evalCoefficients F' hFOrder).2] at hBin
  have hInv : ι ((2*x.w)⁻¹) = AmplitudeTwo.scalar (3/2) := by
    change AmplitudeTwo.scalar (((2*x.w)⁻¹ : ℝ) : ℂ) = _
    norm_num [x,outwardPressureParameters,CircularParameters.w]
  have hκ : κ*a = 1 := circularModalCurvature_mul_ellipseFactor k k₂
  have hScalar : AmplitudeTwo.scalar (2/3 : ℂ)*AmplitudeTwo.scalar (3/2 : ℂ) = 1 := by
    rw [← map_mul]
    norm_num
  have hFree : h = h' := by
    change transverseCoefficient F 0 1*(a*ι ((2*x.w)⁻¹)) = h'
    rw [hF,hBin,hInv]
    calc
      _ = (AmplitudeTwo.scalar (2/3)*AmplitudeTwo.scalar (3/2))*(κ*a)*h' := by ring
      _ = h' := by rw [hScalar,hκ,mul_one,one_mul]
  rw [hQ,hFree]
  rfl

/-- Project the common quadratic shape to the actual first-mode ring.
The angular derivative, leading ellipse, and all normalized scalar
targets are transported by the same coefficient projection. -/
theorem outwardPressure_firstModeParticularQuadraticStep_eq (c t : ℝ) (d k σ : ℂ) :
    let x := outwardPressureParameters c t
    let ι := (TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom
    let D := linearCoefficientAngle d
    let a := firstModalEllipseFactor k
    let κ := firstModalCurvature k
    let τ := firstModalTorsion (-d*σ/2)
    let b : FirstModalJet := ⟨0,σ⟩
    circularParticularStep 1 ι (leadingPlanarEllipse a b κ (D a) (D b) (D κ))
      (AddMonoidAlgebra.map D) κ τ a κ (circularTargets x (solveCircularCompletion x) ι) =
        (circularPressureSecondAmplitudeShape c d k 0 σ 0).map firstModalProject := by
  intro x ι D a κ τ b
  let ι₂ := AmplitudeTwo.scalar.comp Complex.ofRealHom
  let q := circularPressureSecondLeadingShape d k 0 σ 0
  have hAngle (p : DiskPolynomial SecondShapeJet) :
      MvPolynomial.map firstModalProject (diskAmplitudeAngle d p) =
        AddMonoidAlgebra.map D (MvPolynomial.map firstModalProject p) := by
    ext1 e
    simp only [MvPolynomial.coeff_map, coeff_diskAmplitudeAngle, coeff_addMonoidAlgebraMap]
    rfl
  have hLeading : q.map firstModalProject = leadingPlanarEllipse a b κ (D a) (D b) (D κ) := by
    have hProj (p : SecondShapeJet) : firstModalProject p = (⟨p.constant,p.linear⟩ : FirstModalJet) := rfl
    have hA : D (⟨1,-k⟩ : FirstModalJet) = (⟨0,-(d*k)⟩ : FirstModalJet) := by
      apply TrivSqZeroExt.ext
      · rfl
      · change d*(-k) = -(d*k)
        rw [mul_neg]
    apply congrArg₂ DiskJetData.mk <;> funext j <;> fin_cases j <;>
      simp [q, circularPressureSecondLeadingShape, hProj, a, b, κ,
        circularModalEllipseFactor, circularModalCurvature, firstModalEllipseFactor, firstModalCurvature,
        AmplitudeTwo.angle, uPoly, vPoly] <;>
      first
      | rfl
      | exact congrArg (C : FirstModalJet →+* DiskPolynomial FirstModalJet) hA.symm
  have hScalar : firstModalProject.comp ι₂ = ι := by ext r : 1; rfl
  have hP : (circularTargets x (solveCircularCompletion x) ι₂).map firstModalProject =
      circularTargets x (solveCircularCompletion x) ι := by
    rw [circularTargets_map,hScalar]
  have hStep := congrArg (DiskJetData.map firstModalProject)
    (outwardPressure_particularQuadraticStep_eq c t d k 0 σ 0)
  rw [circularParticularStep_map firstModalProject 1 ι₂ q (diskAmplitudeAngle d)
    (AddMonoidAlgebra.map D) hAngle, hScalar, hLeading, hP] at hStep
  exact hStep

/-- The auxiliary second-amplitude variables used to compare the cubic
particular shapes can satisfy the one quadratic transverse closure row.
This assertion is independent of the two cubic closure rows. -/
theorem outwardPressure_auxiliaryQuadraticClosure (c x : ℝ) (hx : 4 ≤ x)
    (hRoot : resonanceQuartic c x = 0) (d k σ : ℂ) (hd : d ≠ 0) :
    ∃ σ₂ : ℂ, circularPressureSecondAmplitudeRow c d k 0 σ σ₂ = 0 := by
  let B := 2*(84*(c : ℂ)+43)/7
  let f := circularPressureQuadraticForcingFirstRow c d k σ
  let τ₂ := -f/B
  let σ₂ := -(τ₂+d*k*σ+(σ^2+4*k^2)/6)/d
  have hB : B ≠ 0 := by
    dsimp only [B]
    exact_mod_cast pressure_torsion_coefficient_ne_zero c x hx hRoot
  have hRic : d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0 := by
    dsimp only [σ₂]
    rw [show d*(-(τ₂+d*k*σ+(σ^2+4*k^2)/6)/d) =
      -(τ₂+d*k*σ+(σ^2+4*k^2)/6) by rw [← mul_div_assoc, mul_comm d, mul_div_cancel_right₀ _ hd]]
    ring
  refine ⟨σ₂,?_⟩
  rw [circularPressureSecondAmplitudeRow_eq c d k 0 σ σ₂ τ₂ hRic,mul_zero,zero_add]
  change B*(-f/B)+f = 0
  rw [← mul_div_assoc,mul_comm B,mul_div_cancel_right₀ _ hB,neg_add_cancel]

private theorem pressureCubicStep_pureU_zero (c t d k k₂ σ σ₂ : ℂ) :
    (circularPressureSecondParticularCubicStep c t d k k₂ σ σ₂).binormal.coeff
      (Finsupp.single 0 3) = 0 := by
  change (C (0 : SecondShapeJet)*uPoly^3+C _*uPoly^2*vPoly+C _*uPoly*vPoly^2+C _*vPoly^3 :
    DiskPolynomial SecondShapeJet).coeff (Finsupp.single 0 3) = 0
  have hm (i j : ℕ) (a : SecondShapeJet) :
      C a*uPoly^i*vPoly^j = monomial (Finsupp.single 0 i+Finsupp.single 1 j) a := by
    rw [uPoly,vPoly,C_mul_X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,mul_one]
  have he (i j : ℕ) (hj : j ≠ 0) :
      Finsupp.single (0 : Fin 2) i+Finsupp.single 1 j ≠ Finsupp.single 0 3 := by
    intro h
    apply hj
    have ha := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simpa [Finsupp.add_apply] using ha
  have hV : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 0 3 := by
    simpa only [Finsupp.single_zero,zero_add] using he 0 3 (by decide)
  have h21 (a : SecondShapeJet) : C a*uPoly^2*vPoly =
      monomial (Finsupp.single 0 2+Finsupp.single 1 1) a := by
    simpa only [pow_one] using hm 2 1 a
  have h12 (a : SecondShapeJet) : C a*uPoly*vPoly^2 =
      monomial (Finsupp.single 0 1+Finsupp.single 1 2) a := by
    simpa only [pow_one] using hm 1 2 a
  rw [map_zero,zero_mul,zero_add,h21,h12,vPoly,C_mul_X_pow_eq_monomial]
  simp [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_monomial,
    he 2 1 (by decide),he 1 2 (by decide),hV]

/-- After the two amplitude coefficients of the quadratic transverse
closure vanish, the explicit cubic particular shape of the pressure
branch is exactly the common evaluator's degree-three shape. -/
theorem outwardPressure_particularCubicStep_eq (c t : ℝ) (d k k₂ σ σ₂ : ℂ)
    (hE₁ : -(252*(c : ℂ)*d*σ+168*(c : ℂ)*k-126*d^2*k+129*d*σ+158*k)/21 = 0)
    (hE₂ : circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0) :
    let x := outwardPressureParameters c t
    let ι := AmplitudeTwo.scalar.comp Complex.ofRealHom
    let a := circularModalEllipseFactor k k₂
    let κ := circularModalCurvature k k₂
    let τ := circularModalTorsion d k σ σ₂
    let P := circularTargets x (solveCircularCompletion x) ι
    let q₂ := circularParticularStep 1 ι (circularPressureSecondLeadingShape d k k₂ σ σ₂)
      (diskAmplitudeAngle d) κ τ a κ P
    let F := q₂.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV
    let h := transverseCoefficient F 0 1*(a*ι ((2*x.w)⁻¹))
    circularParticularStep 2 ι (q₂+freeBinormalData 0 h (AmplitudeTwo.angle d h))
      (diskAmplitudeAngle d) κ τ a κ P =
        circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ := by
  intro x ι a κ τ P q₂ F h
  let q := circularPressureSecondSolvedQuadraticShape c d k k₂ σ σ₂
  let e := circularPressureSecondLeadingShape d k k₂ σ σ₂
  let s := circularPressureSecondParticularCubicStep c t d k k₂ σ σ₂
  let M : CircularTargets SecondShapeJet :=
    ⟨circularPressureModalPitch c,circularPressureModalMetric c t,circularPressureModalJacobian c,
      circularPressureModalCovariantU c,circularPressureModalCovariantV c⟩
  have hQ : q₂+freeBinormalData 0 h (AmplitudeTwo.angle d h) = q :=
    outwardPressure_quadraticClosureBase_eq c t d k k₂ σ σ₂
  have hOld : s.Compatible q (diskAmplitudeAngle d) 1 κ τ M.pitch M.covariantU M.covariantV
      M.metric M.jacobian := circularPressureSecondParticularCubicStep_compatible c t d k k₂ σ σ₂ hE₁ hE₂
  obtain ⟨hW,hJ,hS,hA,hC⟩ := outwardPressureTargets_match_modal c t
  rw [outwardPressureCompletion_eq_solve] at hW hJ hS hA hC
  have hPitch : JetEq 2 M.pitch P.pitch := by
    rw [show P.pitch = M.pitch from hW]
    exact fun _ _ => rfl
  have hRows := shapeStepCompatible_of_targetJets q s (diskAmplitudeAngle d) 1 κ τ M P hPitch
    (fun i hi => (hA i (by omega)).symm) (fun i hi => (hC i (by omega)).symm)
    (fun i hi => (hS i hi).symm) (fun i hi => (hJ i hi).symm) hOld
  let b : SecondShapeJet := ⟨0,σ,σ₂+k*σ⟩
  have hE : e = leadingPlanarEllipse a b κ (AmplitudeTwo.angle d a) (AmplitudeTwo.angle d b)
    (AmplitudeTwo.angle d κ) := rfl
  obtain ⟨r,hr,hR⟩ := (circularPressureSecondParticularQuadraticStep c d k k₂ σ σ₂).exists_higher
    e (diskAmplitudeAngle d) (fun _ hp => diskAmplitudeAngle_homogeneous d hp)
  rw [circularPressureSecondParticularQuadraticStep_apply] at hR
  let h' := circularPressureSecondAmplitudeBinormal c d k k₂ σ σ₂
  let g := freeBinormalData 0 h' (AmplitudeTwo.angle d h')
  have hG : g.VanishesBelow 2 := freeBinormalData_order 0 h' _
  have hRest : q = e+(r+g) := by
    change circularPressureSecondAmplitudeShape c d k k₂ σ σ₂+g = _
    rw [hR,DiskJetData.add_assoc]
  have he : e.VanishesBelow 1 := by
    rw [hE]
    exact leadingPlanarEllipse_order a b κ (AmplitudeTwo.angle d a) (AmplitudeTwo.angle d b)
      (AmplitudeTwo.angle d κ)
  have hq : q.VanishesBelow 1 := by rw [hRest]; exact he.add ((hr.add hG).mono (by decide))
  have hu : (q.partial 0 0).coeff 0 = a := by
    rw [hRest,DiskJetData.partial_axis_add (hr.add hG),hE]
    simp [leadingPlanarEllipse, DiskJetData.partial, uPoly, pderiv_X]
  have hv : (q.partial 1 0).coeff 0 = 0 := by
    rw [hRest,DiskJetData.partial_axis_add (hr.add hG),hE]
    simp [leadingPlanarEllipse, DiskJetData.partial, uPoly, pderiv_X]
  have hκ : κ*a = 1 := circularModalCurvature_mul_ellipseFactor k k₂
  have hStep := circularParticularStep_addFree_of_compatible 1 ι q s (diskAmplitudeAngle d)
    (AmplitudeTwo.angle d) (fun _ hp => diskAmplitudeAngle_homogeneous d hp) (diskAmplitudeAngle_add d)
    (fun b => diskAmplitudeAngle_C_mul_u_pow d b 3) a κ τ a κ P hq hu hv hκ
    (by rw [mul_comm]; exact hκ) hRows
  dsimp only [] at hStep
  rw [show s.binormal.coeff (Finsupp.single 0 (1+2)) = 0 from
    pressureCubicStep_pureU_zero c t d k k₂ σ σ₂] at hStep
  have hZero : AmplitudeTwo.angle d (0 : SecondShapeJet) = 0 := by
    apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle]
  rw [hZero,circularPressureSecondParticularCubicStep_apply] at hStep
  have hFree (r : DiskJetData SecondShapeJet) : r+freeBinormalData 1 0 0 = r := by
    apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;> simp [freeBinormalData]
  rw [hFree] at hStep
  rw [hQ]
  exact hStep.symm

/-- The first-amplitude coefficients of the common circular recurrence
agree with the explicit pressure rows. The auxiliary second amplitude
only makes the cubic particular step available for this comparison. -/
theorem outwardPressure_compatibilityRows_linear_eq (c t : ℝ) (d k k₂ σ σ₂ : ℂ)
    (hE₁ : -(252*(c : ℂ)*d*σ+168*(c : ℂ)*k-126*d^2*k+129*d*σ+158*k)/21 = 0)
    (hE₂ : circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0) (j : Fin 3) :
    let x := outwardPressureParameters c t
    let ι := AmplitudeTwo.scalar.comp Complex.ofRealHom
    let D := AmplitudeTwo.angle d
    let κ := circularModalCurvature k k₂
    let τ := circularModalTorsion d k σ σ₂
    let a := circularModalEllipseFactor k k₂
    (circularCompatibilityRows x (solveCircularCompletion x) ι D (diskAmplitudeAngle d)
      κ τ a ⟨0,σ,σ₂⟩ j).linear =
        circularPressureSecondLinearModalRows c t d k σ j := by
  intro x ι D κ τ a
  let P := circularTargets x (solveCircularCompletion x) ι
  let b : SecondShapeJet := ⟨0,σ,σ₂+k*σ⟩
  let b₀ := 2*b*ι x.w-D κ
  let W : DiskPolynomial SecondShapeJet := C (AmplitudeTwo.scalar (1/3))
  let q₁ := circularPressureSecondLeadingShape d k k₂ σ σ₂
  let q₂ := circularParticularStep 1 ι q₁ (diskAmplitudeAngle d) κ τ a κ P
  let F₂ := q₂.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV
  let h₂ := transverseCoefficient F₂ 0 1*(a*ι ((2*x.w)⁻¹))
  let q₃ := circularParticularStep 2 ι (q₂+freeBinormalData 0 h₂ (D h₂))
    (diskAmplitudeAngle d) κ τ a κ P
  let F₃ := q₃.curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV
  let h₃ := transverseCoefficient F₃ 1 1*(a*ι ((6*x.w)⁻¹))
  have hEta : ι x.eta = 1 := by change ι 1 = 1; exact map_one _
  have hEtaInv : ι x.eta⁻¹ = 1 := by change ι ((1 : ℝ)⁻¹) = 1; rw [inv_one,map_one]
  have hb : (⟨0,σ,σ₂⟩ : SecondShapeJet)*κ = b := by
    apply AmplitudeTwo.ext <;> simp [κ,b,circularModalCurvature]
    ring
  have hRec : circularCompatibilityRows x (solveCircularCompletion x) ι D (diskAmplitudeAngle d)
      κ τ a ⟨0,σ,σ₂⟩ j =
      ![transverseCoefficient F₂ 1 0+2*(κ*D h₂+b₀*h₂),
        transverseCoefficient F₃ 2 0+3*(κ*D h₃+b₀*h₃),transverseCoefficient F₃ 0 2] j := by
    have hLeading : leadingPlanarEllipse a b κ (D a) (D b) (D κ) = q₁ := rfl
    simp only [circularCompatibilityRows,hEta,hEtaInv,one_mul,mul_one,hb,hLeading,
      P,q₂,F₂,h₂,q₃,F₃,h₃,b₀]
  let f₂ := circularPressureSecondParticularQuadraticCurl c d k k₂ σ σ₂
  let f₃ := circularPressureSecondParticularCubicCurl c t d k k₂ σ σ₂
  have hq₂ : q₂ = circularPressureSecondAmplitudeShape c d k k₂ σ σ₂ :=
    outwardPressure_particularQuadraticStep_eq c t d k k₂ σ σ₂
  have hq₃ : q₃ = circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ :=
    outwardPressure_particularCubicStep_eq c t d k k₂ σ σ₂ hE₁ hE₂
  obtain ⟨hW,_,_,hA,hC⟩ := outwardPressureTargets_match_modal c t
  rw [outwardPressureCompletion_eq_solve] at hW hA hC
  have hW' : P.pitch = circularPressureModalPitch c := hW
  have hPitch : JetEq 1 W P.pitch := by
    rw [hW']
    exact pressureModalPitch_jetOne c
  have hCovU : JetEq 3 (circularPressureModalCovariantU c) P.covariantU :=
    fun e he => (hA e he).symm
  have hCovV : JetEq 3 (circularPressureModalCovariantV c) P.covariantV :=
    fun e he => (hC e he).symm
  have hF₂ : F₂ = f₂ := by
    change q₂.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV =
      (circularPressureSecondAmplitudeShape c d k k₂ σ σ₂).curlRow 2 1 κ τ W
        (circularPressureModalCovariantU c) (circularPressureModalCovariantV c)
    rw [hq₂]
    unfold DiskJetData.curlRow
    rw [rawCovariantHom_eq_of_targetJets _ 1 κ τ 0 hPitch (fun e he => hCovU e (by omega))
        (by decide : 2 ≤ 1+1),
      rawCovariantHom_eq_of_targetJets _ 1 κ τ 1 hPitch (fun e he => hCovV e (by omega))
        (by decide : 2 ≤ 1+1)]
  have hF₃ : F₃ = f₃ := by
    change q₃.curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV =
      (circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂).curlRow 3 1 κ τ
        (circularPressureModalPitch c) (circularPressureModalCovariantU c) (circularPressureModalCovariantV c)
    rw [hq₃,hW']
    unfold DiskJetData.curlRow
    have he : JetEq 2 (circularPressureModalPitch c) (circularPressureModalPitch c) := fun _ _ => rfl
    rw [rawCovariantHom_eq_of_targetJets _ 1 κ τ 0 he hCovU le_rfl,
      rawCovariantHom_eq_of_targetJets _ 1 κ τ 1 he hCovV le_rfl]
  have hOrder (n : ℕ) (q : DiskJetData SecondShapeJet) (w U V : DiskPolynomial SecondShapeJet) :
      (q.curlRow (n+1) 1 κ τ w U V).IsHomogeneous n := by
    simp only [DiskJetData.curlRow,transverseCurl,← homogeneousComponent_pderiv,← map_sub]
    exact homogeneousComponent_isHomogeneous _ _
  have hDegree₂ : F₂.IsHomogeneous 1 := hOrder 1 q₂ P.pitch P.covariantU P.covariantV
  have hDegree₃ : F₃.IsHomogeneous 2 := hOrder 2 q₃ P.pitch P.covariantU P.covariantV
  obtain ⟨he₂U,he₂V⟩ := homogeneousLinear_evalCoefficients F₂ hDegree₂
  obtain ⟨he₃U,he₃V,he₃UV⟩ := homogeneousQuadratic_evalCoefficients F₃ hDegree₃
  have h₂zero : (transverseCoefficient F₂ 0 1).constant = 0 := by
    rw [← he₂V,hF₂]
    exact circularPressureSecondParticularQuadraticCurl_v_constant c d k k₂ σ σ₂
  have h₃zero : (transverseCoefficient F₃ 1 1).constant = 0 := by
    rw [← he₃UV,hF₃]
    simpa only [AmplitudeTwo.constant_sub] using
      circularPressureSecondParticularCubicCurl_uv_constant c t d k k₂ σ σ₂
  have hInv₂ : ι ((2*x.w)⁻¹) = AmplitudeTwo.scalar (3/2) := by
    change AmplitudeTwo.scalar (((2*x.w)⁻¹ : ℝ) : ℂ) = _
    norm_num [x,outwardPressureParameters,CircularParameters.w]
  have hInv₃ : ι ((6*x.w)⁻¹) = AmplitudeTwo.scalar (1/2) := by
    change AmplitudeTwo.scalar (((6*x.w)⁻¹ : ℝ) : ℂ) = _
    norm_num [x,outwardPressureParameters,CircularParameters.w]
  have hConst₂ : h₂.constant = 0 := by simp [h₂,h₂zero]
  have hConst₃ : h₃.constant = 0 := by simp [h₃,h₃zero]
  have hLin₂ : h₂.linear = (3/2)*(transverseCoefficient F₂ 0 1).linear := by
    change (transverseCoefficient F₂ 0 1*(a*ι ((2*x.w)⁻¹))).linear = _
    rw [hInv₂]
    simp [h₂zero,a,circularModalEllipseFactor]
    ring
  have hLin₃ : h₃.linear = (1/2)*(transverseCoefficient F₃ 1 1).linear := by
    change (transverseCoefficient F₃ 1 1*(a*ι ((6*x.w)⁻¹))).linear = _
    rw [hInv₃]
    simp [h₃zero,a,circularModalEllipseFactor]
    ring
  have hComp (h : SecondShapeJet) (hConst : h.constant = 0) :
      (κ*D h+b₀*h).linear = d*h.linear := by
    simp [κ,D,b₀,b,hConst,circularModalCurvature,AmplitudeTwo.angle]
  have hScaled (n : ℕ) (h : SecondShapeJet) (hConst : h.constant = 0) :
      ((n : SecondShapeJet)*(κ*D h+b₀*h)).linear = (n : ℂ)*(d*h.linear) := by
    rw [AmplitudeTwo.linear_mul,AmplitudeTwo.constant_natCast,AmplitudeTwo.linear_natCast,zero_mul,add_zero,
      hComp h hConst]
  have hLinF₂ := circularPressureSecondParticularQuadraticCurl_linear c t d k k₂ σ σ₂
  have hLinF₃ := circularPressureSecondParticularCubicCurl_linear c t d k k₂ σ σ₂
  change (eval ![1,0] f₂).linear+3*d*(eval ![0,1] f₂).linear = _ at hLinF₂
  change (eval ![1,0] f₃).linear+3*d/2*((eval ![1,1] f₃).linear-(eval ![1,0] f₃).linear-
    (eval ![0,1] f₃).linear) = _ ∧ (eval ![0,1] f₃).linear = _ at hLinF₃
  rw [← hF₂,he₂U,he₂V] at hLinF₂
  rw [← hF₃,← AmplitudeTwo.linear_sub,← AmplitudeTwo.linear_sub,he₃UV,he₃U,he₃V] at hLinF₃
  rw [hRec]
  fin_cases j
  · change (transverseCoefficient F₂ 1 0+((2:ℕ):SecondShapeJet)*(κ*D h₂+b₀*h₂)).linear =
      circularPressureSecondLinearModalRows c t d k σ 0
    rw [AmplitudeTwo.linear_add,hScaled 2 h₂ hConst₂,hLin₂]
    linear_combination hLinF₂
  · change (transverseCoefficient F₃ 2 0+((3:ℕ):SecondShapeJet)*(κ*D h₃+b₀*h₃)).linear =
      circularPressureSecondLinearModalRows c t d k σ 1
    rw [AmplitudeTwo.linear_add,hScaled 3 h₃ hConst₃,hLin₃]
    linear_combination hLinF₃.1
  · exact hLinF₃.2

/-- Each pressure mode-two resonance supplies a nonzero kernel of the
actual ten-parameter circular response columns at the same point. -/
theorem outwardPressure_modeTwo_actualKernel (c : ℝ) (hRoot : resonanceQuartic c 4 = 0) :
    let t := pressureT c 4
    let x := outwardPressureParameters c t
    ∃ k τ : ℂ, (k ≠ 0 ∨ τ ≠ 0) ∧
      CircularFirstModeRows x (solveCircularCompletion x) 2 (by decide) k τ := by
  intro t x
  obtain ⟨k,τ,hkt,hPressure⟩ := (staged_pressure_linear_resonance_iff c 4 t le_rfl).2 ⟨rfl,hRoot⟩
  let d : ℂ := 2*Complex.I
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  let σ := -(2*τ)/d
  have hσ : d*σ+2*τ = 0 := by
    change d*(-(2*τ)/d)+2*τ = 0
    rw [← mul_div_assoc,mul_comm d,mul_div_cancel_right₀ _ hd,neg_add_cancel]
  have hτ : -d*σ/2 = τ := by linear_combination -hσ/2
  have hFreq : -(d^2)/4 = 1 := by
    norm_num [d,mul_pow,Complex.I_sq]
  have hRows (j : Fin 3) : circularPressureSecondLinearModalRows c t d k σ j = 0 := by
    rw [circularPressureSecondLinearModalRows_eq_staged c t d k σ τ hσ,hFreq]
    simpa only [stagedPressureLinearCompatible,stagedPressureK,stagedPressureS,
      show (4:ℝ)/4=1 from by norm_num,stagedDoubledColumns_ofReal c 1 t,Complex.ofReal_one] using hPressure j
  have hE₁ : -(252*(c : ℂ)*d*σ+168*(c : ℂ)*k-126*d^2*k+129*d*σ+158*k)/21 = 0 :=
    hRows 0
  obtain ⟨σ₂,hE₂⟩ := outwardPressure_auxiliaryQuadraticClosure c 4 le_rfl hRoot d k σ hd
  let y := solveCircularCompletion x
  have hx : x.Regular := by norm_num [x,outwardPressureParameters,CircularParameters.Regular]
  have hw : x.w = 1/3 := by norm_num [x,outwardPressureParameters,CircularParameters.w]
  have hRic : (riccatiModeResidual (((2 : ℤ) : ℂ)*Complex.I)
      (x.eta : ℂ) (x.w : ℂ) (x.currentTwo : ℂ) k 0 τ 0 σ 0).coeff 1 = 0 := by
    have hh : (riccatiModeResidual d 1 (1/3) (1/3) k 0 τ 0 σ 0).coeff 1 = 0 := by
      rw [riccatiMode_linear d 1 (1/3) (1/3) k 0 τ 0 σ 0 (by norm_num)]
      simpa using hσ
    have hdCast : (((2 : ℤ) : ℂ)*Complex.I) = d := by norm_num [d]
    rw [hdCast,hw,show x.eta = 1 from rfl,show x.currentTwo = 1/3 from rfl]
    simpa only [Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat] using hh
  refine ⟨k,τ,hkt,circularFirstModeRows_of_projectedCompatibility x y hx 2 (by decide) k τ σ hRic ?_⟩
  intro j
  let D := linearCoefficientAngle d
  let f := AmplitudeTwo.scalar.comp Complex.ofRealHom
  let g := (TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom
  have hAngle (p : DiskPolynomial SecondShapeJet) :
      MvPolynomial.map firstModalProject (diskAmplitudeAngle d p) =
        AddMonoidAlgebra.map D (MvPolynomial.map firstModalProject p) := by
    ext1 e
    simp only [MvPolynomial.coeff_map,coeff_diskAmplitudeAngle,coeff_addMonoidAlgebraMap]
    rfl
  have hMap := circularCompatibilityRows_map firstModalProject x y f (AmplitudeTwo.angle d) D
    (diskAmplitudeAngle d) (AddMonoidAlgebra.map D) (fun _ => rfl) hAngle
    (circularModalCurvature k 0) (circularModalTorsion d k σ σ₂) (circularModalEllipseFactor k 0)
    ⟨0,σ,σ₂⟩ j
  have hf : firstModalProject.comp f = g := by ext z : 1; rfl
  have hT : firstModalProject (circularModalTorsion d k σ σ₂) = (⟨0,τ⟩ : FirstModalJet) := by
    change (⟨0,-d*σ/2⟩ : FirstModalJet) = ⟨0,τ⟩
    rw [hτ]
  rw [hf,hT] at hMap
  have h := congrArg TrivSqZeroExt.snd hMap
  change (circularCompatibilityRows x y f (AmplitudeTwo.angle d) (diskAmplitudeAngle d)
      (circularModalCurvature k 0) (circularModalTorsion d k σ σ₂)
        (circularModalEllipseFactor k 0) ⟨0,σ,σ₂⟩ j).linear =
    (circularCompatibilityRows x y g D (AddMonoidAlgebra.map D)
      ⟨1,k⟩ ⟨0,τ⟩ ⟨1,-k⟩ ⟨0,σ⟩ j).snd at h
  rw [outwardPressure_compatibilityRows_linear_eq c t d k 0 σ σ₂ hE₁ hE₂ j] at h
  exact h.symm.trans (hRows j)

end
end GarrenBoozer.Generic
