import GarrenBoozer.Generic.StaticCircularCurl
import GarrenBoozer.Generic.CircularShapeRecovery
import GarrenBoozer.Generic.CircularCubicPivots
import GarrenBoozer.NearAxis.StaticShapeLayers

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Finsupp

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem StaticCircularFirstOrder.of_layer {q : DiskJetData K}
    {a b w : K} {pitch : DiskPolynomial K}
    (h : StaticCircularFirstOrder q a b w pitch) {n : ℕ}
    (s : HomogeneousShapeStep K n) (hn : 2 ≤ n) :
    StaticCircularFirstOrder (s.apply q (fun _ => 0)) a b w pitch := by
  let r : DiskJetData K := ⟨![s.normal,s.binormal,s.tangent],0⟩
  have hr : r.VanishesBelow 2 := by
    intro i
    refine ⟨?_,VanishesBelow.zero 2⟩
    fin_cases i
    · exact (vanishesBelow_of_homogeneous s.normal_homogeneous).mono hn
    · exact (vanishesBelow_of_homogeneous s.binormal_homogeneous).mono hn
    · exact (vanishesBelow_of_homogeneous s.tangent_homogeneous).mono hn
  have he : s.apply q (fun _ => 0) = q+r := by
    apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
      simp [singleShapeTerm,r]
  rw [he]
  exact (StaticCircularFirstOrder.add_higher_iff q r a b w pitch hr).2 h

/-- The real static geometry determines precisely the three constant
rows of the common circular evaluator. All quadratic and cubic shape
coefficients used here are recovered from the supplied retained jet. -/
theorem circularConstantRows_of_static_retained (x : CircularParameters K)
    (y : CircularCompletion K) (hReg : x.Regular) (q : DiskJetData K)
    (hq : q.VanishesBelow 1) (hStatic : q.toroidal = 0)
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3)
    (hLeading : staticShapeCut 1 q = leadingPlanarEllipse x.eta 0 x.eta⁻¹ 0 0 0)
    (h : let P := circularTargets x y (RingHom.id K)
      (⟨q,1,1,0,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
        RetainedGeometricJet K).Compatible) : circularConstantRows x y = 0 := by
  let P := circularTargets x y (RingHom.id K)
  let a := x.eta
  let b := a⁻¹
  let w := x.w
  let e := leadingPlanarEllipse a 0 b 0 0 0
  let d : DiskPolynomial K → DiskPolynomial K := fun _ => 0
  let q₂ := circularParticularStep 1 (RingHom.id K) e d 1 0 1 b P
  let s₂ := staticShapeLayer 2 q
  let s₃ := staticShapeLayer 3 q
  let h₂ := s₂.binormal.coeff (single 0 2)
  let h₃ := s₃.binormal.coeff (single 0 3)
  let Q₂ := staticShapeCut 2 q
  let Q₃ := circularParticularStep 2 (RingHom.id K) Q₂ d 1 0 1 b P
  let F₂ := q₂.curlRow 2 1 1 0 P.pitch P.covariantU P.covariantV
  let F₃ := Q₃.curlRow 3 1 1 0 P.pitch P.covariantU P.covariantV
  have hPitch : P.pitch.coeff 0 = w := by
    change constantCoeff P.pitch = w
    simp [P,circularTargets,uPoly,vPoly,w]
  obtain ⟨ha,hw,_,_⟩ := x.regular_pivots hReg
  change a ≠ 0 at ha
  change w ≠ 0 at hw
  have hab : a*b = 1 := mul_inv_cancel₀ ha
  have hZero (n : ℕ) (p : DiskPolynomial K) (_ : p.IsHomogeneous n) : (d p).IsHomogeneous n :=
    isHomogeneous_zero _ _ _
  have hAdd (p r : DiskPolynomial K) : d (p+r) = d p+d r := (zero_add _).symm
  have hPure (n : ℕ) (z : K) : d (C z*uPoly^(n+2)) = C (0 : K)*uPoly^(n+2) := by simp [d]
  obtain ⟨hStep₂,hStep₃,hCurl₂,hCurl₃⟩ := staticShapeLayers_of_retained
    q hq hStatic hDegree 1 P.pitch P.jacobian P.metric P.covariantU P.covariantV h
  have hLeading' : staticShapeCut 1 q = e := hLeading
  rw [hLeading'] at hStep₂
  have hFirst := StaticCircularFirstOrder.ellipse a b w P.pitch hPitch
  have hE : e.VanishesBelow 1 := leadingPlanarEllipse_order _ _ _ _ _ _
  have hSplit₂ : Q₂ = q₂+freeBinormalData 0 h₂ 0 := by
    have he := circularParticularStep_addFree_of_compatible 0 (RingHom.id K) e s₂ d (fun _ => 0)
      (hZero 2) hAdd (hPure 0) a 1 0 1 b P hE hFirst.normalU hFirst.normalV
      (by simp) hab hStep₂
    change (staticShapeLayer 2 q).apply e d = q₂+freeBinormalData 0 h₂ 0 at he
    rw [← hLeading',staticShapeLayer_apply 1 q] at he
    exact he
  have hFirst₂ : StaticCircularFirstOrder Q₂ a b w P.pitch := by
    change StaticCircularFirstOrder (staticShapeCut 2 q) a b w P.pitch
    rw [← staticShapeLayer_apply 1 q,hLeading']
    exact hFirst.of_layer s₂ (by decide)
  have hTrial₂ := (StaticCircularFirstOrder.add_higher_iff q₂ (freeBinormalData 0 h₂ 0)
    a b w P.pitch (freeBinormalData_order 0 h₂ 0)).mp (hSplit₂ ▸ hFirst₂)
  have hTrialCurl₂ := staticCircularCurl_of_zero q₂ 0 a b w h₂
    P.pitch P.covariantU P.covariantV hPitch hTrial₂ (hSplit₂ ▸ hCurl₂)
  obtain ⟨h₂v,h₂u⟩ := staticCircularCurl_two_coefficients q₂ b w h₂ P.pitch P.covariantU P.covariantV
    (by simpa [pow_zero] using hTrialCurl₂)
  have h₂eq : transverseCoefficient F₂ 0 1*(a*(2*w)⁻¹) = h₂ := by
    change transverseCoefficient (q₂.curlRow 2 1 1 0 P.pitch P.covariantU P.covariantV) 0 1 *
      (a*(2*w)⁻¹) = h₂
    rw [h₂v]
    dsimp only [b]
    field_simp [ha,hw]
  have hQ₂ : Q₂.VanishesBelow 1 := by
    intro i
    refine ⟨?_,VanishesBelow.zero 1⟩
    intro j hj
    change (truncate 2 (q.shape i)).coeff j = 0
    simp [coeff_truncate,(hq i).1 j hj]
  have hSplit₃ : q = Q₃+freeBinormalData 1 h₃ 0 := by
    have he := circularParticularStep_addFree_of_compatible 1 (RingHom.id K) Q₂ s₃ d (fun _ => 0)
      (hZero 3) hAdd (hPure 1) a 1 0 1 b P hQ₂ hFirst₂.normalU hFirst₂.normalV
      (by simp) hab hStep₃
    change (staticShapeLayer 3 q).apply (staticShapeCut 2 q) d = Q₃+freeBinormalData 1 h₃ 0 at he
    rw [staticShapeLayer_apply 2 q,staticShapeCut_eq_of_degree 3 q hStatic hDegree] at he
    exact he
  have hFirst₃ : StaticCircularFirstOrder q a b w P.pitch := by
    rw [← staticShapeCut_eq_of_degree 3 q hStatic hDegree,← staticShapeLayer_apply 2 q]
    exact hFirst₂.of_layer s₃ (by decide)
  have hTrial₃ := (StaticCircularFirstOrder.add_higher_iff Q₃ (freeBinormalData 1 h₃ 0)
    a b w P.pitch ((freeBinormalData_order 1 h₃ 0).mono (by decide))).mp (hSplit₃ ▸ hFirst₃)
  have hTrialCurl₃ := staticCircularCurl_of_zero Q₃ 1 a b w h₃
    P.pitch P.covariantU P.covariantV hPitch hTrial₃ (hSplit₃ ▸ hCurl₃)
  have hSix : (3 : K)*2 = 6 := by norm_num
  obtain ⟨_,h₃u,h₃v⟩ := staticCircularCurl_three_coefficients Q₃ b w h₃ P.pitch P.covariantU P.covariantV
    (by simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_one,hSix] using hTrialCurl₃)
  have hCore : circularConstantRows x y =
      ![transverseCoefficient F₂ 1 0, transverseCoefficient F₃ 2 0, transverseCoefficient F₃ 0 2] := by
    simp only [circularConstantRows,circularCompatibilityRows,RingHom.id_apply,mul_one,one_mul,zero_mul,
      mul_zero,sub_zero,add_zero]
    change ![transverseCoefficient F₂ 1 0,
      transverseCoefficient ((circularParticularStep 2 (RingHom.id K)
        (q₂+freeBinormalData 0 (transverseCoefficient F₂ 0 1*(a*(2*w)⁻¹)) 0) d 1 0 1 b P).curlRow
        3 1 1 0 P.pitch P.covariantU P.covariantV) 2 0,
      transverseCoefficient ((circularParticularStep 2 (RingHom.id K)
        (q₂+freeBinormalData 0 (transverseCoefficient F₂ 0 1*(a*(2*w)⁻¹)) 0) d 1 0 1 b P).curlRow
        3 1 1 0 P.pitch P.covariantU P.covariantV) 0 2] = _
    rw [h₂eq,← hSplit₂]
  rw [hCore]
  change ![_,_,_] = 0
  simp only [F₂,F₃,h₂u,h₃u,h₃v]
  funext j
  fin_cases j <;> rfl

/-- The regular completion is forced by the actual static retained
geometry once its target coefficients and leading ellipse are identified. -/
theorem circularCompletion_of_static_retained (x : CircularParameters K)
    (y : CircularCompletion K) (hReg : x.Regular) (q : DiskJetData K)
    (hq : q.VanishesBelow 1) (hStatic : q.toroidal = 0)
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3)
    (hLeading : staticShapeCut 1 q = leadingPlanarEllipse x.eta 0 x.eta⁻¹ 0 0 0)
    (h : let P := circularTargets x y (RingHom.id K)
      (⟨q,1,1,0,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
        RetainedGeometricJet K).Compatible) :
    y = solveCircularCompletion x :=
  (circularConstantRows_eq_zero_iff x hReg y).mp
    (circularConstantRows_of_static_retained x y hReg q hq hStatic hDegree hLeading h)

end

end GarrenBoozer.Generic
