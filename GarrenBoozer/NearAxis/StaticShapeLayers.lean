import GarrenBoozer.NearAxis.RetainedOfRawGeometry
import GarrenBoozer.NearAxis.TriangularUniqueness
import GarrenBoozer.NearAxis.LeadingRiccati

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

variable {K : Type*} [CommRing K]

/-- The transverse truncation of a shape whose toroidal derivatives vanish. -/
def staticShapeCut (n : ℕ) (q : DiskJetData K) : DiskJetData K :=
  ⟨fun i => truncate n (q.shape i),0⟩

/-- The actual homogeneous piece of one transverse shape. -/
def staticShapeLayer (n : ℕ) (q : DiskJetData K) : HomogeneousShapeStep K n :=
  ⟨homogeneousComponent n (q.shape 2),homogeneousComponent n (q.shape 0),
    homogeneousComponent n (q.shape 1),homogeneousComponent_isHomogeneous _ _,
    homogeneousComponent_isHomogeneous _ _,homogeneousComponent_isHomogeneous _ _⟩

theorem staticShapeLayer_apply (n : ℕ) (q : DiskJetData K) :
    (staticShapeLayer (n+1) q).apply (staticShapeCut n q) (fun _ => 0) =
      staticShapeCut (n+1) q := by
  classical
  apply congrArg₂ DiskJetData.mk
  · funext i
    fin_cases i <;>
      simp [staticShapeLayer,staticShapeCut,singleShapeTerm,
        truncate,Finset.sum_range_succ]
  · funext i
    fin_cases i <;>
      simp [staticShapeLayer,staticShapeCut,singleShapeTerm]

theorem staticShapeCut_eq_of_degree (n : ℕ) (q : DiskJetData K)
    (hStatic : q.toroidal = 0) (hDegree : ∀ i, (q.shape i).totalDegree ≤ n) :
    staticShapeCut n q = q := by
  apply congrArg₂ DiskJetData.mk
  · funext i
    ext a
    change (truncate n (q.shape i)).coeff a = _
    by_cases ha : a.degree ≤ n
    · simp [coeff_truncate,ha]
    · rw [coeff_truncate,ite_eq_right ha]
      exact (coeff_eq_zero_of_totalDegree_lt ((hDegree i).trans_lt (lt_of_not_ge ha))).symm
  · exact hStatic.symm

/-- Removing terms of higher transverse order does not affect a
static shape truncation. -/
theorem staticShapeCut_ignoreHigher (n : ℕ) (q r : DiskJetData K)
    (hr : r.VanishesBelow (n+1)) :
    staticShapeCut n (q+r) = staticShapeCut n q := by
  apply congrArg₂ DiskJetData.mk _ rfl
  funext i
  ext j
  change (truncate n (q.shape i+r.shape i)).coeff j = (truncate n (q.shape i)).coeff j
  by_cases hj : j.degree ≤ n
  · simp [coeff_truncate,hj,(hr i).1 j (by omega)]
  · simp [coeff_truncate,hj]

theorem staticShapeCut_leadingPlanarEllipse (a c : K) :
    staticShapeCut 1 (leadingPlanarEllipse a 0 c 0 0 0) = leadingPlanarEllipse a 0 c 0 0 0 := by
  apply staticShapeCut_eq_of_degree
  · funext i
    fin_cases i <;> simp [leadingPlanarEllipse]
  · intro i
    have hu : (uPoly : DiskPolynomial K).IsHomogeneous 1 := isHomogeneous_X _ _
    have hv : (vPoly : DiskPolynomial K).IsHomogeneous 1 := isHomogeneous_X _ _
    fin_cases i <;> simp [leadingPlanarEllipse]
    · exact (hu.C_mul _).totalDegree_le
    · exact (hv.C_mul _).totalDegree_le

/-- At a static reference, the degree-one normal, binormal and tangent
pieces determine exactly the degree-one truncation. -/
theorem staticShapeCut_one_eq_ellipse (q : DiskJetData K)
    (hq : q.VanishesBelow 1) (a c : K)
    (hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly)
    (hY : homogeneousComponent 1 (q.shape 1) = C c*vPoly)
    (hZ : homogeneousComponent 1 (q.shape 2) = 0) :
    staticShapeCut 1 q = leadingPlanarEllipse a 0 c 0 0 0 := by
  have hCut (i : Fin 3) : truncate 1 (q.shape i) = homogeneousComponent 1 (q.shape i) := by
    simp [truncate,Finset.sum_range_succ,(hq i).1.homogeneousComponent_eq_zero (by decide : 0 < 1)]
  apply congrArg₂ DiskJetData.mk
  · funext i
    rw [hCut i]
    fin_cases i <;> simp [hX,hY,hZ]
  · funext i
    fin_cases i <;> simp

private theorem staticShapeCut_two_rows (q : DiskJetData K)
    (hq : q.VanishesBelow 1) (hStatic : q.toroidal = 0)
    (κ : K) (pitch J S A V : DiskPolynomial K)
    (h : (⟨q,1,κ,0,pitch,A,V,S,J⟩ : RetainedGeometricJet K).Compatible) :
    let p := staticShapeCut 2 q
    JetEq 1 (p.rawCovariant 1 κ 0 pitch A 0) 0 ∧
    JetEq 1 (p.rawCovariant 1 κ 0 pitch V 1) 0 ∧
    JetEq 2 (p.rawMetric 1 κ 0 pitch S) 0 ∧
    JetEq 1 (p.rawJacobian 1 κ 0 J) 0 ∧ p.curlRow 2 1 κ 0 pitch A V = 0 := by
  intro p
  let r : DiskJetData K := ⟨fun i => q.shape i-p.shape i,0⟩
  have hpr : p+r = q := by
    apply congrArg₂ DiskJetData.mk
    · funext i
      change p.shape i+(q.shape i-p.shape i) = q.shape i
      abel
    · change 0+0 = q.toroidal
      rw [zero_add,hStatic]
  have hp : p.VanishesBelow 1 := by
    intro i
    refine ⟨?_,VanishesBelow.zero 1⟩
    intro j hj
    change (truncate 2 (q.shape i)).coeff j = 0
    simp [coeff_truncate,(hq i).1 j hj]
  have hr : r.VanishesBelow 3 := by
    intro i
    refine ⟨?_,VanishesBelow.zero 3⟩
    intro j hj
    change (q.shape i-truncate 2 (q.shape i)).coeff j = 0
    simp [coeff_truncate,(by omega : j.degree ≤ 2)]
  dsimp only [RetainedGeometricJet.Compatible] at h
  obtain ⟨hA,hV,hS,hJ,_⟩ := h
  have hpa := p.rawCovariant_ignoreHigher (n := 1) r hp hr 1 κ 0 pitch A 0
  have hpv := p.rawCovariant_ignoreHigher (n := 1) r hp hr 1 κ 0 pitch V 1
  have hps := p.rawMetric_ignoreHigher (n := 2) r hr 1 κ 0 pitch S
  have hpj := p.rawJacobian_ignoreHigher (n := 1) r hr 1 κ 0 J
  rw [hpr] at hpa hpv hps hpj
  refine ⟨fun j hj => (hpa j hj).symm.trans (hA j (by omega)),
    fun j hj => (hpv j hj).symm.trans (hV j (by omega)),
    fun j hj => (hps j hj).symm.trans (hS j (by omega)),
    fun j hj => (hpj j hj).symm.trans (hJ j (by omega)),?_⟩
  exact retainedCurl_of_rawRows hp hr 1 κ 0 pitch A V
    (by rw [hpr,hA.homogeneous_eq le_rfl,map_zero])
    (by rw [hpr,hV.homogeneous_eq le_rfl,map_zero])

/-- A static cubic shape satisfying the retained residuals supplies the
two homogeneous steps and the two curl closures used by the evaluator. -/
theorem staticShapeLayers_of_retained (q : DiskJetData K)
    (hq : q.VanishesBelow 1) (hStatic : q.toroidal = 0)
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3)
    (κ : K) (pitch J S A V : DiskPolynomial K)
    (h : (⟨q,1,κ,0,pitch,A,V,S,J⟩ : RetainedGeometricJet K).Compatible) :
    (staticShapeLayer 2 q).Compatible (staticShapeCut 1 q) (fun _ => 0) 1 κ 0 pitch A V S J ∧
    (staticShapeLayer 3 q).Compatible (staticShapeCut 2 q) (fun _ => 0) 1 κ 0 pitch A V S J ∧
    (staticShapeCut 2 q).curlRow 2 1 κ 0 pitch A V = 0 ∧ q.curlRow 3 1 κ 0 pitch A V = 0 := by
  obtain ⟨hpa,hpv,hps,hpj,hCurl₂⟩ := staticShapeCut_two_rows q hq hStatic κ pitch J S A V h
  obtain ⟨hA,hV,hS,hJ,hCurl₃⟩ := h
  refine ⟨?_,?_,hCurl₂,hCurl₃⟩
  · unfold HomogeneousShapeStep.Compatible
    rw [staticShapeLayer_apply 1 q]
    simpa only [map_zero] using And.intro (hpa.homogeneous_eq le_rfl)
      (And.intro (hpv.homogeneous_eq le_rfl)
        (And.intro (hps.homogeneous_eq le_rfl) (hpj.homogeneous_eq le_rfl)))
  · unfold HomogeneousShapeStep.Compatible
    rw [staticShapeLayer_apply 2 q,staticShapeCut_eq_of_degree 3 q hStatic hDegree]
    simpa only [map_zero] using
      And.intro (hA.homogeneous_eq le_rfl) (And.intro (hV.homogeneous_eq le_rfl)
        (And.intro (hS.homogeneous_eq le_rfl) (hJ.homogeneous_eq le_rfl)))

end

end GarrenBoozer.NearAxis
