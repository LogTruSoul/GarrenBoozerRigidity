import GarrenBoozer.Generic.StaticCircularRecovery
import GarrenBoozer.Generic.StaticCircularLeading
import GarrenBoozer.Generic.CircularPhysicalTargets
import GarrenBoozer.NearAxis.BoozerLeadingTargets

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

/-- The actual static Boozer targets determine the three circular
completion coefficients for any regular pressure background. -/
theorem circularCompletion_of_physical_static (x : CircularParameters ℝ) (hReg : x.Regular) (G₂ G₄ : ℝ)
    (y : CircularCompletion ℝ) (q : DiskJetData ℝ)
    (hq : q.VanishesBelow 1) (hStatic : q.toroidal = 0)
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3)
    (hTilt : (q.partial 0 1).coeff 0 = 0)
    (hG : G₂+x.w*x.currentTwo = -x.pressureTwo)
    (h : let L := C x.eta*uPoly
      let Q := C (y.mean+x.cosineTwo)*uPoly^2+C (2*x.sineTwo)*uPoly*vPoly+
        C (y.mean-x.cosineTwo)*vPoly^2
      let B₃ := C y.cubicU*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+
        C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3
      let β := pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0
      let R := boozerTargetsFromRadialCoefficients 1 x.w y.shear x.currentTwo x.currentFour
        1 G₂ G₄ 1 β (1+(L+Q+B₃))
      let P := circularTargets x y (RingHom.id ℝ)
      (⟨q,1,1,0,P.pitch,R 2,R 3,R 1,R 0⟩ : RetainedGeometricJet ℝ).Compatible) :
    y = solveCircularCompletion x := by
  let L := C x.eta*uPoly
  let Q := C (y.mean+x.cosineTwo)*uPoly^2+C (2*x.sineTwo)*uPoly*vPoly+
    C (y.mean-x.cosineTwo)*vPoly^2
  let B₃ := C y.cubicU*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+
    C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3
  let β := pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0
  let R := boozerTargetsFromRadialCoefficients 1 x.w y.shear x.currentTwo x.currentFour
    1 G₂ G₄ 1 β (1+(L+Q+B₃))
  let P := circularTargets x y (RingHom.id ℝ)
  have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X _ _
  have hQ : VanishesBelow 2 Q := vanishesBelow_of_homogeneous
    ((((hu.pow 2).C_mul _).add ((hu.C_mul _).mul hv)).add ((hv.pow 2).C_mul _))
  have hB₃ : VanishesBelow 3 B₃ := vanishesBelow_of_homogeneous
    (((((hu.pow 3).C_mul _).add (((hu.pow 2).C_mul _).mul hv)).add
      ((hu.C_mul _).mul (hv.pow 2))).add ((hv.pow 3).C_mul _))
  have hb : JetEq 1 (1+(L+Q+B₃)) (1+L) := by
    intro j hj
    simp [(hQ j (by omega)),(hB₃ j (by omega))]
  obtain ⟨hJ₀,hS₁,hA₀,hV₀,hA₁,hV₁⟩ := normalizedBoozerTargets_first
    x.w y.shear x.currentTwo x.currentFour G₂ G₄ x.eta β (1+(L+Q+B₃)) hb
  have hPitch : P.pitch.coeff 0 = x.w := by
    change constantCoeff P.pitch = x.w
    simp [P,circularTargets,uPoly,vPoly]
  have hRows : (⟨q,1,1,0,P.pitch,R 2,R 3,R 1,R 0⟩ :
    RetainedGeometricJet ℝ).Compatible := h
  obtain ⟨_,_,r,hr,_,he⟩ := staticCircularLeading_of_rows q hq hStatic x.eta x.w (β.coeff 0)
    x.currentTwo P.pitch (R 0) (R 1) (R 2) (R 3) hPitch hJ₀ hS₁ hA₀ hV₀ hA₁ hV₁
    hTilt hRows.2.2.2.1 hRows.2.2.1 hRows.1 hRows.2.1
  have hLeading : staticShapeCut 1 q = leadingPlanarEllipse x.eta 0 x.eta⁻¹ 0 0 0 := by
    rw [he,staticShapeCut_ignoreHigher 1 _ _ hr,staticShapeCut_leadingPlanarEllipse]
  obtain ⟨hJ,hS,hA,hV⟩ := circularTargets_match_normalized_physical x y G₂ G₄ hG
  have hJ' : JetEq 2 P.jacobian (R 0) := fun i hi => (hJ i (by omega)).symm
  have hS' : JetEq 3 P.metric (R 1) := fun i hi => (hS i hi).symm
  have hA' : JetEq 3 P.covariantU (R 2) := fun i hi => (hA i hi).symm
  have hV' : JetEq 3 P.covariantV (R 3) := fun i hi => (hV i hi).symm
  have hCompat := RetainedGeometricJet.Compatible.replaceTargets hRows
    P.jacobian P.metric P.covariantU P.covariantV hJ' hS' hA' hV'
  exact circularCompletion_of_static_retained x y hReg q hq hStatic hDegree hLeading hCompat

end

end GarrenBoozer.Generic
