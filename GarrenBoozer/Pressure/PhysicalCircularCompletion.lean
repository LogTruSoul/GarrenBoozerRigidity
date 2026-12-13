import GarrenBoozer.Pressure.OutwardCircularCompletion
import GarrenBoozer.Generic.PhysicalCircularCompletion

namespace GarrenBoozer.Pressure

open NearAxis Generic MvPolynomial

noncomputable section

/-- Starting with the actual normalized scalar targets of the static
reference, all three pressure completion parameters are determined by
its retained geometric equations. -/
theorem outwardPressureCompletion_of_physical_static (c t G₂ G₄ : ℝ)
    (y : CircularCompletion ℝ) (q : DiskJetData ℝ)
    (hq : q.VanishesBelow 1) (hStatic : q.toroidal = 0)
    (hDegree : ∀ i, (q.shape i).totalDegree ≤ 3)
    (hTilt : (q.partial 0 1).coeff 0 = 0)
    (hG : G₂+(1/3 : ℝ)*(1/3) = 1/7)
    (h : let x := outwardPressureParameters c t
      let L := C x.eta*uPoly
      let Q := C (y.mean+x.cosineTwo)*uPoly^2+C (2*x.sineTwo)*uPoly*vPoly+
        C (y.mean-x.cosineTwo)*vPoly^2
      let B₃ := C y.cubicU*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+
        C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3
      let β := pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0
      let R := boozerTargetsFromRadialCoefficients 1 x.w y.shear x.currentTwo x.currentFour
        1 G₂ G₄ 1 β (1+(L+Q+B₃))
      let P := circularTargets x y (RingHom.id ℝ)
      (⟨q,1,1,0,P.pitch,R 2,R 3,R 1,R 0⟩ : RetainedGeometricJet ℝ).Compatible) :
    y = outwardPressureCompletion c t := by
  let x := outwardPressureParameters c t
  have hReg : x.Regular := by norm_num [x,outwardPressureParameters,CircularParameters.Regular]
  have hFlux : G₂+x.w*x.currentTwo = -x.pressureTwo := by
    have hw : x.w = (1/3 : ℝ) := by norm_num [x,outwardPressureParameters,CircularParameters.w]
    rw [hw]
    change G₂+(1/3)*(1/3) = -(-1/7)
    simpa only [neg_div,neg_neg] using hG
  exact (circularCompletion_of_physical_static x hReg G₂ G₄ y q hq hStatic hDegree hTilt hFlux h).trans
    (outwardPressureCompletion_eq_solve c t).symm

end

end GarrenBoozer.Pressure
