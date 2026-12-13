import GarrenBoozer.Pressure.CircularCubicBackground
import GarrenBoozer.Pressure.NormalizedCircularTargets
import GarrenBoozer.Generic.StaticCircularRecovery

namespace GarrenBoozer.Pressure

open NearAxis Generic

/-- The explicit pressure-branch constants are the unique completion
of the common ten-parameter circular evaluator on this slice. -/
theorem outwardPressureCompletion_eq_solve (c t : ℝ) :
    outwardPressureCompletion c t = solveCircularCompletion (outwardPressureParameters c t) := by
  let x := outwardPressureParameters c t
  let y := outwardPressureCompletion c t
  let p := circularPressureReferenceJet c t y.cubicU y.shear
  let P := circularTargets x y (RingHom.id ℝ)
  have hReg : x.Regular := by
    norm_num [x,outwardPressureParameters,CircularParameters.Regular]
  have hCurl : circularPressureCubicCurl c t y.cubicU y.shear = 0 :=
    (circularPressureCubicBackground_iff c t _ _).mpr ⟨rfl,rfl⟩
  have hComp : p.Compatible := circularPressureReferenceJet_compatible c t _ _ hCurl
  obtain ⟨hW,hJ,hS,hA,hV⟩ := circularPressureReferenceJet_targets c t y.cubicU y.shear
  have hW' : p.pitch = P.pitch := hW
  have hJ' : JetEq 2 P.jacobian p.jacobian := fun i hi => (hJ i hi).symm
  have hS' : JetEq 3 P.metric p.metric := fun i hi => (hS i hi).symm
  have hA' : JetEq 3 P.covariantU p.covariantU := fun i hi => (hA i hi).symm
  have hV' : JetEq 3 P.covariantV p.covariantV := fun i hi => (hV i hi).symm
  have hm := RetainedGeometricJet.Compatible.replaceTargets hComp
    P.jacobian P.metric P.covariantU P.covariantV hJ' hS' hA' hV'
  have hm' : (⟨p.data,1,1,0,P.pitch,P.covariantU,P.covariantV,P.metric,P.jacobian⟩ :
      RetainedGeometricJet ℝ).Compatible := by
    rw [← hW']
    exact hm
  obtain ⟨ho,hStatic,hDegree,hLeading⟩ := circularPressureReferenceJet_static_shape c t y.cubicU y.shear
  apply circularCompletion_of_static_retained x y hReg p.data ho hStatic hDegree _ hm'
  simpa [x,outwardPressureParameters] using hLeading

end GarrenBoozer.Pressure
