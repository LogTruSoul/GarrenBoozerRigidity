import GarrenBoozer.Generic.PhysicalFirstModes
import GarrenBoozer.Pressure.PhysicalAngularGeometry
import GarrenBoozer.Pressure.AngularMixedRigidity
import GarrenBoozer.Generic.CircularEvaluatorNaturality

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Pressure

noncomputable section

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
local notation "A" => AngularAmplitude (2*Real.pi)
local notation "B" => constantBackgroundAmplitudes (2*Real.pi)

def CircularRetainedReferenceProfile (q : DiskPolynomial A)
    (q₀ : DiskPolynomial (AmplitudeTwo ℂ)) (n : ℕ) : Prop :=
  let v := MvPolynomial.map (AmplitudeTwo.scalar.comp angularReferenceValue) q
  CircularReferenceProfile q v ∧ JetEq n v q₀

theorem CircularRetainedReferenceProfile.firstProjection {q : DiskPolynomial A}
    {q₀ : DiskPolynomial (AmplitudeTwo ℂ)} {n : ℕ} (h : CircularRetainedReferenceProfile q q₀ n)
    (m : ℤ) (hm : m ≠ 0) (hq : ∀ e, q.coeff e ∈ B) :
    JetEq n (MvPolynomial.map (firstFourierAmplitudeHom m) (restrictPolynomialScalars B q hq))
      (MvPolynomial.map firstModalProject q₀) := by
  rw [h.1.firstProjection hm hq]
  intro e he
  simpa only [coeff_map] using congrArg firstModalProject (h.2 e he)

theorem CircularRetainedReferenceProfile.highestProjection {q : DiskPolynomial A}
    {q₀ : DiskPolynomial (AmplitudeTwo ℂ)} {n : ℕ} (h : CircularRetainedReferenceProfile q q₀ n)
    (m : ℤ) (hm : 0 ≤ m) (hm₀ : m ≠ 0)
    (hq : ∀ e, q.coeff e ∈ boundedAngularAmplitudes (T := 2*Real.pi) m) :
    JetEq n (MvPolynomial.map (highestFourierAmplitudeHom m hm)
      (restrictPolynomialScalars (boundedAngularAmplitudes (T := 2*Real.pi) m) q hq)) q₀ := by
  rw [h.1.highestProjection hm hm₀ hq]
  exact h.2

/-- The angularly constant scalar profiles and their normalized
reference values shared by both Fourier projections. -/
structure CircularAngularReferenceProfiles (x : CircularParameters ℝ) (y : CircularCompletion ℝ)
    (g : RetainedGeometricJet A) : Prop where
  pitch : CircularReferenceProfile g.pitch
    (circularTargets x y (AmplitudeTwo.scalar.comp Complex.ofRealHom)).pitch
  jacobian : CircularRetainedReferenceProfile g.jacobian
    (circularTargets x y (AmplitudeTwo.scalar.comp Complex.ofRealHom)).jacobian 2
  metric : CircularRetainedReferenceProfile g.metric
    (circularTargets x y (AmplitudeTwo.scalar.comp Complex.ofRealHom)).metric 3
  covariantU : CircularRetainedReferenceProfile g.covariantU
    (circularTargets x y (AmplitudeTwo.scalar.comp Complex.ofRealHom)).covariantU 3
  covariantV : CircularRetainedReferenceProfile g.covariantV
    (circularTargets x y (AmplitudeTwo.scalar.comp Complex.ofRealHom)).covariantV 3

theorem circularFirstModeRows_of_angularReferenceProfiles
    (x : CircularParameters ℝ) (y : CircularCompletion ℝ) (hx : x.Regular) (m : ℤ) (hm : m ≠ 0)
    (g : RetainedGeometricJet A) (hRows : g.Compatible) (hBack : g.CoefficientsIn B)
    (hShape : CircularPhysicalShape g.data g.speed g.curvature g.torsion)
    (hSpeed : ∀ θ : AddCircle (2*Real.pi), g.speed.linear θ = g.speed.linear 0)
    (hP : CircularAngularReferenceProfiles x y g) :
    CircularFirstModeRows x y m hm (fourierCoefficientCLM m g.curvature.linear)
      (fourierCoefficientCLM m g.torsion.linear) := by
  let q := g.restrict B hBack
  let s := AmplitudeTwo.scalar.comp Complex.ofRealHom
  let v := (TrivSqZeroExt.inlHom ℂ ℂ).comp Complex.ofRealHom
  obtain ⟨hq,hTilt⟩ := hShape.restrict_data g B hBack
  have hL : firstFourierAmplitudeHom m q.speed = 1 := by
    apply TrivSqZeroExt.ext
    · exact hShape.speedBackground 0
    · exact fourierCoefficient_angleIndependent m hm g.speed.linear hSpeed
  have hDegree (i : Fin 3) : (q.data.shape i).totalDegree ≤ 3 := by
    have he : (q.data.shape i).support = (g.data.shape i).support := by
      ext e
      rw [mem_support_iff,mem_support_iff]
      have he : ((q.data.shape i).coeff e).1 = (g.data.shape i).coeff e := by
        simp only [q,RetainedGeometricJet.restrict,DiskJetData.restrictScalars,coeff_restrictPolynomialScalars]
      rw [← he]
      exact not_congr ⟨congrArg Subtype.val,fun hz => Subtype.ext hz⟩
    simpa only [totalDegree,he] using hShape.shapeDegree i
  have hAngle (i : Fin 3) (e : Fin 2 →₀ ℕ) :
      ((q.data.toroidal i).coeff e).1.constant 0 = 0 ∧
      fourierCoefficientCLM m ((q.data.toroidal i).coeff e).1.linear =
        ((m : ℂ)*Complex.I)*fourierCoefficientCLM m ((q.data.shape i).coeff e).1.linear := by
    simp only [q,RetainedGeometricJet.restrict,DiskJetData.restrictScalars,coeff_restrictPolynomialScalars]
    exact ⟨(hShape.angularCoefficients i e).1,((hShape.angularCoefficients i e).2 m).1⟩
  have hs : firstModalProject.comp s = v := by ext z : 1; rfl
  have hc : (circularTargets x y s).map firstModalProject = circularTargets x y v := by
    rw [circularTargets_map,hs]
  have hTransfer {n : ℕ} {p r q : DiskPolynomial (TrivSqZeroExt ℂ ℂ)}
      (hp : JetEq n p r) (hr : r = q) : JetEq n p q := hr ▸ hp
  exact circularFirstModeRows_of_angularProjection x y hx m hm q hq (hRows.restrict B hBack)
    hDegree hAngle (hShape.curvatureBackground 0) (hShape.torsionBackground 0) hTilt hL
    ((hP.pitch.firstProjection hm hBack.pitch).trans (congrArg CircularTargets.pitch hc))
    (hTransfer (hP.jacobian.firstProjection m hm hBack.jacobian) (congrArg CircularTargets.jacobian hc))
    (hTransfer (hP.metric.firstProjection m hm hBack.metric) (congrArg CircularTargets.metric hc))
    (hTransfer (hP.covariantU.firstProjection m hm hBack.covariantU) (congrArg CircularTargets.covariantU hc))
    (hTransfer (hP.covariantV.firstProjection m hm hBack.covariantV) (congrArg CircularTargets.covariantV hc))

end

end GarrenBoozer.Generic
