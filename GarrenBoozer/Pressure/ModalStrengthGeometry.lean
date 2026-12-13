import GarrenBoozer.Pressure.ModalRigidity
import GarrenBoozer.Pressure.ModalStrengthBounds
import GarrenBoozer.NearAxis.ScalarRestriction
import GarrenBoozer.NearAxis.RetainedGeometricJet

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial

noncomputable section

local notation "A₂" => SecondShapeJet

private theorem firstModalProject_insertQuadratic (p : DiskPolynomial ℂ) :
    MvPolynomial.map firstModalProject (AmplitudeTwo.insertQuadraticDisk p) = 0 := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_map,AmplitudeTwo.coeff_insertQuadraticDisk]
  rfl

private theorem firstModalProject_diskAngle (d : ℂ) (p : DiskPolynomial A₂) :
    MvPolynomial.map firstModalProject (diskAmplitudeAngle d p) =
      firstModalDiskAngle d (MvPolynomial.map firstModalProject p) := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_map,coeff_diskAmplitudeAngle,coeff_firstModalDiskAngle,coeff_map]
  rfl

/-- Normalize the actual leading ellipse and the two torsion equations,
then apply the sharp cubic-strength lower bound to the same modal jet. -/
theorem pressure_strengthSq_unitBound_of_one_rawModalJet (c t : ℝ) (m : ℤ) (hm : 2 ≤ m.natAbs)
    (k k₂ σ σ₂ τ₁ τ₂ : ℂ) (z : Fin 4 → ℂ) (q : DiskJetData A₂) (hq : q.VanishesBelow 1)
    (hkt : k ≠ 0 ∨ τ₁ ≠ 0) :
    let x := (m : ℝ)^2
    let a := stagedPressureAmplitude c x k
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    let d := (m : ℂ)*Complex.I
    let κ := circularModalCurvature k k₂
    let τ : A₂ := ⟨0,τ₁,τ₂⟩
    let w := circularPressureModalPitch c
    let U := circularPressureModalCovariantU c
    let V := circularPressureModalCovariantV c
    let S := circularPressureModalMetric c t
    let J := circularPressureModalJacobian c
    (∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i)) →
    circularModalEllipseFactor k k₂*(q.partial 0 1).coeff 0 = ⟨0,σ,σ₂⟩ →
    JetEq 3 (q.rawCovariant 1 κ τ w U 0) 0 →
    JetEq 3 (q.rawCovariant 1 κ τ w V 1) 0 →
    JetEq 3 (q.rawMetric 1 κ τ w (S-2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z))) 0 →
    JetEq 2 (q.rawJacobian 1 κ τ J) 0 →
    s^2*pressureUnitSquaredCost c x ≤ strengthSq z := by
  intro x a s d κ τ w U V S J hAngle hTilt hA hC hS hJ
  let Z := 2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z)
  change JetEq 3 (q.rawMetric 1 κ τ w (S-Z)) 0 at hS
  have hz : VanishesBelow 3 (AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z)) :=
    (modalStrengthCorrection_order d z 0).1
  have hZ : VanishesBelow 3 Z := hz.mul_left 2
  obtain ⟨hw,hJ₀,hA₀,hC₀,hA₁,hC₁,hS₁⟩ := circularPressureModalProfiles_axis c t
  have hS₁raw : homogeneousComponent 1 (q.rawMetric 1 κ τ w S) = 0 := by
    have h := modalJetEq_homogeneous_eq_of_le hS (by decide : 1 ≤ 3)
    change homogeneousComponent 1 (q.rawMetric 1 κ τ w (S-Z)) = _ at h
    rw [show q.rawMetric 1 κ τ w (S-Z) = q.rawMetric 1 κ τ w S+Z by
      simp only [DiskJetData.rawMetric]
      ring] at h
    simpa only [map_add,map_zero,hZ.homogeneousComponent_eq_zero (by decide : 1 < 3),add_zero] using h
  have hLead := circularModalLeadingTruncate_of_rawRows q d k k₂ σ σ₂ τ w U V S J hq hAngle
    hA₀ hC₀ hJ₀ hS₁ (by simpa using hA 0 (by simp)) (by simpa using hC 0 (by simp))
    (by simpa using hJ 0 (by simp)) hS₁raw hTilt
  obtain ⟨hRic₁,hRic₂⟩ := circularModalTorsion_of_rawRows q d k k₂ σ σ₂ τ₁ τ₂ w U V
    hLead hw hA₁ hC₁ (by simpa using modalJetEq_homogeneous_eq_of_le hA (by decide : 1 ≤ 3))
    (by simpa using modalJetEq_homogeneous_eq_of_le hC (by decide : 1 ≤ 3))
  let f := firstModalProject
  let r := q.map f
  have hr : r.VanishesBelow 1 := by
    intro i
    constructor <;> intro j hj <;>
      simp [r,DiskJetData.map,coeff_map,(hq i).1 j hj,(hq i).2 j hj]
  have hrAngle (i : Fin 3) : r.toroidal i = firstModalDiskAngle d (r.shape i) := by
    change MvPolynomial.map f (q.toroidal i) = firstModalDiskAngle d (MvPolynomial.map f (q.shape i))
    rw [hAngle i,firstModalProject_diskAngle]
  have hrTilt : firstModalEllipseFactor k*(r.partial 0 1).coeff 0 = ((0,σ) : FirstModalJet) := by
    have h := congrArg firstModalProject hTilt
    rw [map_mul,← DiskJetData.coeff_map_partial] at h
    exact h
  have hPZ : MvPolynomial.map f Z = 0 := by
    simp only [Z,f,map_mul,firstModalProject_insertQuadratic,mul_zero]
  have hκF : f κ = firstModalCurvature k := rfl
  have hτF : f τ = firstModalTorsion τ₁ := rfl
  have hrRows : circularPressureFirstActualRetainedRows c t τ₁ k r := by
    have hA' := hA.map f
    have hC' := hC.map f
    have hS' := hS.map f
    have hJ' := hJ.map f
    rw [DiskJetData.map_rawCovariant,map_one,map_zero,hκF,hτF] at hA' hC'
    rw [DiskJetData.map_rawMetric,map_one,map_zero,hκF,hτF,map_sub,hPZ,sub_zero] at hS'
    rw [DiskJetData.map_rawJacobian,map_one,map_zero,hκF,hτF] at hJ'
    exact ⟨hA',hC',hS',hJ'⟩
  have hLinear := (circularPressure_linear_of_one_raw_first_jet c t m k σ τ₁ r hr hrAngle hrTilt hrRows).2.2
  have hτ : τ = circularModalTorsion d k σ σ₂ := by
    apply AmplitudeTwo.ext
    · rfl
    · change τ₁ = -d*σ/2
      linear_combination hRic₁/2
    · change τ₂ = -d*σ₂-d*k*σ-(σ^2+4*k^2)/6
      linear_combination hRic₂
  rw [hτ] at hA hC hS hJ
  obtain ⟨hQuad,hCubic⟩ :=
    circularPressureSecondRawStrengthRows_of_retained c t d k k₂ σ σ₂ z q hA hC hS hJ
  exact pressure_strengthSq_unitBound_of_modal_rawRows c t m hm k τ₁ k₂ τ₂ σ σ₂ z q
    hkt hLinear hRic₁ hRic₂ hAngle hLead hQuad hCubic

/-- Cubic strength has the same sharp bound when the geometric
inputs are the actual cubic curl and lower jets. The discarded
longitudinal term is reconstructed in the projected modal ring. -/
theorem pressure_strengthSq_unitBound_of_one_retainedModalJet
    (c t : ℝ) (m : ℤ) (hm : 2 ≤ m.natAbs)
    (k k₂ σ σ₂ τ₁ τ₂ : ℂ) (z : Fin 4 → ℂ) (q : DiskJetData A₂)
    (hq : q.VanishesBelow 1) (hkt : k ≠ 0 ∨ τ₁ ≠ 0) :
    let x := (m : ℝ)^2
    let a := stagedPressureAmplitude c x k
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    let d := (m : ℂ)*Complex.I
    let g : RetainedGeometricJet A₂ :=
      ⟨q,1,circularModalCurvature k k₂,⟨0,τ₁,τ₂⟩,circularPressureModalPitch c,
        circularPressureModalCovariantU c,circularPressureModalCovariantV c,
        circularPressureModalMetric c t-2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z),
        circularPressureModalJacobian c⟩
    (∀ i, q.toroidal i = diskAmplitudeAngle d (q.shape i)) →
    circularModalEllipseFactor k k₂*(q.partial 0 1).coeff 0 = ⟨0,σ,σ₂⟩ →
    g.Compatible →
    s^2*pressureUnitSquaredCost c x ≤ strengthSq z := by
  intro x a s d g hAngle hTilt hComp
  obtain ⟨hA,hC,hS,hJ,hCurl⟩ := hComp
  obtain ⟨r,hr,hAngle',hTilt',hA',hC',hS',hJ'⟩ :=
    circularModalShape_complete_of_curl q hq d k k₂ σ σ₂
      g.torsion g.pitch g.covariantU g.covariantV g.metric g.jacobian
      hAngle hTilt hA hC hS hJ hCurl
  exact pressure_strengthSq_unitBound_of_one_rawModalJet c t m hm k k₂ σ σ₂ τ₁ τ₂ z r hr hkt
    hAngle' hTilt' hA' hC' hS' hJ'

end

end GarrenBoozer.Pressure
