import GarrenBoozer.Pressure.ModalStrengthBounds

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial

noncomputable section

/-- The optimizer supplies a second curvature, a second ellipse tilt,
and a strength coefficient that satisfy the three cubic compatibility rows. -/
theorem pressure_cubicUnitCost_attained_compatibility (c : ℝ) (m : ℤ) (hm : 2 ≤ m.natAbs)
    (a : ℂ) (ha : a ≠ 0) (hp : resonanceQuartic c ((m : ℝ)^2) = 0) :
    let x := (m : ℝ)^2
    let d := (m : ℂ)*Complex.I
    let t := pressureT c x
    let k := a*(d^2*stagedAxisB (c : ℂ))
    let σ := a*(2*d*stagedAxisA (c : ℂ) (-(d^2)))
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    ∃ (z : Fin 4 → ℂ) (k₂ σ₂ : ℂ),
      strengthSq z = s^2*pressureUnitSquaredCost c x ∧
      circularPressureSecondAmplitudeRow c d k k₂ σ σ₂ = 0 ∧
      circularPressureSecondAmplitudeDifferentialRow c t d k k₂ σ σ₂ +
        stagedCubicStrengthResponse (2*d) z 1 = 0 ∧
      circularPressureSecondAmplitudeAlgebraicRow c t d k k₂ σ σ₂ +
        stagedCubicStrengthResponse (2*d) z 2 = 0 := by
  intro x d t k σ s
  change resonanceQuartic c x = 0 at hp
  let M := stagedDoubledColumns c x t
  let u : Fin 3 → ℂ := fun j => (M 0 j : ℂ)
  let v : Fin 3 → ℂ := fun j => (M 1 j : ℂ)
  let F : Fin 3 → ℂ := fun j => a^2*(M 2 j : ℂ)
  have hxZ : 4 ≤ m^2 := by
    have h : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hm)
    norm_num at h
    exact h
  have hxCast : ((m^2 : ℤ) : ℝ) = x := by simp [x]
  have hx : 4 ≤ x := by rw [← hxCast]; exact_mod_cast hxZ
  have hv : v 0 ≠ 0 := by
    change ((stagedDoubledColumns c x t 1 0 : ℝ) : ℂ) ≠ 0
    rw [stagedDoubledColumns_torsionFirst]
    exact Complex.ofReal_ne_zero.mpr (pressure_torsion_coefficient_ne_zero c x hx hp)
  have hM : detThree M ≠ 0 := by
    rw [show M = stagedDoubledColumns c x (pressureT c x) from rfl,← hxCast]
    apply staged_doubledMode_determinant_nonzero c (m^2) hxZ
    rwa [hxCast]
  have hdet : detThree ![u,v,F] ≠ 0 := by
    rw [show detThree ![u,v,F] = a^2*((detThree M : ℝ) : ℂ) from detThree_cast_scaledLast M (a^2)]
    exact mul_ne_zero (pow_ne_zero _ ha) (Complex.ofReal_ne_zero.mpr hM)
  have hd : -(d^2) = (x : ℂ) := by
    dsimp [d,x]
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  have hd₀ : d ≠ 0 := by
    intro hz
    have h := hd
    rw [hz,zero_pow (by decide : 2 ≠ 0),neg_zero] at h
    exact (ne_of_gt (by linarith : 0 < x)) (Complex.ofReal_eq_zero.mp h.symm)
  have hd₂ : (2*d)^2 = -4*(x : ℂ) := by rw [← hd]; ring
  have h36 : 36*(x : ℂ)-4 ≠ 0 := by
    exact_mod_cast (show (36 : ℝ)*x-4 ≠ 0 by linarith)
  obtain ⟨z,⟨k₂,τ₂,hRows⟩,hNorm,_⟩ :=
    staged_cubic_strength_minimum u v F (2*d) x hd₂ (mul_ne_zero (by norm_num) hd₀) h36 hv hdet
  let σ₂ := (-τ₂-d*k*σ-(σ^2+4*k^2)/6)/d
  have hRic : d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6=0 := by
    dsimp [σ₂]
    field_simp [hd₀]
    ring
  have hA (j : Fin 3) : circularPressureSecondAmplitudeRows c t d k k₂ σ σ₂ j+
      stagedCubicStrengthResponse (2*d) z j = 0 := by
    rw [circularPressureSecondAmplitudeRows_eq c t d k k₂ σ σ₂ τ₂ hRic,
      show k = a*(d^2*stagedAxisB (c : ℂ)) from rfl,
      show σ = a*(2*d*stagedAxisA (c : ℂ) (-(d^2))) from rfl,
      circularPressureQuadraticForcing_eq_staged,hd]
    simp only [← stagedDoubledColumns_ofReal]
    exact hRows j
  have hRe : (2*d).re = 0 := by simp [d,Complex.mul_re]
  have hIm : (2*d).im^2 = 4*x := by simp [d,x,Complex.mul_im]; ring
  refine ⟨z,k₂,σ₂,hNorm.trans (pressureStagedResponseSquaredCost_eq c x (2*d) a hx hp hRe hIm),
    ?_,hA 1,hA 2⟩
  simpa [circularPressureSecondAmplitudeRows,stagedCubicStrengthResponse] using hA 0

/-- The sharp staged cost is attained by a transverse jet with the
specified strength and actual cubic covariant, metric, and Jacobian rows. -/
theorem pressure_cubicUnitCost_attained_jet (c : ℝ) (m : ℤ) (hm : 2 ≤ m.natAbs)
    (a : ℂ) (ha : a ≠ 0) (hp : resonanceQuartic c ((m : ℝ)^2) = 0) :
    let x := (m : ℝ)^2
    let d := (m : ℂ)*Complex.I
    let t := pressureT c x
    let k := a*(d^2*stagedAxisB (c : ℂ))
    let σ := a*(2*d*stagedAxisA (c : ℂ) (-(d^2)))
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    ∃ (z : Fin 4 → ℂ) (k₂ σ₂ : ℂ) (q : DiskJetData SecondShapeJet),
      let κ := circularModalCurvature k k₂
      let τ := circularModalTorsion d k σ σ₂
      let w := circularPressureModalPitch c
      let U := q.rawCovariant 1 κ τ w (circularPressureModalCovariantU c) 0
      let V := q.rawCovariant 1 κ τ w (circularPressureModalCovariantV c) 1
      strengthSq z = s^2*pressureUnitSquaredCost c x ∧
        homogeneousComponent 2 U = 0 ∧ homogeneousComponent 2 V = 0 ∧
        homogeneousComponent 3 (q.rawMetric 1 κ τ w
          (circularPressureModalMetric c t-2*AmplitudeTwo.insertQuadraticDisk (cubicDiskForm z))) = 0 ∧
        homogeneousComponent 2 (q.rawJacobian 1 κ τ (circularPressureModalJacobian c)) = 0 ∧
        AmplitudeTwo.projectQuadraticDisk (homogeneousComponent 3 U) = 0 ∧
        AmplitudeTwo.projectQuadraticDisk (homogeneousComponent 3 V) = 0 := by
  intro x d t k σ s
  obtain ⟨z,k₂,σ₂,hNorm,hE₂,hEd,hEa⟩ := pressure_cubicUnitCost_attained_compatibility c m hm a ha hp
  have hE₁ : circularPressureSecondLinearModalRows c t d k σ 0 = 0 := by
    simp [circularPressureSecondLinearModalRows,k,σ,stagedAxisA,stagedAxisB]
    ring
  obtain ⟨h,Z,_,_,_,hU₂,hV₂,hS₃,hJ₂,hU₃,hV₃⟩ :=
    circularPressureSecondCubicStrength_completeJet c t d k k₂ σ σ₂ z hE₁ hE₂ hEd hEa
  let q := ((circularPressureSecondAmplitudeCubicShape c t d k k₂ σ σ₂ +
    freeBinormalData 1 h (AmplitudeTwo.angle d h)) + modalStrengthCorrection d z) +
      singleShapeTerm (diskAmplitudeAngle d) 2 (AmplitudeTwo.insertQuadraticDisk Z)
  exact ⟨z,k₂,σ₂,q,hNorm,hU₂,hV₂,hS₃,hJ₂,hU₃,hV₃⟩

end

end GarrenBoozer.Pressure
