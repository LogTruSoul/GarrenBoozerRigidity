import GarrenBoozer.Pressure.RawDoubledObstruction
import GarrenBoozer.Pressure.CubicDualNorm

namespace GarrenBoozer.Pressure

open NearAxis Coefficients

noncomputable section

theorem stagedDoubledColumns_torsionFirst (c x t : ℝ) :
    stagedDoubledColumns c x t 1 0 = stagedAxisB c := by
  norm_num [stagedDoubledColumns, entryPart, columnScale, columnScales, columnEntries,
    evalBivariate, evalInt, evalCoeffs, stagedAxisB]
  ring

private theorem forcedAmplitudeRows (d a b c : ℂ) (z : Fin 4 → ℂ)
    (ha : a = 0)
    (hb : b+stagedCubicStrengthResponse d z 1 = 0)
    (hc : c+stagedCubicStrengthResponse d z 2 = 0) :
    ∀ j : Fin 3, ![a,b,c] j+stagedCubicStrengthResponse d z j = 0 := by
  intro j
  fin_cases j
  · simpa [stagedCubicStrengthResponse] using ha
  · exact hb
  · exact hc

set_option maxHeartbeats 500000 in
/-- The squared poloidal RMS of the cubic strength coefficient in an actual
normalized modal jet is bounded below by the determinant and dual Gram
norm. The input polarization is kept at its given complex amplitude. -/
theorem pressure_strengthSq_bound_of_modal_rawRows (c t : ℝ) (m : ℤ) (hm : 2 ≤ m.natAbs)
    (k τ k₂ τ₂ σ σ₂ : ℂ) (z : Fin 4 → ℂ) (q : DiskJetData SecondShapeJet)
    (hkt : k ≠ 0 ∨ τ ≠ 0)
    (hLinear : stagedPressureLinearCompatible c ((m : ℝ)^2) t k τ)
    (hFirstRic : ((m : ℂ)*Complex.I)*σ+2*τ = 0)
    (hSecondRic : let d := (m : ℂ)*Complex.I
      d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle ((m : ℂ)*Complex.I) (q.shape i))
    (hLeading : modalShapeTruncate 1 q =
      circularPressureSecondLeadingShape ((m : ℂ)*Complex.I) k k₂ σ σ₂)
    (hQuad : circularPressureSecondActualQuadraticRows c ((m : ℂ)*Complex.I) k k₂ σ σ₂ q)
    (hCubic : circularPressureSecondActualCubicStrengthRows c t ((m : ℂ)*Complex.I) k k₂ σ σ₂ z q) :
    let x := (m : ℝ)^2
    let d := 2*((m : ℂ)*Complex.I)
    let M := stagedDoubledColumns c x t
    let u := fun j => Complex.ofRealHom (M 0 j)
    let v := fun j => Complex.ofRealHom (M 1 j)
    let F := fun j => (stagedPressureAmplitude c x k)^2 * Complex.ofRealHom (M 2 j)
    Complex.normSq (detThree ![u,v,F]) /
      (16*‖cubicCovector (pressureResponseCovector u v d x)‖^2) ≤ strengthSq z := by
  dsimp only []
  let x : ℝ := (m : ℝ)^2
  let d : ℂ := 2*((m : ℂ)*Complex.I)
  let M := stagedDoubledColumns c x t
  let u : Fin 3 → ℂ := fun j => Complex.ofRealHom (M 0 j)
  let v : Fin 3 → ℂ := fun j => Complex.ofRealHom (M 1 j)
  let a := stagedPressureAmplitude c x k
  let F : Fin 3 → ℂ := fun j => a^2*Complex.ofRealHom (M 2 j)
  obtain ⟨_, hE, hD, hA⟩ := circularPressureSecondModalStrengthRows c t ((m : ℂ)*Complex.I)
    k k₂ σ σ₂ z q hModal hLeading hQuad hCubic
  have hRaw := forcedAmplitudeRows d _ _ _ z hE hD hA
  obtain ⟨hT,hP,ha,hRows⟩ := circularPressure_twoAmplitude_stagedRows c t m hm k τ k₂ τ₂ σ σ₂
    (stagedCubicStrengthResponse d z) hkt hLinear hFirstRic hSecondRic hRaw
  change t = pressureT c x at hT
  change resonanceQuartic c x = 0 at hP
  change a ≠ 0 at ha
  have hxZ : 4 ≤ m^2 := by
    have h : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hm)
    norm_num at h
    exact h
  have hxCast : ((m^2 : ℤ) : ℝ) = x := by simp [x]
  have hx : 4 ≤ x := by
    rw [← hxCast]
    exact_mod_cast hxZ
  have hv : v 0 ≠ 0 := by
    change Complex.ofRealHom (stagedDoubledColumns c x t 1 0) ≠ 0
    rw [stagedDoubledColumns_torsionFirst]
    exact Complex.ofReal_ne_zero.mpr (pressure_torsion_coefficient_ne_zero c x hx hP)
  have hM : detThree M ≠ 0 := by
    change detThree (stagedDoubledColumns c x t) ≠ 0
    rw [hT,← hxCast]
    apply staged_doubledMode_determinant_nonzero c (m^2) hxZ
    rwa [hxCast]
  have hdet : detThree ![u,v,F] ≠ 0 := by
    have he : detThree ![u,v,F] = a^2*Complex.ofRealHom (detThree M) := detThree_cast_scaledLast M (a^2)
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ ha) (Complex.ofReal_ne_zero.mpr hM)
  have hd : d^2 = -4*(x : ℂ) := by
    dsimp [d,x]
    rw [mul_pow,mul_pow,Complex.I_sq]
    push_cast
    ring
  have hd₀ : d ≠ 0 := by
    intro h
    have hx₀ : (x : ℂ) = 0 := by rw [h,zero_pow (by decide : 2 ≠ 0)] at hd; linear_combination hd / 4
    exact (ne_of_gt (by linarith : 0 < x)) (Complex.ofReal_eq_zero.mp hx₀)
  have h36 : 36*(x : ℂ)-4 ≠ 0 := by
    exact_mod_cast (show (36 : ℝ)*x-4 ≠ 0 by linarith)
  obtain ⟨w,_,hw,hmin⟩ := staged_cubic_strength_minimum u v F d x hd hd₀ h36 hv hdet
  exact hw ▸ hmin z ⟨k₂,τ₂,hRows⟩

/-- Compare the measured cubic RMS in the doubled modal jet with the
exact unit-displacement cost used in the global root comparison. -/
theorem pressure_strengthSq_unitBound_of_modal_rawRows (c t : ℝ) (m : ℤ) (hm : 2 ≤ m.natAbs)
    (k τ k₂ τ₂ σ σ₂ : ℂ) (z : Fin 4 → ℂ) (q : DiskJetData SecondShapeJet)
    (hkt : k ≠ 0 ∨ τ ≠ 0)
    (hLinear : stagedPressureLinearCompatible c ((m : ℝ)^2) t k τ)
    (hFirstRic : ((m : ℂ)*Complex.I)*σ+2*τ = 0)
    (hSecondRic : let d := (m : ℂ)*Complex.I
      d*σ₂+τ₂+d*k*σ+(σ^2+4*k^2)/6 = 0)
    (hModal : ∀ i, q.toroidal i = diskAmplitudeAngle ((m : ℂ)*Complex.I) (q.shape i))
    (hLeading : modalShapeTruncate 1 q =
      circularPressureSecondLeadingShape ((m : ℂ)*Complex.I) k k₂ σ σ₂)
    (hQuad : circularPressureSecondActualQuadraticRows c ((m : ℂ)*Complex.I) k k₂ σ σ₂ q)
    (hCubic : circularPressureSecondActualCubicStrengthRows c t ((m : ℂ)*Complex.I) k k₂ σ σ₂ z q) :
    let x := (m : ℝ)^2
    let a := stagedPressureAmplitude c x k
    let s := Complex.normSq a*x*(x*(stagedAxisB c)^2+(stagedAxisA c x)^2)/(x-1)^2
    s^2*pressureUnitSquaredCost c x ≤ strengthSq z := by
  intro x a s
  have hZ : (2 : ℤ)^2 ≤ m^2 := Int.natAbs_le_iff_sq_le.mp (by simpa using hm)
  have hx : 4 ≤ x := by
    change 4 ≤ (m : ℝ)^2
    exact_mod_cast (show (4 : ℤ) ≤ m^2 by simpa using hZ)
  obtain ⟨hT,hP⟩ := (staged_pressure_linear_resonance_iff c x t hx).mp ⟨k,τ,hkt,hLinear⟩
  subst t
  let d := 2*((m : ℂ)*Complex.I)
  have hRe : d.re = 0 := by simp [d,Complex.mul_re]
  have hIm : d.im^2 = 4*x := by
    simp [d,x,Complex.mul_im]
    ring
  exact (pressureStagedResponseSquaredCost_eq c x d a hx hP hRe hIm).ge.trans
    (pressure_strengthSq_bound_of_modal_rawRows c (pressureT c x) m hm k τ k₂ τ₂ σ σ₂ z q
      hkt hLinear hFirstRic hSecondRic hModal hLeading hQuad hCubic)

end

end GarrenBoozer.Pressure
