import GarrenBoozer.Foundations.CompactTraceChain
import GarrenBoozer.NearAxis.QuadraticDiskExpansion
import GarrenBoozer.NearAxis.DiskTaylor
import GarrenBoozer.NearAxis.WeakTaylor
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

namespace GarrenBoozer.NearAxis

open MvPolynomial MeasureTheory Filter
open scoped Nat Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
local notation "Angle" => AddCircle (2*Real.pi)

noncomputable section

/-- The unit meridional direction at a poloidal angle. -/
def poloidalUnitDirection : C(Angle, Transverse) :=
  ⟨fun θ => ![Real.Angle.cos θ,Real.Angle.sin θ], by
    apply continuous_pi
    intro j
    fin_cases j
    · exact Real.Angle.continuous_cos
    · exact Real.Angle.continuous_sin⟩

/-- A quarter-turn of the poloidal angle gives the exact average of a
quadratic form on the unit circle. -/
theorem poloidalQuadratic_mean (a b c : ℝ) :
    (∫ θ : Angle, (a*Real.Angle.cos θ^2+b*Real.Angle.cos θ*Real.Angle.sin θ+
      c*Real.Angle.sin θ^2) ∂AddCircle.haarAddCircle) = (a+c)/2 := by
  let f : Angle → ℝ := fun θ => a*Real.Angle.cos θ^2+b*Real.Angle.cos θ*Real.Angle.sin θ+
    c*Real.Angle.sin θ^2
  let t : Angle := ((Real.pi/2 : ℝ) : Angle)
  change (∫ θ, f θ ∂AddCircle.haarAddCircle) = _
  have hc : Continuous f :=
    ((continuous_const.mul (Real.Angle.continuous_cos.pow 2)).add
      ((continuous_const.mul Real.Angle.continuous_cos).mul Real.Angle.continuous_sin)).add
      (continuous_const.mul (Real.Angle.continuous_sin.pow 2))
  have hi : Integrable f AddCircle.haarAddCircle :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht : Integrable (fun θ => f (θ+t)) AddCircle.haarAddCircle :=
    (hc.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPair : (fun θ => f θ+f (θ+t)) = fun _ => a+c := by
    funext θ
    let angle : Real.Angle := θ
    let quarterTurn : Real.Angle := ((Real.pi/2 : ℝ) : Real.Angle)
    change a*angle.cos^2+b*angle.cos*angle.sin+c*angle.sin^2+
      (a*(angle+quarterTurn).cos^2+b*(angle+quarterTurn).cos*(angle+quarterTurn).sin+
        c*(angle+quarterTurn).sin^2) = a+c
    dsimp only [quarterTurn]
    rw [Real.Angle.cos_add_pi_div_two,Real.Angle.sin_add_pi_div_two]
    have h := congrArg (fun x => (a+c)*x) (Real.Angle.cos_sq_add_sin_sq angle)
    linear_combination h
  have hSum := congrArg (fun g : Angle → ℝ => ∫ θ, g θ ∂AddCircle.haarAddCircle) hPair
  rw [integral_add hi ht, integral_add_right_eq_self f t] at hSum
  simpa [← two_mul,eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),mul_comm] using hSum

/-- The quadratic part of the actual disk Taylor polynomial is the
quadratic directional derivative with the factorial normalization. -/
theorem diskTaylor_quadratic_eval (β : Transverse → ℝ) (w : Transverse) :
    let p := diskTaylor β 2
    iteratedFDeriv ℝ 2 β 0 (fun _ => w) =
      2*(transverseCoefficient p 2 0*(w 0)^2+
        transverseCoefficient p 1 1*w 0*w 1+transverseCoefficient p 0 2*(w 1)^2) := by
  intro p
  let t (n : ℕ) : DiskPolynomial ℝ :=
    C ((n ! : ℝ)⁻¹)*multilinearDiagonalPolynomial n (iteratedFDeriv ℝ n β 0)
  have ht (n : ℕ) : (t n).IsHomogeneous n := (multilinearDiagonalPolynomial_homogeneous n _).C_mul _
  have hp : p = t 0+t 1+t 2 := by simp only [p,diskTaylor,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,t]
  have hPart : homogeneousComponent 2 p = t 2 := by
    rw [hp,map_add,map_add,homogeneousComponent_of_mem (ht 2),
      homogeneousComponent_eq_zero 2 _ ((ht 0).totalDegree_le.trans_lt (by decide)),
      homogeneousComponent_eq_zero 2 _ ((ht 1).totalDegree_le.trans_lt (by decide)),
      zero_add,zero_add,ite_eq_left rfl]
  have hU : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
  have hV : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
  let Q := C (transverseCoefficient p 2 0)*uPoly^2+C (transverseCoefficient p 1 1)*uPoly*vPoly+
    C (transverseCoefficient p 0 2)*vPoly^2
  have hQ : Q.IsHomogeneous 2 :=
    (((hU.pow 2).C_mul _).add ((hU.C_mul _).mul hV)).add ((hV.pow 2).C_mul _)
  have hLin : (C (transverseCoefficient p 1 0)*uPoly+C (transverseCoefficient p 0 1)*vPoly).IsHomogeneous 1 :=
    (hU.C_mul _).add (hV.C_mul _)
  have hP := congrArg (homogeneousComponent 2) (quadraticDisk_expansion p (diskTaylor_totalDegree β 2))
  change homogeneousComponent 2 p = homogeneousComponent 2
    (C (transverseCoefficient p 0 0)+(C (transverseCoefficient p 1 0)*uPoly+
      C (transverseCoefficient p 0 1)*vPoly)+Q) at hP
  rw [map_add,map_add,homogeneousComponent_of_mem hQ,
    homogeneousComponent_eq_zero 2 (C _) (by simp [totalDegree_C]),
    homogeneousComponent_eq_zero 2 _ (hLin.totalDegree_le.trans_lt (by decide)),
    zero_add,zero_add,hPart] at hP
  have hv := congrArg (eval w) hP
  simp only [Q,t,map_mul,eval_C,uPoly,vPoly,eval_multilinearDiagonalPolynomial] at hv
  norm_num at hv
  linarith

private def poloidalAverage : C(Angle, ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((fourierCoefficientCLM 0).restrictScalars ℝ)

private theorem poloidalAverage_eq_integral (f : C(Angle,ℂ)) :
    poloidalAverage f = (∫ θ, f θ ∂AddCircle.haarAddCircle).re := by
  change (fourierCoeff (f : Angle → ℂ) 0).re = _
  simp [fourierCoeff]

/-- The actual zero flux-surface mean implies the constant and radial
quadratic normalization of a finite Taylor jet. -/
theorem diskTaylor_quadratic_of_zero_poloidalMean {β : Transverse → ℝ}
    (hβ : ContDiffAt ℝ 2 β 0)
    (hMean : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (∫ θ : Angle, (β (r • poloidalUnitDirection θ) : ℂ)
        ∂AddCircle.haarAddCircle).re = 0) :
    transverseCoefficient (diskTaylor β 2) 0 0 = 0 ∧
      transverseCoefficient (diskTaylor β 2) 2 0+
      transverseCoefficient (diskTaylor β 2) 0 2 = 0 := by
  let E : ℝ →L[ℝ] C(Angle,Transverse) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight poloidalUnitDirection
  obtain ⟨s, hs, hβs⟩ := hβ.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let U := E ⁻¹' Metric.ball (0 : C(Angle,Transverse)) ε
  have hOpen : IsOpen U := Metric.isOpen_ball.preimage E.continuous
  have h0 : (0 : ℝ) ∈ U := by
    change E 0 ∈ Metric.ball 0 ε
    rw [map_zero]
    exact Metric.mem_ball_self hε
  let g := Complex.ofRealCLM ∘ β
  have hPoint (r : ℝ) (hr : r ∈ U) (θ : Angle) : ContDiffAt ℝ 2 g (E r θ) := by
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    apply (hβs.mono hball).contDiffAt
    apply Metric.isOpen_ball.mem_nhds
    have h : ‖E r‖ < ε := by
      change E r ∈ Metric.ball 0 ε at hr
      simpa only [Metric.mem_ball, dist_zero_right] using hr
    simpa only [Metric.mem_ball,dist_zero_right] using ((E r).norm_coe_le_norm θ).trans_lt h
  obtain ⟨F, hF, hEval⟩ := exists_contDiffOn_compactTrace_chain hOpen g E.contDiff.contDiffOn hPoint
  let y : ℝ → ℝ := poloidalAverage ∘ F
  have hF₀ := hF.contDiffAt (hOpen.mem_nhds h0)
  have hy : ContDiffAt ℝ 2 y 0 := poloidalAverage.contDiff.contDiffAt.comp 0 hF₀
  have hyZero : y =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
    filter_upwards [hMean,(nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (hOpen.mem_nhds h0)] with r hr hU
    change poloidalAverage (F r) = 0
    rw [poloidalAverage_eq_integral]
    have hEval' : (F r : Angle → ℂ) = fun θ => (β (r • poloidalUnitDirection θ) : ℂ) :=
      funext (hEval r hU)
    rwa [hEval']
  let p := ∑ k ∈ Finset.range 3, Polynomial.monomial k ((k ! : ℝ)⁻¹ * iteratedDeriv k y 0)
  have hp : p.natDegree ≤ 2 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hrem : (fun r : ℝ => y r-p.eval r) =o[𝓝[>] (0 : ℝ)] (fun r => r^2) := by
    simpa only [p,Polynomial.eval_finsetSum,Polynomial.eval_monomial,smul_eq_mul,mul_comm] using
      radialTaylor_littleO_of_contDiffAt hy
  have hp0 := polynomial_eq_zero_of_vanishing_radial_residual hp hrem hyZero
  have hy₀ : y 0 = 0 := by
    simpa [p,Finset.sum_range_succ,Polynomial.coeff_monomial] using
      congrArg (fun q : Polynomial ℝ => q.coeff 0) hp0
  have hy₂ : iteratedDeriv 2 y 0 = 0 := by
    have h := congrArg (fun q : Polynomial ℝ => q.coeff 2) hp0
    norm_num [p,Finset.sum_range_succ,Polynomial.coeff_monomial] at h
    linarith
  have hFConst : (F 0 : Angle → ℂ) = fun _ => (β 0 : ℂ) := by
    funext θ
    simpa [E,g] using hEval 0 h0 θ
  have hβ₀ : β 0 = 0 := by
    change poloidalAverage (F 0) = 0 at hy₀
    simpa [poloidalAverage_eq_integral,hFConst,Measure.real] using hy₀
  let H := iteratedFDeriv ℝ 2 F 0 (fun _ => 1)
  have hY : poloidalAverage H = 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv,
      poloidalAverage.iteratedFDeriv_comp_left hF₀ le_rfl] at hy₂
    exact hy₂
  have hH : (H : Angle → ℂ) = fun θ =>
      (iteratedFDeriv ℝ 2 β 0 (fun _ => poloidalUnitDirection θ) : ℂ) := by
    funext θ
    let ev : C(Angle,ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ θ
    let ray := fun r : ℝ => β (r • poloidalUnitDirection θ)
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (poloidalUnitDirection θ)
    have hRay : ContDiffAt ℝ 2 ray 0 := by
      have hβ' : ContDiffAt ℝ 2 β (L 0) := by simpa only [map_zero] using hβ
      exact hβ'.comp 0 L.contDiff.contDiffAt
    have hMem : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ U := hOpen.mem_nhds h0
    have hh : ev ∘ F =ᶠ[𝓝 (0 : ℝ)] Complex.ofRealCLM ∘ ray :=
      hMem.mono fun r hr => hEval r hr θ
    have h := (hh.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds
    rw [ev.iteratedFDeriv_comp_left hF₀ le_rfl,
      Complex.ofRealCLM.iteratedFDeriv_comp_left hRay le_rfl] at h
    change ev H = _
    rw [← iteratedDeriv_diskRay β (poloidalUnitDirection θ) 2 hβ,iteratedDeriv_eq_iteratedFDeriv]
    exact congrArg (fun v : ℝ [×2]→L[ℝ] ℂ => v (fun _ => 1)) h
  let a := transverseCoefficient (diskTaylor β 2) 2 0
  let b := transverseCoefficient (diskTaylor β 2) 1 1
  let c := transverseCoefficient (diskTaylor β 2) 0 2
  have hQ (θ : Angle) :
      iteratedFDeriv ℝ 2 β 0 (fun _ => poloidalUnitDirection θ) =
        2*(a*Real.Angle.cos θ^2+b*Real.Angle.cos θ*Real.Angle.sin θ+c*Real.Angle.sin θ^2) :=
    diskTaylor_quadratic_eval β (poloidalUnitDirection θ)
  refine ⟨?_,?_⟩
  · simpa only [transverseCoefficient,Finsupp.single_zero,add_zero,diskTaylor_coeff_zero] using hβ₀
  · rw [poloidalAverage_eq_integral,hH] at hY
    simp_rw [hQ,Complex.ofReal_mul,Complex.ofReal_ofNat] at hY
    rw [integral_const_mul] at hY
    let q : Angle → ℝ := fun θ =>
      a*Real.Angle.cos θ^2+b*Real.Angle.cos θ*Real.Angle.sin θ+c*Real.Angle.sin θ^2
    change (2*(∫ θ : Angle, (q θ : ℂ) ∂AddCircle.haarAddCircle)).re = 0 at hY
    rw [integral_complex_ofReal (f := q)] at hY
    have hM : (∫ θ, q θ ∂AddCircle.haarAddCircle) = (a+c)/2 := poloidalQuadratic_mean a b c
    norm_num [hM,Complex.mul_re] at hY
    change a+c = 0
    linarith

end

end GarrenBoozer.NearAxis
