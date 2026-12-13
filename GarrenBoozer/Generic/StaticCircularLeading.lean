import GarrenBoozer.NearAxis.LeadingEllipse
import GarrenBoozer.NearAxis.LeadingRiccati
import GarrenBoozer.NearAxis.ClosedCovariantRows

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

private theorem leadingEllipse_sub_vanishesBelow {p r : DiskPolynomial ℝ}
    (hp : VanishesBelow 1 p) (he : homogeneousComponent 1 p = r) : VanishesBelow 2 (p-r) := by
  intro j hj
  rw [coeff_sub, ← he]
  by_cases hDegree : j.degree = 1
  · simp [coeff_homogeneousComponent, hDegree]
  · have h₀ : j.degree < 1 := by omega
    simp [coeff_homogeneousComponent, hDegree, hp j h₀]

/-- The static circular leading ellipse and on-axis pitch forced by
the geometric Taylor rows. The reference tilt is the prescribed zero
tilt, and the angular parametrization has unit speed. -/
theorem staticCircularLeading_of_rows (q : DiskJetData ℝ) (hq : q.VanishesBelow 1)
    (hStatic : q.toroidal = 0) (a w β I₂ : ℝ)
    (pitch J S A C₀ : DiskPolynomial ℝ)
    (hW : pitch.coeff 0 = w) (hJ₀ : J.coeff 0 = 1)
    (hS₁ : homogeneousComponent 1 S = -(C (2*a)*uPoly))
    (hA₀ : A.coeff 0 = 0) (hC₀ : C₀.coeff 0 = 0)
    (hA₁ : homogeneousComponent 1 A = C β*uPoly-C I₂*vPoly)
    (hC₁ : homogeneousComponent 1 C₀ = C β*vPoly+C I₂*uPoly)
    (hTilt : (q.partial 0 1).coeff 0 = 0)
    (hJ : JetEq 2 (q.rawJacobian 1 1 0 J) 0)
    (hS : JetEq 3 (q.rawMetric 1 1 0 pitch S) 0)
    (hA : JetEq 2 (q.rawCovariant 1 1 0 pitch A 0) 0)
    (hC : JetEq 2 (q.rawCovariant 1 1 0 pitch C₀ 1) 0) :
    a ≠ 0 ∧ w*(1+a^4) = 2*a^2*I₂ ∧
    ∃ r : DiskJetData ℝ, r.VanishesBelow 2 ∧ r.toroidal = 0 ∧
      q = leadingPlanarEllipse a 0 a⁻¹ 0 0 0+r := by
  have hconstant {n : ℕ} {p : DiskPolynomial ℝ} (h : JetEq n p 0) : p.coeff 0 = 0 := by
    simpa using h 0 (by simp)
  have hdegreeOne {n : ℕ} {p : DiskPolynomial ℝ} (hn : 1 ≤ n) (h : JetEq n p 0) :
      homogeneousComponent 1 p = 0 := by
    rw [h.homogeneous_eq hn,map_zero]
  have hZ := leadingLongitudinal_of_rawRows q hq 1 1 0 pitch A C₀ one_ne_zero hA₀ hC₀
    (hconstant hA) (hconstant hC)
  have hZφ : homogeneousComponent 1 (q.toroidal 2) = 0 := by simp [hStatic]
  have hS₁' : homogeneousComponent 1 S = -(C (2*(1 : ℝ)^2*a)*uPoly) := by
    simpa only [one_pow,mul_one] using hS₁
  have hX' := leadingNormal_of_rawMetric q hq 1 1 0 a pitch S (by norm_num)
    hZ hZφ hS₁' (hdegreeOne (by decide) hS)
  have hX : homogeneousComponent 1 (q.shape 0) = C a*uPoly := by
    simpa only [div_one] using hX'
  obtain ⟨ha,hY'⟩ := leadingBinormal_of_rawJacobian q hq a 1 1 0 J one_ne_zero
    hX hJ₀ (hconstant hJ)
  have hY : homogeneousComponent 1 (q.shape 1) = C a⁻¹*vPoly := by
    simpa only [hTilt,mul_zero,zero_div,map_zero,zero_mul,zero_add,one_div] using hY'
  let e := leadingPlanarEllipse a 0 a⁻¹ 0 0 0
  let r : DiskJetData ℝ := ⟨fun i => q.shape i-e.shape i,0⟩
  have hE : e.toroidal = 0 := by
    funext i
    fin_cases i <;> simp [e,leadingPlanarEllipse]
  have hr : r.VanishesBelow 2 := by
    intro i
    refine ⟨?_,VanishesBelow.zero 2⟩
    fin_cases i
    · exact leadingEllipse_sub_vanishesBelow (hq 0).1 hX
    · simpa [r,e,leadingPlanarEllipse] using
        leadingEllipse_sub_vanishesBelow (hq 1).1 hY
    · exact leadingEllipse_sub_vanishesBelow (hq 2).1 hZ
  have he : q = e+r := by
    apply congrArg₂ DiskJetData.mk
    · funext i
      change q.shape i = e.shape i+(q.shape i-e.shape i)
      abel
    · simp [hStatic,hE,r]
  have hRows :
      homogeneousComponent 1 ((e+r).rawCovariant 1 1 0 pitch A 0) = 0 ∧
      homogeneousComponent 1 ((e+r).rawCovariant 1 1 0 pitch C₀ 1) = 0 := by
    rw [← he]
    exact ⟨hdegreeOne (by decide) hA,hdegreeOne (by decide) hC⟩
  have hEq := leadingRiccati_of_rawCovariants a a⁻¹ 0 0 0 0 w 1 1 0 β I₂ 1 r hr
    (mul_inv_cancel₀ ha) pitch A C₀ hW (by simpa using hA₁) (by simpa using hC₁)
    (by simpa [e] using hRows)
  refine ⟨ha,?_,r,hr,rfl,he⟩
  simpa using (sub_eq_zero.mp (by simpa using hEq : w*(1+a^4)-2*a^2*I₂ = 0))

end

end GarrenBoozer.Generic
