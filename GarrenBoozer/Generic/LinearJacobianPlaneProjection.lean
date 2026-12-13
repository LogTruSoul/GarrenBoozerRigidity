import GarrenBoozer.Generic.LinearCurlLeibniz

/-! Order-two transverse Jacobian projection under a planar frequency
variation. The background may have a longitudinal quadratic offset. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K]

theorem diskFrequencyLinear_jacobian_two_of_planar (e : ℤ) (U V Φ : ShapeVector (constantBaseFrequencies K))
    (hBU : VanishesBelow 1 (diskFrequencyBase (U 2))) (hBV : VanishesBelow 1 (diskFrequencyBase (V 2)))
    (hEU : ∀ i, VanishesBelow 1 (diskFrequencyLinear e (U i)))
    (hEV : ∀ i, VanishesBelow 1 (diskFrequencyLinear e (V i)))
    (hUZ : diskFrequencyLinear e (U 2) = 0) (hVZ : diskFrequencyLinear e (V 2) = 0)
    (hΦB : ∀ i, i ≠ 2 → VanishesBelow 1 (diskFrequencyBase (Φ i)))
    (hΦE : ∀ i, i ≠ 2 → VanishesBelow 2 (diskFrequencyLinear e (Φ i)))
    (hΦ₂ : VanishesBelow 3 (diskFrequencyLinear e (Φ 2)))
    (hΦ₀ : (diskFrequencyBase (Φ 2)).coeff 0 = 1)
    (hC : VanishesBelow 2 (diskFrequencyLinear e (U 0*V 1-U 1*V 0))) :
    diskFrequencyLinear e (homogeneousComponent 2 ((U ⨯₃ V) ⬝ᵥ Φ)) =
      homogeneousComponent 2 (diskFrequencyLinear e (U 0*V 1-U 1*V 0)) := by
  let E := diskFrequencyLinear (K:=K) e
  let B := diskFrequencyBase (K:=K)
  let Cx := U ⨯₃ V
  have h0 : Cx 0 = U 1*V 2-U 2*V 1 := rfl
  have h1 : Cx 1 = U 2*V 0-U 0*V 2 := rfl
  have h2 : Cx 2 = U 0*V 1-U 1*V 0 := rfl
  have hB₀ : VanishesBelow 1 (B (Cx 0)) := by
    rw [h0,B.map_sub,B.map_mul,B.map_mul]
    rw [mul_comm (B (U 2))]
    exact (hBV.mul_left _).sub (hBU.mul_left _)
  have hB₁ : VanishesBelow 1 (B (Cx 1)) := by
    rw [h1,B.map_sub,B.map_mul,B.map_mul]
    rw [mul_comm (B (U 2))]
    exact (hBU.mul_left _).sub (hBV.mul_left _)
  have hE₀ : VanishesBelow 2 (E (Cx 0)) := by
    rw [h0,E.map_sub]
    change VanishesBelow 2 (diskFrequencyLinear e (U 1*V 2)-diskFrequencyLinear e (U 2*V 1))
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_mul,hUZ,hVZ,mul_zero,zero_mul,zero_add,add_zero]
    exact ((hEU 1).mul hBV).sub (hBU.mul (hEV 1))
  have hE₁ : VanishesBelow 2 (E (Cx 1)) := by
    rw [h1,E.map_sub]
    change VanishesBelow 2 (diskFrequencyLinear e (U 2*V 0)-diskFrequencyLinear e (U 0*V 2))
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_mul,hUZ,hVZ,mul_zero,zero_mul,zero_add,add_zero]
    exact (hBU.mul (hEV 0)).sub ((hEU 0).mul hBV)
  have hComp (i : Fin 3) (hi : i ≠ 2) (hBi : VanishesBelow 1 (B (Cx i))) (hEi : VanishesBelow 2 (E (Cx i))) :
      homogeneousComponent 2 (E (Cx i*Φ i)) = 0 := by
    change homogeneousComponent 2 (diskFrequencyLinear e (Cx i*Φ i)) = _
    rw [diskFrequencyLinear_mul,map_add]
    have hA := (hBi.mul (hΦE i hi)).homogeneousComponent_eq_zero (by decide : 2 < 1+2)
    have hB := (hEi.mul (hΦB i hi)).homogeneousComponent_eq_zero (by decide : 2 < 2+1)
    rw [hA,hB,add_zero]
  have hLast : homogeneousComponent 2 (E (Cx 2*Φ 2)) = homogeneousComponent 2 (E (Cx 2)) := by
    change homogeneousComponent 2 (diskFrequencyLinear e (Cx 2*Φ 2)) = _
    rw [diskFrequencyLinear_mul,map_add]
    have hh := (hΦ₂.mul_left (B (Cx 2))).homogeneousComponent_eq_zero (by decide : 2 < 3)
    rw [hh,zero_add,mul_comm,homogeneousComponent_mul_of_order (show VanishesBelow 2 (E (Cx 2)) from hC),hΦ₀,map_one,one_mul]
  rw [diskFrequencyLinear_component]
  change homogeneousComponent 2 (E (Cx ⬝ᵥ Φ)) = _
  simp only [dotProduct,Fin.sum_univ_three,map_add,hComp 0 (by decide) hB₀ hE₀,hComp 1 (by decide) hB₁ hE₁,
    hLast,zero_add] <;> rw [h2]

end

end GarrenBoozer.Generic
