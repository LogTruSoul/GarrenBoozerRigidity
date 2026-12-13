import GarrenBoozer.Generic.LinearPoloidalTrace

/-! The frequency trace of the transverse Jacobian correction. At the retained
degree a normal increment contracts against the base binormal axis coefficient. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [CommRing K]

private abbrev A (K : Type*) [CommRing K] := constantBaseFrequencies K

private theorem cross_coords {R : Type*} [CommRing R] (U V : ShapeVector R) :
    (U ⨯₃ V) 0 = U 1*V 2-U 2*V 1 ∧
    (U ⨯₃ V) 1 = U 2*V 0-U 0*V 2 ∧
    (U ⨯₃ V) 2 = U 0*V 1-U 1*V 0 := ⟨rfl,rfl,rfl⟩

/-- A longitudinal homogeneous correction of order `n+1` is invisible to
the retained order `n` of the Jacobian. -/
theorem rawJacobian_ignore_longitudinal {q r : DiskJetData K} {n : ℕ}
    (hq : q.VanishesBelow 1) (hr : r.VanishesBelow (n+1)) (hrX : r.shape 0 = 0) (hrY : r.shape 1 = 0)
    (L κ τ : K) (rhs : DiskPolynomial K) :
    homogeneousComponent n ((q+r).rawJacobian L κ τ rhs) = homogeneousComponent n (q.rawJacobian L κ τ rhs) := by
  let U := q.partial 0
  let V := q.partial 1
  let Φ := q.toroidalTangent L κ τ
  let Φ₁ := r.toroidalChange L κ τ
  let Zu := pderiv 0 (r.shape 2)
  let Zv := pderiv 1 (r.shape 2)
  let A := (U+![0,0,Zu]) ⨯₃ (V+![0,0,Zv])
  have hPart (j : Fin 2) : r.partial j = ![0,0,pderiv j (r.shape 2)] := by
    funext i
    fin_cases i <;> simp [DiskJetData.partial,hrX,hrY]
  have he : (q+r).rawJacobian L κ τ rhs-q.rawJacobian L κ τ rhs =
      (V 0*Φ 1-V 1*Φ 0)*Zu+(U 1*Φ 0-U 0*Φ 1)*Zv+A ⬝ᵥ Φ₁ := by
    rw [DiskJetData.rawJacobian,DiskJetData.rawJacobian,DiskJetData.partial_add,DiskJetData.partial_add,
      DiskJetData.toroidalTangent_add,hPart,hPart]
    change (A ⬝ᵥ (Φ+Φ₁)-rhs)-((U ⨯₃ V) ⬝ᵥ Φ-rhs) = _
    have hA : A = ![(U 1*(V 2+Zv)-(U 2+Zu)*V 1),((U 2+Zu)*V 0-U 0*(V 2+Zv)),
      (U 0*V 1-U 1*V 0)] := by
      obtain ⟨h0,h1,h2⟩ := cross_coords (U+![0,0,Zu]) (V+![0,0,Zv])
      funext i
      fin_cases i
      · change A 0 = U 1*(V 2+Zv)-(U 2+Zu)*V 1
        change A 0 = (U 1+0)*(V 2+Zv)-(U 2+Zu)*(V 1+0) at h0
        simpa only [add_zero] using h0
      · change A 1 = (U 2+Zu)*V 0-U 0*(V 2+Zv)
        change A 1 = (U 2+Zu)*(V 0+0)-(U 0+0)*(V 2+Zv) at h1
        simpa only [add_zero] using h1
      · change A 2 = U 0*V 1-U 1*V 0
        change A 2 = (U 0+0)*(V 1+0)-(U 1+0)*(V 0+0) at h2
        simpa only [add_zero] using h2
    obtain ⟨h0,h1,h2⟩ := cross_coords U V
    simp [hA,dotProduct,Fin.sum_univ_three,h0,h1,h2]
    ring
  have hΦ (i : Fin 3) (hi : i ≠ 2) : (Φ i).coeff 0 = 0 := by
    have hzero := hq.toroidalChange L κ τ i 0 (by simp)
    change ((![0,0,C L] : ShapeVector K) i+q.toroidalChange L κ τ i).coeff 0 = 0
    have hh : (![0,0,C L] : ShapeVector K) i = 0 := by fin_cases i <;> simp_all
    rw [hh,zero_add,hzero]
  have ha : (V 0*Φ 1-V 1*Φ 0).coeff 0 = 0 := by
    have hΦ₀ : constantCoeff (Φ 0) = 0 := hΦ 0 (by decide)
    have hΦ₁' : constantCoeff (Φ 1) = 0 := hΦ 1 (by decide)
    change constantCoeff (V 0*Φ 1-V 1*Φ 0) = 0
    simp [hΦ₀,hΦ₁']
  have hb : (U 1*Φ 0-U 0*Φ 1).coeff 0 = 0 := by
    have hΦ₀ : constantCoeff (Φ 0) = 0 := hΦ 0 (by decide)
    have hΦ₁' : constantCoeff (Φ 1) = 0 := hΦ 1 (by decide)
    change constantCoeff (U 1*Φ 0-U 0*Φ 1) = 0
    simp [hΦ₀,hΦ₁']
  have hHighOrd : VanishesBelow (n+1) (A ⬝ᵥ Φ₁) := by
    have ht := dot_vanishesBelow (n := 0) (fun i => vanishesBelow_zero (A i)) (hr.toroidalChange L κ τ)
    simpa only [Nat.zero_add] using ht
  have hHigh : homogeneousComponent n (A ⬝ᵥ Φ₁) = 0 := hHighOrd.homogeneousComponent_eq_zero (by omega)
  rw [← sub_eq_zero,← map_sub,he,map_add,map_add,hHigh,add_zero,
    homogeneousComponent_mul_of_order ((hr 2).1.pderiv 0),homogeneousComponent_mul_of_order ((hr 2).1.pderiv 1),
    ha,hb,map_zero,zero_mul,zero_mul,add_zero]

theorem diskFrequencyLinear_jacobian_normal_of_toroidal_order {n : ℕ}
    (e : ℤ) (q : DiskJetData (A K)) (L κ τ : A K) (rhs : DiskPolynomial (A K))
    (X : DiskPolynomial K) (hX : VanishesBelow (n+1) X)
    (hNormal : diskFrequencyLinear e (q.shape 0) = X)
    (hBinormal : diskFrequencyLinear e (q.shape 1) = 0)
    (hTangent : diskFrequencyLinear e (q.shape 2) = 0)
    (hPhi : VanishesBelow (n+1) (((fun i => diskFrequencyBase (q.partial 0 i)) ⨯₃
      (fun i => diskFrequencyBase (q.partial 1 i))) ⬝ᵥ (fun i => diskFrequencyLinear e (q.toroidalTangent L κ τ i))))
    (hU : (diskFrequencyBase (q.partial 0 1)).coeff 0 = 0)
    (b : K) (hV : (diskFrequencyBase (q.partial 1 1)).coeff 0 = b)
    (hΦ₁ : (diskFrequencyBase (q.toroidalTangent L κ τ 1)).coeff 0 = 0)
    (hΦ₂ : (diskFrequencyBase (q.toroidalTangent L κ τ 2)).coeff 0 = 1) :
    diskFrequencyLinear e (homogeneousComponent n (q.rawJacobian L κ τ rhs)) =
      MvPolynomial.C b*homogeneousComponent n (pderiv 0 X)-
        homogeneousComponent n (diskFrequencyLinear e rhs) := by
  let U : ShapeVector K := fun i => diskFrequencyBase (q.partial 0 i)
  let V : ShapeVector K := fun i => diskFrequencyBase (q.partial 1 i)
  let Φ : ShapeVector K := fun i => diskFrequencyBase (q.toroidalTangent L κ τ i)
  let Φ₁ : ShapeVector K := fun i => diskFrequencyLinear e (q.toroidalTangent L κ τ i)
  have hu (j : Fin 2) : diskFrequencyLinear e (q.partial j 0) = pderiv j X := by
    change diskFrequencyLinear e (pderiv j (q.shape 0)) = _
    rw [diskFrequencyLinear_pderiv,hNormal]
  have hv (j : Fin 2) : diskFrequencyLinear e (q.partial j 1) = 0 := by
    change diskFrequencyLinear e (pderiv j (q.shape 1)) = _
    rw [diskFrequencyLinear_pderiv,hBinormal,map_zero]
  have hz (j : Fin 2) : diskFrequencyLinear e (q.partial j 2) = 0 := by
    change diskFrequencyLinear e (pderiv j (q.shape 2)) = _
    rw [diskFrequencyLinear_pderiv,hTangent,map_zero]
  have hc : diskFrequencyLinear e ((q.partial 0 ⨯₃ q.partial 1) ⬝ᵥ q.toroidalTangent L κ τ) =
      (V 1*Φ 2-V 2*Φ 1)*pderiv 0 X+(U 2*Φ 1-U 1*Φ 2)*pderiv 1 X+(U ⨯₃ V) ⬝ᵥ Φ₁ := by
    obtain ⟨h0,h1,h2⟩ := cross_coords (q.partial 0) (q.partial 1)
    obtain ⟨H0,H1,H2⟩ := cross_coords U V
    have hb (p z : DiskPolynomial (A K)) : diskFrequencyBase (p-z) = diskFrequencyBase p-diskFrequencyBase z :=
      (diskFrequencyBase (K:=K)).toAddMonoidHom.map_sub p z
    simp only [dotProduct,Fin.sum_univ_three,h0,h1,h2,H0,H1,H2,
      map_add (diskFrequencyLinear (K:=K) e), map_sub (diskFrequencyLinear (K:=K) e),
      diskFrequencyLinear_mul, map_mul (diskFrequencyBase (K:=K)), hb,
      U,V,Φ,Φ₁,hu,hv,hz,zero_mul,mul_zero,add_zero,zero_add]
    ring
  have hh : homogeneousComponent n ((U ⨯₃ V) ⬝ᵥ Φ₁) = 0 :=
    hPhi.homogeneousComponent_eq_zero (by omega)
  have h₁ : (V 1*Φ 2-V 2*Φ 1).coeff 0 = b := by
    have hb : constantCoeff (V 1) = b := hV
    have hΦ₁' : constantCoeff (Φ 1) = 0 := hΦ₁
    have hΦ₂' : constantCoeff (Φ 2) = 1 := hΦ₂
    change constantCoeff (V 1*Φ 2-V 2*Φ 1) = b
    simp [hb,hΦ₁',hΦ₂']
  have h₂ : (U 2*Φ 1-U 1*Φ 2).coeff 0 = 0 := by
    have hb : constantCoeff (U 1) = 0 := hU
    have hΦ₁' : constantCoeff (Φ 1) = 0 := hΦ₁
    change constantCoeff (U 2*Φ 1-U 1*Φ 2) = 0
    simp [hb,hΦ₁']
  rw [diskFrequencyLinear_component,DiskJetData.rawJacobian,map_sub,hc,map_sub,map_add,map_add,hh,add_zero,
    homogeneousComponent_mul_of_order (hX.pderiv 0),homogeneousComponent_mul_of_order (hX.pderiv 1),
    h₁,h₂,map_zero,zero_mul,add_zero]

theorem diskFrequencyLinear_jacobian_normal {n : ℕ}
    (e : ℤ) (q : DiskJetData (A K)) (L κ τ : A K) (rhs : DiskPolynomial (A K))
    (X : DiskPolynomial K) (hX : VanishesBelow (n+1) X)
    (hNormal : diskFrequencyLinear e (q.shape 0) = X)
    (hBinormal : diskFrequencyLinear e (q.shape 1) = 0)
    (hTangent : diskFrequencyLinear e (q.shape 2) = 0)
    (hPhi : ∀ i, VanishesBelow (n+1) (diskFrequencyLinear e (q.toroidalTangent L κ τ i)))
    (hU : (diskFrequencyBase (q.partial 0 1)).coeff 0 = 0)
    (b : K) (hV : (diskFrequencyBase (q.partial 1 1)).coeff 0 = b)
    (hΦ₁ : (diskFrequencyBase (q.toroidalTangent L κ τ 1)).coeff 0 = 0)
    (hΦ₂ : (diskFrequencyBase (q.toroidalTangent L κ τ 2)).coeff 0 = 1) :
    diskFrequencyLinear e (homogeneousComponent n (q.rawJacobian L κ τ rhs)) =
      MvPolynomial.C b*homogeneousComponent n (pderiv 0 X)-
        homogeneousComponent n (diskFrequencyLinear e rhs) := by
  refine diskFrequencyLinear_jacobian_normal_of_toroidal_order e q L κ τ rhs X hX hNormal hBinormal hTangent
    ?_ hU b hV hΦ₁ hΦ₂
  simpa only [Nat.zero_add] using dot_vanishesBelow (n := 0)
    (fun i => vanishesBelow_zero (((fun j => diskFrequencyBase (q.partial 0 j)) ⨯₃
      (fun j => diskFrequencyBase (q.partial 1 j))) i)) hPhi

/-- On a planar jet only the longitudinal component of the toroidal variation
can enter the retained Jacobian. -/
theorem diskFrequencyLinear_jacobian_normal_planar {n : ℕ}
    (e : ℤ) (q : DiskJetData (A K)) (L κ τ : A K) (rhs : DiskPolynomial (A K))
    (X : DiskPolynomial K) (hX : VanishesBelow (n+1) X)
    (hNormal : diskFrequencyLinear e (q.shape 0) = X)
    (hBinormal : diskFrequencyLinear e (q.shape 1) = 0)
    (hTangent : q.shape 2 = 0)
    (hPhi : VanishesBelow (n+1) (diskFrequencyLinear e (q.toroidalTangent L κ τ 2)))
    (hU : (diskFrequencyBase (q.partial 0 1)).coeff 0 = 0)
    (b : K) (hV : (diskFrequencyBase (q.partial 1 1)).coeff 0 = b)
    (hΦ₁ : (diskFrequencyBase (q.toroidalTangent L κ τ 1)).coeff 0 = 0)
    (hΦ₂ : (diskFrequencyBase (q.toroidalTangent L κ τ 2)).coeff 0 = 1) :
    diskFrequencyLinear e (homogeneousComponent n (q.rawJacobian L κ τ rhs)) =
      MvPolynomial.C b*homogeneousComponent n (pderiv 0 X)-
        homogeneousComponent n (diskFrequencyLinear e rhs) := by
  refine diskFrequencyLinear_jacobian_normal_of_toroidal_order e q L κ τ rhs X hX hNormal hBinormal
    (by rw [hTangent,map_zero]) ?_ hU b hV hΦ₁ hΦ₂
  let U : ShapeVector K := fun i => diskFrequencyBase (q.partial 0 i)
  let V : ShapeVector K := fun i => diskFrequencyBase (q.partial 1 i)
  have hU₂ : U 2 = 0 := by
    change diskFrequencyBase (pderiv 0 (q.shape 2)) = _
    rw [hTangent,map_zero,map_zero]
  have hV₂ : V 2 = 0 := by
    change diskFrequencyBase (pderiv 1 (q.shape 2)) = _
    rw [hTangent,map_zero,map_zero]
  obtain ⟨h0,h1,h2⟩ := cross_coords U V
  change VanishesBelow (n+1) ((U ⨯₃ V) ⬝ᵥ (fun i => diskFrequencyLinear e (q.toroidalTangent L κ τ i)))
  simp only [dotProduct,Fin.sum_univ_three,h0,h1,h2,hU₂,hV₂,zero_mul,mul_zero,sub_self,zero_add]
  exact hPhi.mul_left _

theorem diskFrequencyLinear_toroidalTangent_order {n : ℕ}
    (e : ℤ) (q : DiskJetData (A K)) (L κ τ : A K)
    (hL : frequencyLinear e L = 0) (hκ : frequencyLinear e κ = 0) (hτ : frequencyLinear e τ = 0)
    (hq : ∀ i, VanishesBelow n (diskFrequencyLinear e (q.shape i)))
    (hD : ∀ i, VanishesBelow n (diskFrequencyLinear e (q.toroidal i))) (j : Fin 3) :
    VanishesBelow n (diskFrequencyLinear e (q.toroidalTangent L κ τ j)) := by
  have hL₀ : diskFrequencyLinear e (C L) = 0 := by rw [diskFrequencyLinear_scalar,hL,map_zero]
  have hLt : frequencyLinear e (L*τ) = 0 := by rw [frequencyLinear_mul,hL,hτ,mul_zero,mul_zero,add_zero]
  have hLk : frequencyLinear e (L*κ) = 0 := by rw [frequencyLinear_mul,hL,hκ,mul_zero,mul_zero,add_zero]
  have hProd (a : A K) (ha : frequencyLinear e a = 0) (i : Fin 3) :
      VanishesBelow n (diskFrequencyLinear e (C a*q.shape i)) := by
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,ha,map_zero,zero_mul,add_zero]
    exact (hq i).mul_left _
  have hAxis (i : Fin 3) : diskFrequencyLinear e ((![0,0,C L] : ShapeVector (A K)) i) = 0 := by
    fin_cases i
    · exact (diskFrequencyLinear e).map_zero
    · exact (diskFrequencyLinear e).map_zero
    · exact hL₀
  rw [DiskJetData.toroidalTangent, Pi.add_apply, map_add (diskFrequencyLinear (K:=K) e),hAxis,zero_add]
  fin_cases j
  · change VanishesBelow n (diskFrequencyLinear e (q.toroidal 0-C (L*τ)*q.shape 1+C (L*κ)*q.shape 2))
    rw [map_add (diskFrequencyLinear (K:=K) e), map_sub (diskFrequencyLinear (K:=K) e)]
    exact ((hD 0).sub (hProd (L*τ) hLt 1)).add (hProd (L*κ) hLk 2)
  · change VanishesBelow n (diskFrequencyLinear e (q.toroidal 1+C (L*τ)*q.shape 0))
    rw [map_add (diskFrequencyLinear (K:=K) e)]
    exact (hD 1).add (hProd (L*τ) hLt 0)
  · change VanishesBelow n (diskFrequencyLinear e (q.toroidal 2-C (L*κ)*q.shape 0))
    rw [map_sub (diskFrequencyLinear (K:=K) e)]
    exact (hD 2).sub (hProd (L*κ) hLk 0)

end

end GarrenBoozer.Generic
