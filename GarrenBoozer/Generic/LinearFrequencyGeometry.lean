import GarrenBoozer.Generic.LinearPoloidalTrace

/-! Componentwise frequency variation of the disk field-line tangent. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [CommRing K]

private abbrev A (K : Type*) [CommRing K] := constantBaseFrequencies K

def frequencyDiskRotation (p : DiskPolynomial K) : DiskPolynomial K := uPoly*pderiv 1 p-vPoly*pderiv 0 p

theorem frequencyDiskRotation_order {p : DiskPolynomial K} {n : ℕ} (hp : VanishesBelow n p) :
    VanishesBelow n (frequencyDiskRotation p) := by
  cases n with
  | zero => exact vanishesBelow_zero _
  | succ n =>
    have hu := vanishesBelow_of_homogeneous (isHomogeneous_X (R:=K) (0:Fin 2))
    have hv := vanishesBelow_of_homogeneous (isHomogeneous_X (R:=K) (1:Fin 2))
    simpa only [frequencyDiskRotation,Nat.one_add] using (hu.mul (hp.pderiv 1)).sub (hv.mul (hp.pderiv 0))

theorem diskFrequencyLinear_fieldLine_components (e : ℤ) (q : DiskJetData (A K)) (κ τ : A K)
    (p : DiskPolynomial (A K)) (hκ : frequencyLinear e κ = 0) (hτ : frequencyLinear e τ = 0)
    (hp : diskFrequencyLinear e p = 0) :
    let D := q.fieldLine 1 κ τ p
    let dv := fun i => diskFrequencyLinear e (q.toroidal i)
    let X := fun i => diskFrequencyLinear e (q.shape i)
    let P := diskFrequencyBase p
    let K₀ := C (frequencyBase κ)
    let T₀ := C (frequencyBase τ)
    diskFrequencyLinear e (D 0) = (dv 0-T₀*X 1+K₀*X 2)+P*frequencyDiskRotation (X 0) ∧
    diskFrequencyLinear e (D 1) = (dv 1+T₀*X 0)+P*frequencyDiskRotation (X 1) ∧
    diskFrequencyLinear e (D 2) = (dv 2-K₀*X 0)+P*frequencyDiskRotation (X 2) := by
  intro D dv X P K₀ T₀
  let f := diskFrequencyLinear (K:=K) e
  have hconst (a : A K) (ha : frequencyLinear e a = 0) (q : DiskPolynomial (A K)) :
      f (C a*q) = C (frequencyBase a)*f q := by
    dsimp only [f]
    rw [diskFrequencyLinear_mul,diskFrequencyBase_C,diskFrequencyLinear_scalar,ha,map_zero,zero_mul,add_zero]
  have hP (i : Fin 3) : f (p*(uPoly*q.partial 1 i-vPoly*q.partial 0 i)) = P*frequencyDiskRotation (X i) := by
    change diskFrequencyLinear e (p*(uPoly*pderiv 1 (q.shape i)-vPoly*pderiv 0 (q.shape i))) = _
    rw [diskFrequencyLinear_mul,hp,zero_mul,add_zero,diskFrequencyLinear_angular]
    rfl
  have hline (i : Fin 3) : f (D i) = f (q.toroidalChange 1 κ τ i)+P*frequencyDiskRotation (X i) := by
    have h₁ : frequencyLinear e (1 : A K) = 0 := LinearDegreeLE.one (e-1) e (by omega)
    have hZ : f ((![0,0,C 1] : ShapeVector (A K)) i) = 0 := by
      fin_cases i
      · exact f.map_zero
      · exact f.map_zero
      · change diskFrequencyLinear e (MvPolynomial.C 1) = _
        rw [diskFrequencyLinear_scalar,h₁,map_zero]
    have hs : f (q.fieldLineChange 1 κ τ p i) = f (q.toroidalChange 1 κ τ i)+P*frequencyDiskRotation (X i) := by
      rw [DiskJetData.fieldLineChange,f.map_add,hP]
    have hdef : D = (![0,0,C 1] : ShapeVector (A K))+q.fieldLineChange 1 κ τ p := rfl
    rw [hdef,Pi.add_apply,f.map_add,hZ,hs,zero_add]
  change (f (D 0) = _) ∧ (f (D 1) = _) ∧ (f (D 2) = _)
  rw [hline 0,hline 1,hline 2]
  have hT₀ : f (q.toroidalChange 1 κ τ 0) = dv 0-T₀*X 1+K₀*X 2 := by
    change f (q.toroidal 0-C (1*τ)*q.shape 1+C (1*κ)*q.shape 2) = _
    rw [one_mul,one_mul,f.map_add, f.map_sub,hconst τ hτ,hconst κ hκ]
  have hT₁ : f (q.toroidalChange 1 κ τ 1) = dv 1+T₀*X 0 := by
    change f (q.toroidal 1+C (1*τ)*q.shape 0) = _
    rw [one_mul,f.map_add,hconst τ hτ]
  have hT₂ : f (q.toroidalChange 1 κ τ 2) = dv 2-K₀*X 0 := by
    change f (q.toroidal 2-C (1*κ)*q.shape 0) = _
    rw [one_mul,f.map_sub,hconst κ hκ]
  rw [hT₀,hT₁,hT₂]
  exact ⟨rfl,rfl,rfl⟩

/-- In the leading transverse degree of a shape variation, the covariant
response uses the axis partial derivatives and the linear base tangent. -/
theorem diskFrequencyLinear_covariant_degree {n : ℕ} (e : ℤ) (q : DiskJetData (A K))
    (κ τ : A K) (p rhs : DiskPolynomial (A K)) (j : Fin 2)
    (hShape : ∀ i, (diskFrequencyLinear e (q.shape i)).IsHomogeneous (n+1))
    (hTangent : diskFrequencyLinear e (q.shape 2) = 0)
    (hPhi : ∀ i, VanishesBelow (n+1) (diskFrequencyLinear e (q.fieldLine 1 κ τ p i)))
    (hrhs : diskFrequencyLinear e rhs = 0) :
    let D := q.fieldLine 1 κ τ p
    let R := fun i => C ((diskFrequencyBase (q.partial j i)).coeff 0)*
      homogeneousComponent (n+1) (diskFrequencyLinear e (D i))
    let S := fun i => homogeneousComponent 1 (diskFrequencyBase (D i))*
      pderiv j (diskFrequencyLinear e (q.shape i))
    diskFrequencyLinear e (homogeneousComponent (n+1) (q.rawCovariant 1 κ τ p rhs j)) =
      R 0+R 1+R 2+S 0+S 1 := by
  intro D R S
  have hP (i : Fin 3) : (pderiv j (diskFrequencyLinear e (q.shape i))).IsHomogeneous n := by
    have h : homogeneousComponent n (pderiv j (diskFrequencyLinear e (q.shape i))) =
        pderiv j (diskFrequencyLinear e (q.shape i)) := by
      rw [homogeneousComponent_pderiv,homogeneousComponent_eq_self (hShape i)]
    rw [← h]
    exact homogeneousComponent_isHomogeneous _ _
  have he : diskFrequencyLinear e (D ⬝ᵥ q.partial j) =
      ∑ i, (diskFrequencyBase (D i)*pderiv j (diskFrequencyLinear e (q.shape i))+
        diskFrequencyBase (q.partial j i)*diskFrequencyLinear e (D i)) := by
    simp only [dotProduct,map_sum (diskFrequencyLinear (K:=K) e),diskFrequencyLinear_mul,
      show ∀ i, diskFrequencyLinear e (q.partial j i) = _ from fun i => diskFrequencyLinear_pderiv _ _ _]
    exact Finset.sum_congr rfl (fun i _ => congrArg (diskFrequencyBase (D i)*
      pderiv j (diskFrequencyLinear e (q.shape i))+·) (mul_comm _ _))
  rw [diskFrequencyLinear_component]
  change homogeneousComponent (n+1) (diskFrequencyLinear e (D ⬝ᵥ q.partial j-rhs)) = _
  rw [map_sub (diskFrequencyLinear (K:=K) e),hrhs,sub_zero,he,map_sum]
  have h (i : Fin 3) : homogeneousComponent (n+1)
      (diskFrequencyBase (D i)*pderiv j (diskFrequencyLinear e (q.shape i))+
        diskFrequencyBase (q.partial j i)*diskFrequencyLinear e (D i)) = S i+R i := by
    rw [map_add, Nat.add_comm n 1,
      homogeneousComponent_mul_of_homogeneous (hP i),Nat.add_comm 1 n,
      homogeneousComponent_mul_of_order (hPhi i)]
  simp only [h,Fin.sum_univ_three]
  have hz : S 2 = 0 := by simp [S,hTangent]
  rw [hz,zero_add]
  ring

end

end GarrenBoozer.Generic
