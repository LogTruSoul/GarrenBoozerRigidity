import GarrenBoozer.Generic.LinearSymbolDegree

/-! Laurent coefficient extraction through the disk polynomials of the shared
near-axis recurrence. In particular the extraction is a derivation over the
constant shape, so only one first variation enters each product. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [CommRing K]

def frequencyBaseHom : constantBaseFrequencies K →+* K where
  toFun := frequencyBase
  map_zero' := congrArg TrivSqZeroExt.fst ((frequencyTrace 0).map_zero)
  map_one' := congrArg TrivSqZeroExt.fst ((frequencyTrace 0).map_one)
  map_add' a b := congrArg TrivSqZeroExt.fst ((frequencyTrace 0).map_add a b)
  map_mul' a b := congrArg TrivSqZeroExt.fst ((frequencyTrace 0).map_mul a b)

def frequencyLinearHom (e : ℤ) : constantBaseFrequencies K →+ K where
  toFun := frequencyLinear e
  map_zero' := congrArg TrivSqZeroExt.snd ((frequencyTrace e).map_zero)
  map_add' := frequencyLinear_add e

def diskFrequencyBase : DiskPolynomial (constantBaseFrequencies K) →+* DiskPolynomial K :=
  MvPolynomial.map frequencyBaseHom

def diskFrequencyLinear (e : ℤ) : DiskPolynomial (constantBaseFrequencies K) →+ DiskPolynomial K where
  toFun := AddMonoidAlgebra.map (frequencyLinearHom e)
  map_zero' := by
    apply MvPolynomial.ext
    intro d
    simp [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
  map_add' p q := by
    apply MvPolynomial.ext
    intro d
    simp [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem coeff_diskFrequencyBase (p : DiskPolynomial (constantBaseFrequencies K)) (d : Fin 2 →₀ ℕ) :
    (diskFrequencyBase p).coeff d = frequencyBase (p.coeff d) := MvPolynomial.coeff_map _ _ _

theorem coeff_diskFrequencyLinear (p : DiskPolynomial (constantBaseFrequencies K)) (d : Fin 2 →₀ ℕ) (e : ℤ) :
    (diskFrequencyLinear e p).coeff d = frequencyLinear e (p.coeff d) := by
  simp only [diskFrequencyLinear, AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
  rfl

theorem diskFrequencyLinear_mul (p q : DiskPolynomial (constantBaseFrequencies K)) (e : ℤ) :
    diskFrequencyLinear e (p*q) = diskFrequencyBase p*diskFrequencyLinear e q+
      diskFrequencyLinear e p*diskFrequencyBase q := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_diskFrequencyLinear, MvPolynomial.coeff_mul]
  change frequencyLinearHom e (∑ a ∈ Finset.antidiagonal d, p.coeff a.1*q.coeff a.2) = _
  simp only [map_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul,
    coeff_diskFrequencyBase, coeff_diskFrequencyLinear]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change frequencyLinear e (p.coeff i.1*q.coeff i.2) = _
  rw [frequencyLinear_mul]
  ring

theorem diskFrequencyLinear_component (p : DiskPolynomial (constantBaseFrequencies K)) (e : ℤ) (n : ℕ) :
    diskFrequencyLinear e (homogeneousComponent n p) = homogeneousComponent n (diskFrequencyLinear e p) := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_diskFrequencyLinear, coeff_homogeneousComponent]
  by_cases h : d.degree = n
  · simp [h]
  · simp [h, ← show (frequencyLinearHom (K := K) e : constantBaseFrequencies K → K) = frequencyLinear e from rfl]

theorem diskFrequencyLinear_scalar (a : constantBaseFrequencies K) (e : ℤ) :
    diskFrequencyLinear e (MvPolynomial.C a) = MvPolynomial.C (frequencyLinear e a) := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_diskFrequencyLinear, coeff_C]
  by_cases h : d = 0
  · simp [h]
  · have h0 : frequencyLinear (K := K) e 0 = 0 := (frequencyLinearHom e).map_zero
    rw [ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm h),h0]

theorem diskFrequencyLinear_pderiv (p : DiskPolynomial (constantBaseFrequencies K)) (e : ℤ) (i : Fin 2) :
    diskFrequencyLinear e (pderiv i p) = pderiv i (diskFrequencyLinear e p) := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_diskFrequencyLinear, coeff_pderiv, frequencyLinear_mul]
  have hb : frequencyBase ((d i : constantBaseFrequencies K)+1) = (d i : K)+1 := by
    let f : constantBaseFrequencies K →+* K := frequencyBaseHom
    change f ((d i : constantBaseFrequencies K)+1) = _
    rw [f.map_add (d i) 1, map_natCast f (d i), f.map_one]
  have hl : frequencyLinear e ((d i : constantBaseFrequencies K)+1) = 0 := by
    apply LinearDegreeLE.add (LinearDegreeLE.nat (e-1) (d i)) (LinearDegreeLE.one (e-1))
    omega
  rw [hb,hl,mul_zero,zero_add,mul_comm]

theorem diskFrequencyLinear_angle (p : DiskPolynomial (constantBaseFrequencies K)) (e : ℤ) (s : K) :
    diskFrequencyLinear e (AddMonoidAlgebra.map (constantBaseFrequencyAngle s) p) =
      MvPolynomial.C s*diskFrequencyLinear (e-1) p := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_diskFrequencyLinear, AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply, coeff_C_mul]
  exact congrArg TrivSqZeroExt.snd (frequencyTrace_angle s (p.coeff d) e)

theorem DiskFrequencyLE.linear_eq_zero {p : DiskPolynomial (constantBaseFrequencies K)} {n e : ℤ}
    (hp : DiskFrequencyLE n p) (he : n < e) : diskFrequencyLinear e p = 0 := by
  apply MvPolynomial.ext
  intro d
  simpa only [coeff_diskFrequencyLinear, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hp d e he

theorem diskFrequencyBase_C (a : constantBaseFrequencies K) :
    diskFrequencyBase (MvPolynomial.C a) = MvPolynomial.C (frequencyBase a) := by
  simp only [diskFrequencyBase, MvPolynomial.map_C]
  rfl

theorem diskFrequencyBase_X (i : Fin 2) :
    diskFrequencyBase (X (R := constantBaseFrequencies K) i) = X i :=
  MvPolynomial.map_X _ _

theorem diskFrequencyLinear_X (e : ℤ) (i : Fin 2) :
    diskFrequencyLinear e (X (R := constantBaseFrequencies K) i) = 0 :=
  (DiskFrequencyLE.X (K := K) (e-1) i).linear_eq_zero (by omega)

theorem diskFrequencyLinear_const (e : ℤ) (a : K) :
    diskFrequencyLinear e (MvPolynomial.C (constantBaseFrequencyOfScalar a)) = 0 := by
  rw [diskFrequencyLinear_scalar]
  have h := congrArg TrivSqZeroExt.snd (frequencyTrace_scalar a e)
  change frequencyLinear e (constantBaseFrequencyOfScalar a) = 0 at h
  rw [h,map_zero]

theorem diskFrequencyBase_pderiv (p : DiskPolynomial (constantBaseFrequencies K)) (i : Fin 2) :
    diskFrequencyBase (pderiv i p) = pderiv i (diskFrequencyBase p) := by
  unfold diskFrequencyBase
  apply MvPolynomial.ext
  intro d
  simp only [MvPolynomial.coeff_map, coeff_pderiv]
  let f : constantBaseFrequencies K →+* K := frequencyBaseHom
  have h : f ((d i : constantBaseFrequencies K)+1) = (d i:K)+1 := by
    rw [f.map_add (d i) 1, map_natCast f (d i), f.map_one]
  change f ((p.coeff (d+Finsupp.single i 1))*((d i : constantBaseFrequencies K)+1)) = _
  rw [f.map_mul,h]

theorem diskFrequencyLinear_angular (p : DiskPolynomial (constantBaseFrequencies K)) (e : ℤ) :
    diskFrequencyLinear e (uPoly*pderiv 1 p-vPoly*pderiv 0 p) =
      uPoly*pderiv 1 (diskFrequencyLinear e p)-vPoly*pderiv 0 (diskFrequencyLinear e p) := by
  simp [uPoly,vPoly,diskFrequencyLinear_mul,diskFrequencyLinear_pderiv,diskFrequencyLinear_X,diskFrequencyBase_X]

theorem diskFrequencyLinear_monomial (e : ℤ) (d : Fin 2 →₀ ℕ) (a : constantBaseFrequencies K) :
    diskFrequencyLinear e (monomial d a) = monomial d (frequencyLinear e a) := by
  apply MvPolynomial.ext
  intro j
  simp only [coeff_diskFrequencyLinear, coeff_monomial]
  have h0 : frequencyLinear (K := K) e 0 = 0 := (frequencyLinearHom e).map_zero
  by_cases h : d = j <;> simp [h,h0]

theorem diskFrequencyLinear_primitive (e : ℤ) (h : ℕ → K)
    (p : DiskPolynomial (constantBaseFrequencies K)) :
    diskFrequencyLinear e (primitiveVWith (constantBaseFrequencyOfScalar ∘ h) p) =
      primitiveVWith h (diskFrequencyLinear e p) := by
  have hF (a : K) : frequencyBase (constantBaseFrequencyOfScalar a) = a :=
    congrArg TrivSqZeroExt.fst (frequencyTrace_scalar a (0:ℤ))
  have hL (a : K) : frequencyLinear e (constantBaseFrequencyOfScalar a) = 0 :=
    congrArg TrivSqZeroExt.snd (frequencyTrace_scalar a e)
  unfold primitiveVWith
  simp only [map_sum,diskFrequencyLinear_monomial,Function.comp_apply,frequencyLinear_mul,hF,hL,mul_zero,
    zero_add,coeff_diskFrequencyLinear]
  simp only [mul_comm]
  symm
  have hSub : (diskFrequencyLinear e p).support ⊆ p.support := by
    intro d hd
    by_contra hNo
    have h0 := MvPolynomial.notMem_support_iff.mp hNo
    have h1 : frequencyLinear (K := K) e 0 = 0 := (frequencyLinearHom e).map_zero
    exact MvPolynomial.mem_support_iff.mp hd (by rw [coeff_diskFrequencyLinear,h0,h1])
  apply Finset.sum_subset hSub
  intro d _ hd
  have h0 := MvPolynomial.notMem_support_iff.mp hd
  rw [coeff_diskFrequencyLinear] at h0
  rw [h0,mul_zero,monomial_zero]

theorem diskFrequencyLinear_homogeneous {p : DiskPolynomial (constantBaseFrequencies K)} {n : ℕ}
    (hp : p.IsHomogeneous n) (e : ℤ) : (diskFrequencyLinear e p).IsHomogeneous n := by
  have he := diskFrequencyLinear_component p e n
  rw [homogeneousComponent_eq_self hp] at he
  rw [he]
  exact homogeneousComponent_isHomogeneous _ _

theorem diskFrequencyBase_component (p : DiskPolynomial (constantBaseFrequencies K)) (n : ℕ) :
    diskFrequencyBase (homogeneousComponent n p) = homogeneousComponent n (diskFrequencyBase p) :=
  map_diskHomogeneousComponent frequencyBaseHom n p

theorem diskFrequencyLinear_order {p : DiskPolynomial (constantBaseFrequencies K)} {n : ℕ}
    (hp : VanishesBelow n p) (e : ℤ) : VanishesBelow n (diskFrequencyLinear e p) := by
  intro d hd
  rw [coeff_diskFrequencyLinear,hp d hd]
  exact (frequencyLinearHom e).map_zero

theorem diskFrequencyBase_order {p : DiskPolynomial (constantBaseFrequencies K)} {n : ℕ}
    (hp : VanishesBelow n p) : VanishesBelow n (diskFrequencyBase p) := by
  intro d hd
  rw [coeff_diskFrequencyBase,hp d hd]
  exact frequencyBaseHom.map_zero

/-- The first possible homogeneous term of a product uses only the first
possible term of each factor. -/
theorem homogeneousComponent_mul_at_orders {R : Type*} [CommSemiring R]
    {p q : DiskPolynomial R} {n m : ℕ} (hp : VanishesBelow n p) (hq : VanishesBelow m q) :
    homogeneousComponent (n+m) (p*q) = homogeneousComponent n p*homogeneousComponent m q := by
  apply MvPolynomial.ext
  intro d
  by_cases h : d.degree = n+m
  · rw [coeff_homogeneousComponent,if_pos h,coeff_mul,coeff_mul]
    apply Finset.sum_congr rfl
    intro ab hab
    have hdeg := congrArg (Finsupp.degree (σ := Fin 2)) (Finset.mem_antidiagonal.mp hab)
    simp only [map_add,h] at hdeg
    by_cases hn : ab.1.degree < n
    · rw [hp _ hn,coeff_homogeneousComponent,ite_eq_right (ne_of_lt hn),zero_mul,zero_mul]
    · by_cases hm : ab.2.degree < m
      · rw [hq _ hm,coeff_homogeneousComponent m,ite_eq_right (ne_of_lt hm),mul_zero,mul_zero]
      · have hn' : ab.1.degree = n := by omega
        have hm' : ab.2.degree = m := by omega
        simp [coeff_homogeneousComponent,hn',hm']
  · rw [coeff_homogeneousComponent,ite_eq_right h]
    exact (((homogeneousComponent_isHomogeneous n p).mul (homogeneousComponent_isHomogeneous m q)).coeff_eq_zero h).symm

end

end GarrenBoozer.Generic
