import GarrenBoozer.Generic.LinearFrequency
import GarrenBoozer.Generic.CircularEvaluatorNaturality

/-! Coefficient extraction for a constant circular base and a Laurent first
variation. The linear frequency coefficient is computed with the Leibniz rule;
the toroidal derivative shifts its Laurent exponent by one. -/

namespace GarrenBoozer.Generic

open NearAxis LaurentPolynomial

noncomputable section

variable {K : Type*} [CommRing K]

theorem laurentCoeff_monomial_mul (p : LaurentPolynomial K) (s : K) (k j : ℤ) :
    (C s*T k*p).coeff j = s*p.coeff (j-k) := by
  rw [← single_eq_C_mul_T]
  exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (j-k) (fun i _ => by omega)

theorem laurentCoeff_const_mul (p : LaurentPolynomial K) (s : K) (j : ℤ) :
    (C s*p).coeff j = s*p.coeff j := by
  simpa only [T_zero, mul_one, sub_zero] using laurentCoeff_monomial_mul p s 0 j

theorem laurentCoeff_const_zero (s : K) : (C s : LaurentPolynomial K).coeff 0 = s := by
  change (AddMonoidAlgebra.single 0 s : LaurentPolynomial K).coeff 0 = s
  simp

/-- The frequency-independent background of the actual first-amplitude carrier. -/
def constantBaseFrequencies (K : Type*) [CommRing K] : Subring (linearFrequencyAmplitudes K) where
  carrier := {a | ∃ b : K, a.1.fst = C b}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩
    exact ⟨a₀+b₀, by change a.1.fst+b.1.fst = _; rw [ha₀,hb₀,map_add]⟩
  neg_mem' := by
    rintro a ⟨a₀, ha₀⟩
    exact ⟨-a₀, by change -a.1.fst = _; rw [ha₀,map_neg]⟩
  mul_mem' := by
    rintro a b ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩
    exact ⟨a₀*b₀, by change a.1.fst*b.1.fst = _; rw [ha₀,hb₀,map_mul]⟩

def frequencyBase (a : constantBaseFrequencies K) : K := a.1.1.fst.coeff 0

def frequencyLinear (j : ℤ) (a : constantBaseFrequencies K) : K := a.1.1.snd.coeff j

theorem frequencyBase_constant (a : constantBaseFrequencies K) : a.1.1.fst = C (frequencyBase a) := by
  obtain ⟨b,hb⟩ := a.2
  simp [frequencyBase,hb]

/-- Simultaneous extraction of the constant background and one coefficient of
its first variation. Multiplication is the ordinary square-zero product. -/
def frequencyTrace (j : ℤ) : constantBaseFrequencies K →+* TrivSqZeroExt K K where
  toFun a := (frequencyBase a,frequencyLinear j a)
  map_zero' := by
    apply TrivSqZeroExt.ext
    · change (0 : LaurentPolynomial K).coeff 0 = 0
      simp
    · change (0 : LaurentPolynomial K).coeff j = 0
      simp
  map_one' := by
    apply TrivSqZeroExt.ext
    · change (C (1:K) : LaurentPolynomial K).coeff 0 = 1
      exact laurentCoeff_const_zero _
    · change (0 : LaurentPolynomial K).coeff j = 0
      simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · change (a.1.1.fst+b.1.1.fst).coeff 0 = frequencyBase a+frequencyBase b
      rfl
    · change (a.1.1.snd+b.1.1.snd).coeff j = frequencyLinear j a+frequencyLinear j b
      rfl
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · change (a.1.1.fst*b.1.1.fst).coeff 0 = frequencyBase a*frequencyBase b
      rw [frequencyBase_constant a,frequencyBase_constant b,← map_mul,laurentCoeff_const_zero]
    · change ((a.1.1*b.1.1).snd).coeff j =
        frequencyBase a • frequencyLinear j b+MulOpposite.op (frequencyBase b) • frequencyLinear j a
      rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul,
        frequencyBase_constant a,frequencyBase_constant b,AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply,laurentCoeff_const_mul,laurentCoeff_const_mul]
      rfl

def constantBaseFrequencyOfScalar : K →+* constantBaseFrequencies K :=
  (constantLinearFrequency (K := K)).codRestrict _ (fun k => ⟨k,rfl⟩)

def constantBaseFrequencyAngle (scale : K) : constantBaseFrequencies K →+ constantBaseFrequencies K :=
  ((linearFrequencyAngle scale).comp (constantBaseFrequencies K).subtype.toAddMonoidHom).codRestrict
    (constantBaseFrequencies K).toAddSubmonoid (fun _ => ⟨0, (map_zero C).symm⟩)

theorem frequencyTrace_angle (scale : K) (a : constantBaseFrequencies K) (j : ℤ) :
    frequencyTrace j (constantBaseFrequencyAngle scale a) =
      (0, scale*frequencyLinear (j-1) a) := by
  apply TrivSqZeroExt.ext
  · change (0 : LaurentPolynomial K).coeff 0 = 0
    simp
  · exact laurentCoeff_monomial_mul _ _ _ _

theorem frequencyTrace_scalar (s : K) (j : ℤ) :
    frequencyTrace j (constantBaseFrequencyOfScalar s) = (s,0) := by
  apply TrivSqZeroExt.ext
  · exact laurentCoeff_const_zero _
  · change (0 : LaurentPolynomial K).coeff j = 0
    simp

theorem frequencyLinear_add (e : ℤ) (a b : constantBaseFrequencies K) :
    frequencyLinear e (a+b) = frequencyLinear e a+frequencyLinear e b := rfl

theorem frequencyLinear_sub (e : ℤ) (a b : constantBaseFrequencies K) :
    frequencyLinear e (a-b) = frequencyLinear e a-frequencyLinear e b := rfl

theorem frequencyLinear_neg (e : ℤ) (a : constantBaseFrequencies K) :
    frequencyLinear e (-a) = -frequencyLinear e a := rfl

theorem frequencyLinear_mul (e : ℤ) (a b : constantBaseFrequencies K) :
    frequencyLinear e (a*b) = frequencyBase a*frequencyLinear e b+frequencyBase b*frequencyLinear e a := by
  have h := congrArg TrivSqZeroExt.snd ((frequencyTrace e).map_mul a b)
  change frequencyLinear e (a*b) =
    frequencyBase a • frequencyLinear e b+MulOpposite.op (frequencyBase b) • frequencyLinear e a at h
  simpa only [op_smul_eq_smul,smul_eq_mul] using h

/-- An upper Laurent exponent bound on the linear part. The base remains a
constant and therefore multiplication takes the maximum of the linear bounds. -/
def LinearDegreeLE (n : ℤ) (a : constantBaseFrequencies K) : Prop :=
  ∀ e : ℤ, n < e → frequencyLinear e a = 0

theorem LinearDegreeLE.mono {n m : ℤ} {a : constantBaseFrequencies K}
    (h : LinearDegreeLE n a) (hn : n ≤ m) : LinearDegreeLE m a := fun e he => h e (hn.trans_lt he)

theorem LinearDegreeLE.zero (n : ℤ) : LinearDegreeLE n (0 : constantBaseFrequencies K) := by
  intro e _
  change (0 : LaurentPolynomial K).coeff e = 0
  simp

theorem LinearDegreeLE.scalar (n : ℤ) (a : K) : LinearDegreeLE n (constantBaseFrequencyOfScalar a) := by
  intro e _
  exact congrArg TrivSqZeroExt.snd (frequencyTrace_scalar a e)

theorem LinearDegreeLE.nat (n : ℤ) (j : ℕ) : LinearDegreeLE n (j : constantBaseFrequencies K) := by
  rw [← map_natCast constantBaseFrequencyOfScalar j]
  exact LinearDegreeLE.scalar _ _

theorem LinearDegreeLE.one (n : ℤ) : LinearDegreeLE n (1 : constantBaseFrequencies K) := by
  simpa only [Nat.cast_one] using LinearDegreeLE.nat (K := K) n 1

theorem LinearDegreeLE.add {n : ℤ} {a b : constantBaseFrequencies K}
    (ha : LinearDegreeLE n a) (hb : LinearDegreeLE n b) : LinearDegreeLE n (a+b) := by
  intro e he
  rw [frequencyLinear_add, ha e he, hb e he, add_zero]

theorem LinearDegreeLE.sub {n : ℤ} {a b : constantBaseFrequencies K}
    (ha : LinearDegreeLE n a) (hb : LinearDegreeLE n b) : LinearDegreeLE n (a-b) := by
  intro e he
  rw [frequencyLinear_sub, ha e he, hb e he, sub_self]

theorem LinearDegreeLE.neg {n : ℤ} {a : constantBaseFrequencies K}
    (ha : LinearDegreeLE n a) : LinearDegreeLE n (-a) := by
  intro e he
  rw [frequencyLinear_neg, ha e he, neg_zero]

theorem LinearDegreeLE.mul {n : ℤ} {a b : constantBaseFrequencies K}
    (ha : LinearDegreeLE n a) (hb : LinearDegreeLE n b) : LinearDegreeLE n (a*b) := by
  intro e he
  rw [frequencyLinear_mul, ha e he, hb e he, mul_zero, mul_zero, add_zero]

theorem LinearDegreeLE.sum {ι : Type*} {n : ℤ} (s : Finset ι) (f : ι → constantBaseFrequencies K)
    (h : ∀ i ∈ s, LinearDegreeLE n (f i)) : LinearDegreeLE n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LinearDegreeLE.zero (K := K) n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem LinearDegreeLE.angle {n : ℤ} {a : constantBaseFrequencies K}
    (ha : LinearDegreeLE n a) (scale : K) : LinearDegreeLE (n+1) (constantBaseFrequencyAngle scale a) := by
  intro e he
  have h := congrArg TrivSqZeroExt.snd (frequencyTrace_angle scale a e)
  change frequencyLinear e (constantBaseFrequencyAngle scale a) = scale*frequencyLinear (e-1) a at h
  rw [h,ha _ (by omega),mul_zero]

theorem LinearDegreeLE.range {n : ℤ} {a : constantBaseFrequencies K} (ha : LinearDegreeLE n a) :
    LaurentRange (-1) n a.1.1.snd := by
  intro e he
  refine ⟨a.1.2.2 _ he, ?_⟩
  by_contra h
  exact Finsupp.mem_support_iff.mp he (ha e (lt_of_not_ge h))

open MvPolynomial

/-- Uniform upper frequency bound on the coefficients of a disk polynomial. -/
def DiskFrequencyLE (n : ℤ) (p : DiskPolynomial (constantBaseFrequencies K)) : Prop :=
  ∀ d, LinearDegreeLE n (p.coeff d)

theorem DiskFrequencyLE.mono {n m : ℤ} {p : DiskPolynomial (constantBaseFrequencies K)}
    (h : DiskFrequencyLE n p) (hn : n ≤ m) : DiskFrequencyLE m p := fun d => (h d).mono hn

theorem DiskFrequencyLE.zero (n : ℤ) : DiskFrequencyLE n (0 : DiskPolynomial (constantBaseFrequencies K)) := by
  intro d
  simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using LinearDegreeLE.zero (K := K) n

theorem DiskFrequencyLE.monomial {n : ℤ} {a : constantBaseFrequencies K} (ha : LinearDegreeLE n a)
    (d : Fin 2 →₀ ℕ) : DiskFrequencyLE n (monomial d a) := by
  intro i
  rw [coeff_monomial]
  split
  · exact ha
  · exact LinearDegreeLE.zero _

theorem DiskFrequencyLE.C {n : ℤ} {a : constantBaseFrequencies K} (ha : LinearDegreeLE n a) :
    DiskFrequencyLE n (MvPolynomial.C a) := by
  rw [MvPolynomial.C_apply]
  exact DiskFrequencyLE.monomial ha _

theorem DiskFrequencyLE.X (n : ℤ) (i : Fin 2) : DiskFrequencyLE n (X (R := constantBaseFrequencies K) i) := by
  rw [MvPolynomial.X]
  exact DiskFrequencyLE.monomial (LinearDegreeLE.one (K := K) n) _

theorem DiskFrequencyLE.add {n : ℤ} {p q : DiskPolynomial (constantBaseFrequencies K)}
    (hp : DiskFrequencyLE n p) (hq : DiskFrequencyLE n q) : DiskFrequencyLE n (p+q) := by
  intro d
  change LinearDegreeLE n (p.coeff d+q.coeff d)
  exact (hp d).add (hq d)

theorem DiskFrequencyLE.sub {n : ℤ} {p q : DiskPolynomial (constantBaseFrequencies K)}
    (hp : DiskFrequencyLE n p) (hq : DiskFrequencyLE n q) : DiskFrequencyLE n (p-q) := by
  intro d
  rw [coeff_sub]
  exact (hp d).sub (hq d)

theorem DiskFrequencyLE.neg {n : ℤ} {p : DiskPolynomial (constantBaseFrequencies K)}
    (hp : DiskFrequencyLE n p) : DiskFrequencyLE n (-p) := by
  intro d
  rw [coeff_neg]
  exact (hp d).neg

theorem DiskFrequencyLE.mul {n : ℤ} {p q : DiskPolynomial (constantBaseFrequencies K)}
    (hp : DiskFrequencyLE n p) (hq : DiskFrequencyLE n q) : DiskFrequencyLE n (p*q) := by
  intro d
  rw [MvPolynomial.coeff_mul]
  exact LinearDegreeLE.sum _ _ (fun e _ => (hp e.1).mul (hq e.2))

theorem DiskFrequencyLE.sum {ι : Type*} {n : ℤ} (s : Finset ι)
    (f : ι → DiskPolynomial (constantBaseFrequencies K))
    (h : ∀ i ∈ s, DiskFrequencyLE n (f i)) : DiskFrequencyLE n (∑ i ∈ s, f i) := by
  intro d
  rw [MvPolynomial.coeff_sum]
  exact LinearDegreeLE.sum _ _ (fun i hi => h i hi d)

theorem DiskFrequencyLE.component {n : ℤ} {p : DiskPolynomial (constantBaseFrequencies K)}
    (hp : DiskFrequencyLE n p) (i : ℕ) : DiskFrequencyLE n (homogeneousComponent i p) := by
  intro d
  rw [coeff_homogeneousComponent]
  split
  · exact hp d
  · exact LinearDegreeLE.zero _

theorem DiskFrequencyLE.pderiv {n : ℤ} {p : DiskPolynomial (constantBaseFrequencies K)}
    (hp : DiskFrequencyLE n p) (i : Fin 2) : DiskFrequencyLE n (pderiv i p) := by
  intro d
  rw [coeff_pderiv]
  exact (hp _).mul (by simpa only [Nat.cast_add, Nat.cast_one] using LinearDegreeLE.nat n (d i+1))

theorem DiskFrequencyLE.angle {n : ℤ} {p : DiskPolynomial (constantBaseFrequencies K)}
    (hp : DiskFrequencyLE n p) (scale : K) :
    DiskFrequencyLE (n+1) (AddMonoidAlgebra.map (constantBaseFrequencyAngle scale) p) := by
  intro d
  simp only [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
  exact (hp d).angle scale

theorem DiskFrequencyLE.primitive {n : ℤ} {p : DiskPolynomial (constantBaseFrequencies K)}
    (hp : DiskFrequencyLE n p) (h : ℕ → constantBaseFrequencies K) (hh : ∀ k, LinearDegreeLE n (h k)) :
    DiskFrequencyLE n (primitiveVWith h p) := by
  unfold primitiveVWith
  exact DiskFrequencyLE.sum _ _ (fun d _ => DiskFrequencyLE.monomial ((hp d).mul (hh _)) _)

section Circular

variable {F : Type*} [Field F]

def baseFrequencyInput (base var : F) (i : ℤ) (hi : -1 ≤ i) : constantBaseFrequencies F :=
  ⟨⟨(LaurentPolynomial.C base,LaurentPolynomial.C var*T i), laurentOrderAtLeast_C base,
      (laurentRange_monomial var i).orderAtLeast.mono hi⟩,
    ⟨base,rfl⟩⟩

theorem baseFrequencyInput_trace (base var : F) (i j : ℤ) (hi : -1 ≤ i) :
    frequencyTrace j (baseFrequencyInput base var i hi) = (base, if j = i then var else 0) := by
  apply TrivSqZeroExt.ext
  · exact laurentCoeff_const_zero _
  · change (LaurentPolynomial.C var*T i).coeff j = _
    rw [← single_eq_C_mul_T]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : i = j <;> simp [h, eq_comm]

theorem baseFrequencyInput_degree (base var : F) (i : ℤ) (hi : -1 ≤ i) :
    LinearDegreeLE i (baseFrequencyInput base var i hi) := by
  intro j hj
  have h := congrArg TrivSqZeroExt.snd (baseFrequencyInput_trace base var i j hi)
  change frequencyLinear j (baseFrequencyInput base var i hi) = (if j = i then var else 0) at h
  simpa only [ite_eq_right (ne_of_gt hj)] using h

/-- The existing linear frequency recurrence on its exactly constant base. -/
def circularConstantBaseLinearRows (x : CircularParameters F) (y : CircularCompletion F) (scale k t : F)
    (j : Fin 3) : constantBaseFrequencies F :=
  let σ := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/scale
  let D := constantBaseFrequencyAngle scale
  circularCompatibilityRows x y constantBaseFrequencyOfScalar D (AddMonoidAlgebra.map D)
    (baseFrequencyInput 1 k 0 (by decide)) (baseFrequencyInput 0 t 0 (by decide))
    (baseFrequencyInput 1 (-k) 0 (by decide)) (baseFrequencyInput 0 σ (-1) (by decide)) j

theorem circularConstantBaseLinearRows_coe (x : CircularParameters F) (y : CircularCompletion F)
    (scale k t : F) (j : Fin 3) :
    (circularConstantBaseLinearRows x y scale k t j).1.1.snd = circularLinearFrequencyRows x y scale k t j := by
  let f := (constantBaseFrequencies F).subtype
  let D := constantBaseFrequencyAngle scale
  let E := linearFrequencyAngle scale
  have hD (a : constantBaseFrequencies F) : f (D a) = E (f a) := rfl
  have hscalar : f.comp constantBaseFrequencyOfScalar = constantLinearFrequency (K := F) := by
    ext a : 1
    rfl
  have hA (p : DiskPolynomial (constantBaseFrequencies F)) :
      MvPolynomial.map f (AddMonoidAlgebra.map D p) = AddMonoidAlgebra.map E (MvPolynomial.map f p) := by
    apply MvPolynomial.ext
    intro d
    simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
    exact hD _
  unfold circularConstantBaseLinearRows
  change (f (circularCompatibilityRows x y constantBaseFrequencyOfScalar D (AddMonoidAlgebra.map D)
    _ _ _ _ j)).1.snd = _
  rw [circularCompatibilityRows_map f x y _ D E _ _ hD hA, hscalar]
  unfold circularLinearFrequencyRows
  simp only [f, baseFrequencyInput, Subring.subtype_apply, T_zero, mul_one, map_zero, map_one]
  rfl

theorem circularLinearFrequencyRows_frequencyTrace (x : CircularParameters F) (y : CircularCompletion F)
    (scale k t : F) (j : Fin 3) (e : ℤ) :
    (circularLinearFrequencyRows x y scale k t j).coeff e =
      (frequencyTrace e (circularConstantBaseLinearRows x y scale k t j)).snd := by
  rw [← circularConstantBaseLinearRows_coe]
  rfl

end Circular

end

end GarrenBoozer.Generic
