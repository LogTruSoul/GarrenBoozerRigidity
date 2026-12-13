import GarrenBoozer.Generic.LinearSymbolDegree

/-! The simple-pole cancellation in the two signed linear minors. At frequency
exponent `-1` the linear variation is entirely the tilt variation, since the
toroidal derivative raises frequency degree and all input poles are simple. -/

namespace GarrenBoozer.Generic

open NearAxis LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K]

private theorem frequencyTrace_angle_residue (s : K) (a : constantBaseFrequencies K) :
    frequencyTrace (-1) (constantBaseFrequencyAngle s a) = 0 := by
  rw [frequencyTrace_angle]
  have he : frequencyLinear (-1-1) a = 0 := by
    by_contra hz
    have h : -1 ≤ (-1-1 : ℤ) := a.1.2.2 _ (Finsupp.mem_support_iff.mpr hz)
    omega
  rw [he,mul_zero]
  rfl

private abbrev Dual (K : Type*) [Field K] := TrivSqZeroExt K K

private def scaleAmplitude (s : K) : Dual K →+* Dual K where
  toFun a := (a.fst,s*a.snd)
  map_zero' := TrivSqZeroExt.ext rfl (by change s*0 = 0; simp)
  map_one' := TrivSqZeroExt.ext rfl (by change s*0 = 0; simp)
  map_add' a b := TrivSqZeroExt.ext rfl (by change s*(a.snd+b.snd) = s*a.snd+s*b.snd; ring)
  map_mul' a b := by
    refine TrivSqZeroExt.ext rfl ?_
    change s*(a.fst • b.snd + MulOpposite.op b.fst • a.snd) =
      a.fst • (s*b.snd)+MulOpposite.op b.fst • (s*a.snd)
    simp only [op_smul_eq_smul,smul_eq_mul]
    ring

private def zeroFrequencyRows (x : CircularParameters K) (y : CircularCompletion K) (σ : K) (j : Fin 3) : Dual K :=
  circularCompatibilityRows x y (TrivSqZeroExt.inlHom K K) (fun _ => 0) (fun _ => 0) 1 0 1 (0,σ) j

private theorem zeroFrequencyRows_scale (x : CircularParameters K) (y : CircularCompletion K) (σ : K) (j : Fin 3) :
    (zeroFrequencyRows x y σ j).snd = σ*(zeroFrequencyRows x y 1 j).snd := by
  let f := scaleAmplitude σ
  have hf : f.comp (TrivSqZeroExt.inlHom K K) = TrivSqZeroExt.inlHom K K := by
    ext a : 1
    exact TrivSqZeroExt.ext rfl (by change σ*0 = 0; simp)
  have h := circularCompatibilityRows_map f x y (TrivSqZeroExt.inlHom K K)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => map_zero f)
    (fun _ => map_zero (MvPolynomial.map f)) 1 0 1 (0,1) j
  simp only [hf,map_one,map_zero] at h
  have hs : f (⟨0,1⟩ : Dual K) = ⟨0,σ⟩ := TrivSqZeroExt.ext rfl (by change σ*1 = σ; simp)
  rw [hs] at h
  have he := congrArg TrivSqZeroExt.snd h.symm
  exact he

private theorem circularConstantBaseLinearRows_residue (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (j : Fin 3) :
    frequencyTrace (-1) (circularConstantBaseLinearRows x y s k t j) =
      zeroFrequencyRows x y (-(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s) j := by
  let f := frequencyTrace (K := K) (-1)
  let D := constantBaseFrequencyAngle s
  have hD (a : constantBaseFrequencies K) : f (D a) = 0 := frequencyTrace_angle_residue s a
  have hA (p : DiskPolynomial (constantBaseFrequencies K)) :
      MvPolynomial.map f (AddMonoidAlgebra.map D p) = 0 := by
    apply MvPolynomial.ext
    intro d
    simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact hD _
  have hscalar : f.comp constantBaseFrequencyOfScalar = TrivSqZeroExt.inlHom K K := by
    ext a : 1
    exact frequencyTrace_scalar a (-1)
  unfold circularConstantBaseLinearRows
  dsimp only []
  rw [circularCompatibilityRows_map f x y _ D (fun _ => 0) _ (fun _ => 0) hD hA, hscalar]
  unfold f
  simp only [baseFrequencyInput_trace, Int.reduceNeg, reduceCtorEq, ↓reduceIte]
  rfl

/-- Residues factor through the single Riccati tilt coefficient. This uses
the same shared evaluator and is valid before the constant equations are solved. -/
theorem circularLinearFrequencyRows_residue_rankOne (x : CircularParameters K) (y : CircularCompletion K)
    (s k t : K) (j : Fin 3) :
    (circularLinearFrequencyRows x y s k t j).coeff (-1) =
      (-(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s)*(zeroFrequencyRows x y 1 j).snd := by
  rw [circularLinearFrequencyRows_frequencyTrace,circularConstantBaseLinearRows_residue,zeroFrequencyRows_scale]

private theorem LaurentOrderAtLeast.coeff_bottom_mul {a b : LaurentPolynomial K} {m n : ℤ}
    (ha : LaurentOrderAtLeast m a) (hb : LaurentOrderAtLeast n b) :
    (a*b).coeff (m+n) = a.coeff m*b.coeff n := by
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single m]
  · dsimp only []
    rw [Finset.sum_eq_single n, if_pos rfl]
    · intro j hj hne
      have hh := hb _ hj
      exact if_neg (by omega)
    · intro hno
      rw [Finsupp.notMem_support_iff.mp hno, mul_zero, if_pos rfl]
  · intro i hi hine
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := ha _ hi
    have hj' := hb _ hj
    exact if_neg (by omega)
  · intro hno
    simp [Finsupp.notMem_support_iff.mp hno]

/-- The minor `B Kⱼ - A Sⱼ`, with `j=1,2` giving the two manuscript signs. -/
def circularSignedLinearMinor (x : CircularParameters K) (y : CircularCompletion K) (s : K) (j : Fin 3) :
    LaurentPolynomial K :=
  circularLinearFrequencyRows x y s 0 1 0*circularLinearFrequencyRows x y s 1 0 j-
    circularLinearFrequencyRows x y s 1 0 0*circularLinearFrequencyRows x y s 0 1 j

/-- The prospective double pole in each signed minor cancels by the rank-one
residue factorization. -/
theorem circularSignedLinearMinor_simplePole (x : CircularParameters K) (y : CircularCompletion K)
    (s : K) (j : Fin 3) : LaurentOrderAtLeast (-1) (circularSignedLinearMinor x y s j) := by
  let A := circularLinearFrequencyRows x y s 1 0 0
  let B := circularLinearFrequencyRows x y s 0 1 0
  let P := circularLinearFrequencyRows x y s 1 0 j
  let Q := circularLinearFrequencyRows x y s 0 1 j
  have hA := circularLinearFrequencyRows_simplePole x y s 1 0 0
  have hB := circularLinearFrequencyRows_simplePole x y s 0 1 0
  have hP := circularLinearFrequencyRows_simplePole x y s 1 0 j
  have hQ := circularLinearFrequencyRows_simplePole x y s 0 1 j
  have hl : LaurentOrderAtLeast (-2) (circularSignedLinearMinor x y s j) := (hB.mul hP).sub (hA.mul hQ)
  intro e he
  by_contra hp
  have he' : e = -1 + -1 := by have := hl _ he; omega
  have hz : (circularSignedLinearMinor x y s j).coeff e = 0 := by
    rw [he']
    change (B*P-A*Q).coeff (-1+-1) = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hB.coeff_bottom_mul hP, hA.coeff_bottom_mul hQ]
    simp only [B, P, A, Q, circularLinearFrequencyRows_residue_rankOne]
    ring
  exact Finsupp.mem_support_iff.mp he hz

end

end GarrenBoozer.Generic
