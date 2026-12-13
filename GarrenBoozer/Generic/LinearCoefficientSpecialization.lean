import GarrenBoozer.Generic.CircularCoefficientEvaluator
import GarrenBoozer.Generic.LinearFrequency
import GarrenBoozer.Generic.CircularEvaluatorNaturality

/-! The exact linear response in any target ring at an invertible frequency,
evaluated by the transverse coefficient recurrence. -/

namespace GarrenBoozer.Generic

open NearAxis LaurentPolynomial

variable {K R : Type*} [Field K] [CommRing R]

private noncomputable def evalLinearFrequency (ι : K →+* R) (d : Rˣ) :
    linearFrequencyAmplitudes K →+* TrivSqZeroExt R R where
  toFun x := ⟨LaurentPolynomial.eval₂ ι d x.val.fst,LaurentPolynomial.eval₂ ι d x.val.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := TrivSqZeroExt.ext (map_add (LaurentPolynomial.eval₂ ι d) x.val.fst y.val.fst)
    (map_add (LaurentPolynomial.eval₂ ι d) x.val.snd y.val.snd)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (LaurentPolynomial.eval₂ ι d) x.val.fst y.val.fst
    · let E := LaurentPolynomial.eval₂ ι d
      change E (x.val.fst*y.val.snd+x.val.snd*y.val.fst) = E x.val.fst*E y.val.snd+E x.val.snd*E y.val.fst
      rw [map_add,map_mul,map_mul]

private theorem evalLinearFrequency_apply (ι : K →+* R) (d : Rˣ) (a : linearFrequencyAmplitudes K) :
    evalLinearFrequency ι d a=⟨LaurentPolynomial.eval₂ ι d a.val.fst,LaurentPolynomial.eval₂ ι d a.val.snd⟩ := rfl

def linearCoefficientAngle (d : R) : TrivSqZeroExt R R →+ TrivSqZeroExt R R where
  toFun a := ⟨0,d*a.snd⟩
  map_zero' := by ext <;> simp
  map_add' a b := TrivSqZeroExt.ext (by change (0:R)=0+0; simp) (mul_add _ _ _)

def circularLinearCoefficientRows (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (d : Rˣ) (scale k t : K) (j : Fin 3) : R :=
  let σ := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/scale
  (DiskCoefficientEvaluation.rows x y ((TrivSqZeroExt.inlHom R R).comp ι) (linearCoefficientAngle (ι scale*d.val))
    ⟨1,ι k⟩ ⟨0,ι t⟩ ⟨1,ι (-k)⟩ ⟨0,ι σ*d⁻¹.val⟩ j).snd

private theorem evalLinearFrequency_angle (ι : K →+* R) (d : Rˣ) (scale : K)
    (a : linearFrequencyAmplitudes K) :
    evalLinearFrequency ι d (linearFrequencyAngle scale a)=
      linearCoefficientAngle (ι scale*d.val) (evalLinearFrequency ι d a) := by
  ext
  · exact map_zero (LaurentPolynomial.eval₂ ι d)
  · change LaurentPolynomial.eval₂ ι d ((C scale*T 1)*a.val.snd) = _
    rw [map_mul,map_mul,LaurentPolynomial.eval₂_C,
      show LaurentPolynomial.eval₂ ι d (T 1)=d.val from by
        simpa only [Nat.cast_one,pow_one] using LaurentPolynomial.eval₂_T_n ι d 1]
    rfl

private theorem evalLinearFrequency_const (ι : K →+* R) (d : Rˣ) :
    (evalLinearFrequency ι d).comp constantLinearFrequency=(TrivSqZeroExt.inlHom R R).comp ι := by
  apply RingHom.ext
  intro a
  exact TrivSqZeroExt.ext (LaurentPolynomial.eval₂_C ι d a) (map_zero (LaurentPolynomial.eval₂ ι d))

private theorem evalLinearFrequency_rows (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (d : Rˣ) (scale : K) (κ τ κInv σ : linearFrequencyAmplitudes K) (j : Fin 3) :
    evalLinearFrequency ι d (circularCompatibilityRows x y constantLinearFrequency (linearFrequencyAngle scale)
      (AddMonoidAlgebra.map (linearFrequencyAngle scale)) κ τ κInv σ j) =
    DiskCoefficientEvaluation.rows x y ((TrivSqZeroExt.inlHom R R).comp ι) (linearCoefficientAngle (ι scale*d.val))
      (evalLinearFrequency ι d κ) (evalLinearFrequency ι d τ) (evalLinearFrequency ι d κInv) (evalLinearFrequency ι d σ) j := by
  let F := evalLinearFrequency ι d
  let D := linearFrequencyAngle scale
  let D' := linearCoefficientAngle (ι scale*d.val)
  have hAngle (p : DiskPolynomial (linearFrequencyAmplitudes K)) :
      MvPolynomial.map F (AddMonoidAlgebra.map D p)=AddMonoidAlgebra.map D' (MvPolynomial.map F p) := by
    apply MvPolynomial.ext
    intro a
    simp only [MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply]
    exact evalLinearFrequency_angle ι d scale (p.coeff a)
  rw [DiskCoefficientEvaluation.rows_eq]
  have h := circularCompatibilityRows_map F x y constantLinearFrequency D D'
    (AddMonoidAlgebra.map D) (AddMonoidAlgebra.map D') (evalLinearFrequency_angle ι d scale) hAngle κ τ κInv σ j
  rw [show F.comp constantLinearFrequency=(TrivSqZeroExt.inlHom R R).comp ι from evalLinearFrequency_const ι d] at h
  exact h

theorem circularLinearFrequencyRows_eval₂_coefficients (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (d : Rˣ) (scale k t : K) (j : Fin 3) :
    LaurentPolynomial.eval₂ ι d (circularLinearFrequencyRows x y scale k t j)=
      circularLinearCoefficientRows x y ι d scale k t j := by
  unfold circularLinearFrequencyRows circularLinearCoefficientRows
  change (evalLinearFrequency ι d (circularCompatibilityRows x y constantLinearFrequency _ _ _ _ _ _ j)).snd = _
  rw [evalLinearFrequency_rows]
  simp only [evalLinearFrequency_apply,TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk,
    map_one,map_zero,LaurentPolynomial.eval₂_C,map_mul,
    show LaurentPolynomial.eval₂ ι d (T (-1))=d⁻¹.val from by
      simpa only [Nat.cast_one,pow_one] using LaurentPolynomial.eval₂_T_neg_n ι d 1]

end GarrenBoozer.Generic
