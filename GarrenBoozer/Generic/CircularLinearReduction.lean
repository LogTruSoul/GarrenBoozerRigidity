import GarrenBoozer.Generic.CircularScalarTargets
import GarrenBoozer.Generic.LinearFrequencyCharts

namespace GarrenBoozer.Generic

open NearAxis LaurentPolynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

private abbrev laurentMap (f : R →+* S) := AddMonoidAlgebra.mapRingHom ℤ f

private theorem LaurentOrderAtLeast.coeffMap {n : ℤ} {q : LaurentPolynomial R}
    (h : LaurentOrderAtLeast n q) (f : R →+* S) : LaurentOrderAtLeast n (laurentMap f q) := by
  intro j hj
  apply h j
  rw [Finsupp.mem_support_iff] at hj ⊢
  intro hz
  exact hj (by rw [AddMonoidAlgebra.coeff_mapRingHom,hz,map_zero])

@[simp] private theorem laurentMap_C (f : R →+* S) (z : R) : laurentMap f (C z) = C (f z) := by
  change laurentMap f (AddMonoidAlgebra.single 0 z) = AddMonoidAlgebra.single 0 (f z)
  rw [AddMonoidAlgebra.mapRingHom_single]

@[simp] private theorem laurentMap_T (f : R →+* S) (n : ℤ) : laurentMap f (T n) = T n := by
  simp only [LaurentPolynomial.T,AddMonoidAlgebra.mapRingHom_single,map_one]

/-- Coefficient reduction of the first-order circular Laurent amplitudes. -/
def linearFrequencyCoefficientMap (f : R →+* S) :
    linearFrequencyAmplitudes R →+* linearFrequencyAmplitudes S where
  toFun a := ⟨(laurentMap f a.1.fst,laurentMap f a.1.snd),a.2.1.coeffMap f,a.2.2.coeffMap f⟩
  map_zero' := Subtype.ext (TrivSqZeroExt.ext (map_zero _) (map_zero _))
  map_one' := Subtype.ext (TrivSqZeroExt.ext (map_one _) (map_zero _))
  map_add' a b := Subtype.ext (TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _))
  map_mul' a b := by
    apply Subtype.ext
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change laurentMap f (a.1.fst*b.1.snd+a.1.snd*b.1.fst) =
        laurentMap f a.1.fst*laurentMap f b.1.snd+laurentMap f a.1.snd*laurentMap f b.1.fst
      rw [map_add,map_mul,map_mul]

private theorem linearFrequencyCoefficientMap_angle (f : R →+* S) (scale : R)
    (a : linearFrequencyAmplitudes R) :
    linearFrequencyCoefficientMap f (linearFrequencyAngle scale a) =
      linearFrequencyAngle (f scale) (linearFrequencyCoefficientMap f a) := by
  apply Subtype.ext
  apply TrivSqZeroExt.ext
  · exact map_zero _
  · change laurentMap f ((C scale*T 1)*a.1.snd) = (C (f scale)*T 1)*laurentMap f a.1.snd
    simp only [map_mul,laurentMap_C,laurentMap_T]

private theorem linearFrequencyCoefficientMap_constant (f : R →+* S) :
    (linearFrequencyCoefficientMap f).comp constantLinearFrequency = constantLinearFrequency.comp f := by
  ext x : 1
  apply Subtype.ext
  exact TrivSqZeroExt.ext (laurentMap_C f x) (map_zero _)

private def linearFrequencyInput (a b : R) (j : ℤ) (hj : -1 ≤ j) :
    linearFrequencyAmplitudes R :=
  ⟨(C a,C b*T j),laurentOrderAtLeast_C a,
    ((laurentOrderAtLeast_C b).mul (laurentOrderAtLeast_T j)).mono (by simpa using hj)⟩

@[simp] private theorem linearFrequencyCoefficientMap_input (f : R →+* S) (a b : R)
    (j : ℤ) (hj : -1 ≤ j) :
    linearFrequencyCoefficientMap f (linearFrequencyInput a b j hj) =
      linearFrequencyInput (f a) (f b) j hj := by
  apply Subtype.ext
  apply TrivSqZeroExt.ext
  · exact laurentMap_C f a
  · change laurentMap f (C b*T j) = C (f b)*T j
    simp only [map_mul,laurentMap_C,laurentMap_T]

private def scalarLinearRows (P : CircularRecurrenceScalars R) (s : R)
    (a b c d : linearFrequencyAmplitudes R) (j : Fin 3) : linearFrequencyAmplitudes R :=
  let Q : CircularRecurrenceScalars (linearFrequencyAmplitudes R) :=
    CircularRecurrenceScalars.map (constantLinearFrequency (K := R)) P
  let D : linearFrequencyAmplitudes R →+ linearFrequencyAmplitudes R := linearFrequencyAngle s
  let E (p : DiskPolynomial (linearFrequencyAmplitudes R)) :
      DiskPolynomial (linearFrequencyAmplitudes R) := AddMonoidAlgebra.map D p
  CircularRecurrenceScalars.rows Q D E a b c d j

theorem CircularRecurrenceScalars.map_comp {T : Type*} [CommRing T]
    (P : CircularRecurrenceScalars R) (f : R →+* S) (g : S →+* T) :
    (P.map f).map g = P.map (g.comp f) := by
  simp only [CircularRecurrenceScalars.map,CircularTargets.map,MvPolynomial.map_map]
  rfl

private theorem scalarLinearRows_map (P : CircularRecurrenceScalars R) (f : R →+* S) (s : R)
    (a b c d : linearFrequencyAmplitudes R) (j : Fin 3) :
    linearFrequencyCoefficientMap f (scalarLinearRows P s a b c d j) =
      scalarLinearRows (P.map f) (f s) (linearFrequencyCoefficientMap f a)
        (linearFrequencyCoefficientMap f b) (linearFrequencyCoefficientMap f c)
        (linearFrequencyCoefficientMap f d) j := by
  let F := linearFrequencyCoefficientMap f
  let D := linearFrequencyAngle s
  let E := linearFrequencyAngle (f s)
  let cR : R →+* linearFrequencyAmplitudes R := constantLinearFrequency
  let cS : S →+* linearFrequencyAmplitudes S := constantLinearFrequency
  have hD : ∀ a, F (D a) = E (F a) := linearFrequencyCoefficientMap_angle f s
  have hAngle (q : DiskPolynomial (linearFrequencyAmplitudes R)) :
      MvPolynomial.map F (AddMonoidAlgebra.map D q) =
        AddMonoidAlgebra.map E (MvPolynomial.map F q) := by
    apply MvPolynomial.ext
    intro e
    simp only [MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply,hD]
  have hP : (P.map cR).map F = (P.map f).map cS := by
    rw [CircularRecurrenceScalars.map_comp,CircularRecurrenceScalars.map_comp,
      show F.comp cR = cS.comp f from linearFrequencyCoefficientMap_constant f]
  have h := (P.map cR).map_rows F D E _ _ hD hAngle a b c d j
  rw [hP] at h
  exact h

def CircularRecurrenceScalars.linearRows (P : CircularRecurrenceScalars R) (s sInv k t : R)
    (j : Fin 3) : LaurentPolynomial R :=
  let σ := -(2*P.w*(1-P.eta^4)*k+2*P.eta^2*t)*sInv
  (scalarLinearRows P s (linearFrequencyInput 1 k 0 (by decide))
    (linearFrequencyInput 0 t 0 (by decide)) (linearFrequencyInput 1 (-k) 0 (by decide))
    (linearFrequencyInput 0 σ (-1) le_rfl) j).1.snd

theorem CircularRecurrenceScalars.map_linearRows (P : CircularRecurrenceScalars R)
    (f : R →+* S) (s sInv k t : R) (j : Fin 3) :
    laurentMap f (P.linearRows s sInv k t j) = (P.map f).linearRows (f s) (f sInv) (f k) (f t) j := by
  simp only [linearRows, ← show ∀ z : linearFrequencyAmplitudes R,
    (linearFrequencyCoefficientMap f z).1.snd = laurentMap f z.1.snd from fun _ => rfl]
  simp [scalarLinearRows_map,CircularRecurrenceScalars.map,map_ofNat]

theorem CircularRecurrenceScalars.linearRows_eq {K : Type*} [Field K]
    (P : CircularRecurrenceScalars K) (x : CircularParameters K) (y : CircularCompletion K)
    (hw : P.w = x.w) (hEta : P.eta = x.eta) (s k t : K) (j : Fin 3)
    (hRows : let ι := constantLinearFrequency (K := K)
      let D := linearFrequencyAngle s
      let angle (p : DiskPolynomial (linearFrequencyAmplitudes K)) := AddMonoidAlgebra.map D p
      ∀ a b c d, (P.map ι).rows D angle a b c d j = circularCompatibilityRows x y ι D angle a b c d j) :
    P.linearRows s s⁻¹ k t j = circularLinearFrequencyRows x y s k t j := by
  dsimp only at hRows
  simp only [linearRows,scalarLinearRows,hRows]
  unfold circularLinearFrequencyRows
  simp only [linearFrequencyInput,map_zero,map_one,T_zero,mul_one,hw,hEta,div_eq_mul_inv]

end

end GarrenBoozer.Generic
