import GarrenBoozer.Generic.CircularLinearReduction
import GarrenBoozer.Generic.LinearCanonicalForcing

namespace GarrenBoozer.Generic

open LaurentPolynomial NearAxis

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

private abbrev laurentCoefficients (f : R →+* S) := AddMonoidAlgebra.mapRingHom ℤ f

@[simp] private theorem laurentCoefficients_T (f : R →+* S) (j : ℤ) :
    laurentCoefficients f (T j) = T j := by
  simp only [T,AddMonoidAlgebra.mapRingHom_single,map_one]

@[simp] private theorem laurentCoefficients_C (f : R →+* S) (z : R) :
    laurentCoefficients f (C z) = C (f z) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

private abbrev scalarFrequency (R : Type*) [CommRing R] :
    R →+* AmplitudeTwo (LaurentPolynomial R) := AmplitudeTwo.scalar.comp C

private theorem scalarFrequency_comp (f : R →+* S) :
    (amplitudeMap (laurentCoefficients f)).comp (scalarFrequency R) = (scalarFrequency S).comp f := by
  ext r : 1
  apply AmplitudeTwo.ext
  · exact laurentCoefficients_C f r
  · exact map_zero _
  · exact map_zero _

private theorem amplitudeFrequencyAngle_map (f : R →+* S) (z : AmplitudeTwo (LaurentPolynomial R)) :
    amplitudeMap (laurentCoefficients f) (evaluatedFrequencyAngle (T 1) z) =
      evaluatedFrequencyAngle (T 1) (amplitudeMap (laurentCoefficients f) z) := by
  apply AmplitudeTwo.ext <;>
    simp [amplitudeMap,evaluatedFrequencyAngle,AmplitudeTwo.angle,map_ofNat]

private theorem amplitudeInverse_map (f : R →+* S) (z : AmplitudeTwo (LaurentPolynomial R)) :
    amplitudeMap (laurentCoefficients f) (amplitudeInverse z 1) =
      amplitudeInverse (amplitudeMap (laurentCoefficients f) z) 1 := by
  apply AmplitudeTwo.ext <;> simp [amplitudeMap,amplitudeInverse]

private def rowsOnQuadraticFrequency (P : CircularRecurrenceScalars R)
    (κ τ ν σ : AmplitudeTwo (LaurentPolynomial R)) (j : Fin 3) :
    AmplitudeTwo (LaurentPolynomial R) :=
  let D : AmplitudeTwo (LaurentPolynomial R) →+ AmplitudeTwo (LaurentPolynomial R) :=
    evaluatedFrequencyAngle (T 1)
  (P.map (scalarFrequency R)).rows D (AddMonoidAlgebra.map D) κ τ ν σ j

private theorem rowsOnQuadraticFrequency_map (P : CircularRecurrenceScalars R) (f : R →+* S)
    (κ τ ν σ : AmplitudeTwo (LaurentPolynomial R)) (j : Fin 3) :
    let F := amplitudeMap (laurentCoefficients f)
    F (rowsOnQuadraticFrequency P κ τ ν σ j) =
      rowsOnQuadraticFrequency (P.map f) (F κ) (F τ) (F ν) (F σ) j := by
  intro F
  let D := evaluatedFrequencyAngle (T (R := R) 1)
  let E := evaluatedFrequencyAngle (T (R := S) 1)
  have hD : ∀ a, F (D a) = E (F a) := amplitudeFrequencyAngle_map f
  have hA (p : DiskPolynomial (AmplitudeTwo (LaurentPolynomial R))) :
      MvPolynomial.map F (AddMonoidAlgebra.map D p) = AddMonoidAlgebra.map E (MvPolynomial.map F p) := by
    apply MvPolynomial.ext
    intro i
    simp only [MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply,hD]
  have hP : (P.map (scalarFrequency R)).map F = (P.map f).map (scalarFrequency S) := by
    rw [CircularRecurrenceScalars.map_comp,CircularRecurrenceScalars.map_comp,scalarFrequency_comp]
  have h := (P.map (scalarFrequency R)).map_rows F D E _ _ hD hA κ τ ν σ j
  rw [hP] at h
  exact h

/-- The quadratic closure with canonical first-mode Laurent curvature
and torsion. Those amplitudes may already have been formed in the
common coefficient ring. -/
def CircularRecurrenceScalars.canonicalRows (P : CircularRecurrenceScalars R)
    (k t : LaurentPolynomial R) (j : Fin 3) : AmplitudeTwo (LaurentPolynomial R) :=
  let σ := T (-1)*(-(C (2*P.w*(1-P.eta^4))*k+C (2*P.eta^2)*t))
  let σ₂ := C P.half*T (-1)*(-(C P.w*(σ^2+C (7*P.eta^4-3)*k^2)-C (4*P.eta^2)*k*t))
  let κ : AmplitudeTwo (LaurentPolynomial R) := ⟨1,k,0⟩
  rowsOnQuadraticFrequency P κ ⟨0,t,0⟩ (amplitudeInverse κ 1) ⟨0,σ,σ₂⟩ j

theorem CircularRecurrenceScalars.map_canonicalRows (P : CircularRecurrenceScalars R) (f : R →+* S)
    (k t : LaurentPolynomial R) (j : Fin 3) :
    amplitudeMap (laurentCoefficients f) (P.canonicalRows k t j) =
      (P.map f).canonicalRows (laurentCoefficients f k) (laurentCoefficients f t) j := by
  unfold canonicalRows
  dsimp only
  rw [rowsOnQuadraticFrequency_map P f,amplitudeInverse_map]
  simp [amplitudeMap,CircularRecurrenceScalars.map,map_ofNat]

theorem CircularRecurrenceScalars.canonicalRows_eq {K : Type*} [Field K]
    (P : CircularRecurrenceScalars K) (x : CircularParameters K) (y : CircularCompletion K)
    (hw : P.w = x.w) (hEta : P.eta = x.eta) (hHalf : P.half = (2 : K)⁻¹) (j : Fin 3)
    (hRows : let ι := scalarFrequency K
      let D := evaluatedFrequencyAngle (T (R := K) 1)
      let angle (p : DiskPolynomial (AmplitudeTwo (LaurentPolynomial K))) := AddMonoidAlgebra.map D p
      ∀ a b c d, (P.map ι).rows D angle a b c d j = circularCompatibilityRows x y ι D angle a b c d j) :
    P.canonicalRows (circularCanonicalCurvature x y) (circularCanonicalTorsion x y) j =
      circularCanonicalRowsRaw x y j := by
  dsimp only at hRows
  simp only [canonicalRows,rowsOnQuadraticFrequency,hRows,circularCanonicalRowsRaw,
    circularCanonicalTiltFirst,circularCanonicalTiltSecond,hw,hEta,hHalf]

/-- The paper's determinant formed wholly in the common ring, using
the same reciprocal of two for the doubled columns and Riccati step. -/
def CircularRecurrenceScalars.canonicalDet (P : CircularRecurrenceScalars R) : LaurentPolynomial R :=
  let k := T 2 * P.linearRows 1 1 0 1 0
  let t := -(T 2 * P.linearRows 1 1 1 0 0)
  Pressure.detThree (fun j => ![P.linearRows 2 P.half 1 0 j,P.linearRows 2 P.half 0 1 j,
    (P.canonicalRows k t j).quadratic])

theorem CircularRecurrenceScalars.map_canonicalDet (P : CircularRecurrenceScalars R) (f : R →+* S) :
    laurentCoefficients f P.canonicalDet = (P.map f).canonicalDet := by
  have hQ (k t : LaurentPolynomial R) (j : Fin 3) :
      laurentCoefficients f (P.canonicalRows k t j).quadratic =
        ((P.map f).canonicalRows (laurentCoefficients f k) (laurentCoefficients f t) j).quadratic :=
    congrArg AmplitudeTwo.quadratic (P.map_canonicalRows f k t j)
  simp [canonicalDet,Pressure.detThree,map_ofNat,map_linearRows,hQ,CircularRecurrenceScalars.map]

theorem CircularRecurrenceScalars.canonicalDet_eq {K : Type*} [Field K]
    (P : CircularRecurrenceScalars K) (x : CircularParameters K) (y : CircularCompletion K)
    (hFirst : ∀ k t j, P.linearRows 1 1 k t j = circularLinearFrequencyRows x y 1 k t j)
    (hDoubled : ∀ k t j, P.linearRows 2 P.half k t j = circularLinearFrequencyRows x y 2 k t j)
    (hQ : ∀ j, P.canonicalRows (circularCanonicalCurvature x y) (circularCanonicalTorsion x y) j =
      circularCanonicalRowsRaw x y j) : P.canonicalDet = circularCanonicalObstructionRaw x y := by
  simp only [circularCanonicalCurvature,circularCanonicalTorsion] at hQ
  simp only [canonicalDet,hFirst,hDoubled,hQ,circularCanonicalObstructionRaw]

end

end GarrenBoozer.Generic
