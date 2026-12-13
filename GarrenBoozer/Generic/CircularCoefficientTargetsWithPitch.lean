import GarrenBoozer.Generic.CircularCoefficientRingEvaluator
import GarrenBoozer.Generic.CircularCoefficientTargetMap
import GarrenBoozer.Generic.CircularFrequencyEvaluation
import GarrenBoozer.Generic.CircularLinearReduction
import GarrenBoozer.Generic.CircularLinearRingEvaluation
import GarrenBoozer.NearAxis.QuadraticAmplitudePolynomial

namespace GarrenBoozer.Generic.DiskCoefficientEvaluation

open NearAxis

variable {A R : Type*} [CommRing A] [CommRing R]

/-- Coefficient form of the five targets with pitch and its inverse supplied. -/
def targetsWithPitch (x : CircularParameters A) (y : CircularCompletion A)
    (w invW : A) : Targets A :=
  let a := x.eta
  let p := x.pressureTwo
  let r : Coefficients A := u^2+v^2
  let b₁ := scalar a*u
  let b₂ := scalar (y.mean+x.cosineTwo)*u^2+scalar (2*x.sineTwo)*u*v+
    scalar (y.mean-x.cosineTwo)*v^2
  let b₃ := scalar y.cubicU*u^3+scalar x.cubicUUV*u^2*v+
    scalar x.cubicUVV*u*v^2+scalar x.cubicVVV*v^3
  let H := 1-scalar p*r
  let T := H*(1-2*b₁+3*b₁^2-2*b₂-4*b₁^3+6*b₁*b₂-2*b₃)
  let β := scalar (-4*a*p*invW)*v+
    (scalar (2*p*x.sineTwo*invW)*u^2+scalar (p*(3*a^2-4*x.cosineTwo)*invW)*u*v+
      scalar (-2*p*x.sineTwo*invW)*v^2)
  let I := scalar x.currentTwo+scalar x.currentFour*r
  ⟨cache 3 (scalar w+scalar y.shear*r), cache 3 (H*T), cache 3 T,
    cache 3 (T*(β*u-I*v)), cache 3 (T*(β*v+I*u))⟩

theorem targetsOfPolynomial_circularTargetsWithPitch (x : CircularParameters A)
    (y : CircularCompletion A) (w invW : A) :
    targetsOfPolynomial (circularTargetsWithPitch x y w invW) = targetsWithPitch x y w invW := by
  simp only [targetsOfPolynomial, circularTargetsWithPitch, targetsWithPitch,
    ofPolynomial_add, ofPolynomial_sub, ofPolynomial_mul, ofPolynomial_pow, ofPolynomial_one,
    ofPolynomial_nat, ofPolynomial_scalar, ofPolynomial_u, ofPolynomial_v, cache_eq]

/-- Evaluate the constant and linear coefficients of a modal row with
a precomputed coefficient target table. -/
noncomputable def firstJetsWithTargets (P : CircularRecurrenceScalars A) (T : Targets A)
    (ι : A →+* R) (d : Rˣ) (k t : A) (j : Fin 3) : TrivSqZeroExt R R :=
  let E := (TrivSqZeroExt.inlHom R R).comp ι
  let Q := P.map E
  let D := linearCoefficientAngle d.val
  let σ := -(2*P.w*(1-P.eta^4)*k+2*P.eta^2*t)
  rowsWithConstants (T.map E) Q.eta Q.etaInv Q.w Q.invTwoW Q.invSixW Q.half Q.invSucc D
    ⟨1, ι k⟩ ⟨0, ι t⟩ ⟨1, ι (-k)⟩ ⟨0, ι σ*d⁻¹.val⟩ j

noncomputable def firstWithTargets (P : CircularRecurrenceScalars A) (T : Targets A)
    (ι : A →+* R) (d : Rˣ) (k t : A) (j : Fin 3) : R :=
  (firstJetsWithTargets P T ι d k t j).snd

private theorem firstJetsWithTargets_eq_rows (P : CircularRecurrenceScalars A) (T : Targets A)
    (hT : T = targetsOfPolynomial P.targets) (ι : A →+* R) (d : Rˣ) (k t : A) (j : Fin 3) :
    let Q := P.map ((TrivSqZeroExt.inlHom R R).comp ι)
    let D := linearCoefficientAngle d.val
    let σ := -(2*P.w*(1-P.eta^4)*k+2*P.eta^2*t)
    firstJetsWithTargets P T ι d k t j =
      Q.rows D (AddMonoidAlgebra.map D) ⟨1, ι k⟩ ⟨0, ι t⟩ ⟨1, ι (-k)⟩ ⟨0, ι σ*d⁻¹.val⟩ j := by
  intro Q D σ
  subst T
  let E := (TrivSqZeroExt.inlHom R R).comp ι
  have hmap : targetsOfPolynomial Q.targets = (targetsOfPolynomial P.targets).map E := by
    simp only [Q, E, CircularRecurrenceScalars.map, Targets.map, targetsOfPolynomial,
      CircularTargets.map, ofPolynomial_map]
  have h := rowsWithConstants_eq Q D ⟨1, ι k⟩ ⟨0, ι t⟩ ⟨1, ι (-k)⟩ ⟨0, ι σ*d⁻¹.val⟩
  rw [hmap] at h
  exact congrFun h j

theorem firstWithTargets_eq_firstAtUnit (P : CircularRecurrenceScalars A) (T : Targets A)
    (hT : T = targetsOfPolynomial P.targets) (ι : A →+* R) (d : Rˣ) (k t : A) (j : Fin 3) :
    firstWithTargets P T ι d k t j = P.firstAtUnit ι d k t j :=
  congrArg TrivSqZeroExt.snd (firstJetsWithTargets_eq_rows P T hT ι d k t j)

theorem firstJetsWithTargets_constant_eq (P : CircularRecurrenceScalars A) (T : Targets A)
    (hT : T = targetsOfPolynomial P.targets) (ι : A →+* R) (d : Rˣ) (k t : A) (j : Fin 3) :
    (firstJetsWithTargets P T ι d k t j).fst =
      (P.map ι).rows (fun _ => 0) (fun _ => 0) 1 0 1 0 j := by
  let E := (TrivSqZeroExt.inlHom R R).comp ι
  let Q := P.map E
  let D := linearCoefficientAngle d.val
  let F := (TrivSqZeroExt.fstHom R R R).toRingHom
  let σ := -(2*P.w*(1-P.eta^4)*k+2*P.eta^2*t)
  have hF : F.comp E = ι := by
    ext a : 1
    rfl
  have hAngle (p : DiskPolynomial (TrivSqZeroExt R R)) :
      MvPolynomial.map F (AddMonoidAlgebra.map D p) = 0 := by
    apply MvPolynomial.ext
    intro a
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_addMonoidAlgebraMap,
      AddMonoidAlgebra.coeff_zero]
    rfl
  have h := Q.map_rows F D (fun _ => 0) (AddMonoidAlgebra.map D) (fun _ => 0)
    (fun _ => rfl) hAngle ⟨1, ι k⟩ ⟨0, ι t⟩ ⟨1, ι (-k)⟩ ⟨0, ι σ*d⁻¹.val⟩ j
  change _ = ((P.map E).map F).rows (fun _ => 0) (fun _ => 0) 1 0 1 0 j at h
  rw [CircularRecurrenceScalars.map_comp, hF] at h
  rw [firstJetsWithTargets_eq_rows P T hT ι d k t j]
  exact h

private def linearAmplitudeHom : AmplitudeTwo R →+* TrivSqZeroExt R R where
  toFun p := ⟨p.constant, p.linear⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The linear response is unchanged by keeping the second amplitude
coefficient in the recurrence. -/
theorem firstAtUnit_eq_linearAmplitudeRows (P : CircularRecurrenceScalars A) (ι : A →+* R)
    (d : Rˣ) (k t : A) (k₂ t₂ inverse₂ tilt₂ : R) (j : Fin 3) :
    let Q := P.map (AmplitudeTwo.scalar.comp ι)
    let D := evaluatedFrequencyAngle d.val
    let σ := -(2*P.w*(1-P.eta^4)*k+2*P.eta^2*t)
    P.firstAtUnit ι d k t j =
      (Q.rows D (AddMonoidAlgebra.map D) ⟨1, ι k, k₂⟩ ⟨0, ι t, t₂⟩
        ⟨1, ι (-k), inverse₂⟩ ⟨0, ι σ*d⁻¹.val, tilt₂⟩ j).linear := by
  intro Q D σ
  let F : AmplitudeTwo R →+* TrivSqZeroExt R R := linearAmplitudeHom
  let E := linearCoefficientAngle d.val
  have hDE (p : AmplitudeTwo R) : F (D p) = E (F p) := rfl
  have hAngle (p : DiskPolynomial (AmplitudeTwo R)) :
      MvPolynomial.map F (AddMonoidAlgebra.map D p) = AddMonoidAlgebra.map E (MvPolynomial.map F p) := by
    apply MvPolynomial.ext
    intro a
    simpa only [MvPolynomial.coeff_map, MvPolynomial.coeff_addMonoidAlgebraMap] using hDE (p.coeff a)
  have hF : F.comp (AmplitudeTwo.scalar.comp ι) = (TrivSqZeroExt.inlHom R R).comp ι := by
    ext a : 1
    rfl
  have h := Q.map_rows F D E _ _ hDE hAngle
    ⟨1, ι k, k₂⟩ ⟨0, ι t, t₂⟩ ⟨1, ι (-k), inverse₂⟩ ⟨0, ι σ*d⁻¹.val, tilt₂⟩ j
  change F _ = ((P.map (AmplitudeTwo.scalar.comp ι)).map F).rows _ _ _ _ _ _ j at h
  rw [CircularRecurrenceScalars.map_comp, hF] at h
  exact (congrArg TrivSqZeroExt.snd h).symm

/-- The same trace gives the static rows by taking its constant coefficients. -/
theorem amplitudeRows_constant_eq (P : CircularRecurrenceScalars A) (ι : A →+* R) (d : R)
    (κ τ ν σ : AmplitudeTwo R) (hκ : κ.constant = 1) (hτ : τ.constant = 0)
    (hν : ν.constant = 1) (hσ : σ.constant = 0) (j : Fin 3) :
    let Q := P.map (AmplitudeTwo.scalar.comp ι)
    let D := evaluatedFrequencyAngle d
    (Q.rows D (AddMonoidAlgebra.map D) κ τ ν σ j).constant =
      (P.map ι).rows (fun _ => 0) (fun _ => 0) 1 0 1 0 j := by
  intro Q D
  let F := AmplitudeTwo.constantHom (R := R)
  have hF : F.comp (AmplitudeTwo.scalar.comp ι) = ι := by
    ext a : 1
    rfl
  have hAngle (p : DiskPolynomial (AmplitudeTwo R)) :
      MvPolynomial.map F (AddMonoidAlgebra.map D p) = 0 := by
    apply MvPolynomial.ext
    intro a
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_addMonoidAlgebraMap,
      AddMonoidAlgebra.coeff_zero]
    rfl
  have h := Q.map_rows F D (fun _ => 0) (AddMonoidAlgebra.map D) (fun _ => 0)
    (fun _ => rfl) hAngle κ τ ν σ j
  change _ = ((P.map (AmplitudeTwo.scalar.comp ι)).map F).rows (fun _ => 0) (fun _ => 0)
    κ.constant τ.constant ν.constant σ.constant j at h
  rw [CircularRecurrenceScalars.map_comp, hF, hκ, hτ, hν, hσ] at h
  exact h

end GarrenBoozer.Generic.DiskCoefficientEvaluation
