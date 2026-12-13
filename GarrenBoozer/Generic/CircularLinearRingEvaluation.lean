import GarrenBoozer.Generic.CircularScalarTargets
import GarrenBoozer.Generic.CircularLinearReduction
import GarrenBoozer.Generic.LinearCoefficientSpecialization

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

variable {A R S K : Type*} [CommRing A] [CommRing R] [CommRing S] [Field K]

private def squareZeroScalarMap (f : R →+* S) : TrivSqZeroExt R R →+* TrivSqZeroExt S S where
  toFun p := ⟨f p.fst,f p.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' a b := TrivSqZeroExt.ext (map_add f a.fst b.fst) (map_add f a.snd b.snd)
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul f a.fst b.fst
    · change f (a.fst*b.snd+a.snd*b.fst) = f a.fst*f b.snd+f a.snd*f b.fst
      rw [map_add,map_mul,map_mul]

/-- First-order compatibility evaluated from a common coefficient ring at a
unit frequency. This representation uses no division in the coefficient ring. -/
noncomputable def CircularRecurrenceScalars.firstAtUnit (P : CircularRecurrenceScalars A) (ι : A →+* R)
    (d : Rˣ) (k t : A) (j : Fin 3) : R :=
  let Q := P.map ((TrivSqZeroExt.inlHom R R).comp ι)
  let D := linearCoefficientAngle d.val
  let σ := -(2*P.w*(1-P.eta^4)*k+2*P.eta^2*t)
  (Q.rows D (AddMonoidAlgebra.map D) ⟨1,ι k⟩ ⟨0,ι t⟩ ⟨1,ι (-k)⟩ ⟨0,ι σ*d⁻¹.val⟩ j).snd

theorem CircularRecurrenceScalars.firstAtUnit_map (P : CircularRecurrenceScalars A) (ι : A →+* R)
    (d : Rˣ) (k t : A) (j : Fin 3) (g : R →+* S) :
    g (P.firstAtUnit ι d k t j) = P.firstAtUnit (g.comp ι) (Units.map g.toMonoidHom d) k t j := by
  let F := squareZeroScalarMap g
  let iR := (TrivSqZeroExt.inlHom R R).comp ι
  let iS := (TrivSqZeroExt.inlHom S S).comp (g.comp ι)
  let D := linearCoefficientAngle d.val
  let E := linearCoefficientAngle (g d.val)
  let σ := -(2*P.w*(1-P.eta^4)*k+2*P.eta^2*t)
  have hDE (a : TrivSqZeroExt R R) : F (D a) = E (F a) := by
    apply TrivSqZeroExt.ext
    · exact map_zero g
    · exact map_mul g d.val a.snd
  have hAngle (p : DiskPolynomial (TrivSqZeroExt R R)) :
      MvPolynomial.map F (AddMonoidAlgebra.map D p) = AddMonoidAlgebra.map E (MvPolynomial.map F p) := by
    apply MvPolynomial.ext
    intro a
    simpa only [MvPolynomial.coeff_map,coeff_addMonoidAlgebraMap] using hDE (p.coeff a)
  have hF : F.comp iR = iS := by
    apply RingHom.ext
    intro a
    exact TrivSqZeroExt.ext rfl (map_zero g)
  have hP : (P.map iR).map F = P.map iS := by
    rw [CircularRecurrenceScalars.map_comp,hF]
  have hK : F (⟨1,ι k⟩ : TrivSqZeroExt R R) = ⟨1,(g.comp ι) k⟩ :=
    TrivSqZeroExt.ext (map_one g) rfl
  have hT : F (⟨0,ι t⟩ : TrivSqZeroExt R R) = ⟨0,(g.comp ι) t⟩ :=
    TrivSqZeroExt.ext (map_zero g) rfl
  have hNu : F (⟨1,ι (-k)⟩ : TrivSqZeroExt R R) = ⟨1,(g.comp ι) (-k)⟩ :=
    TrivSqZeroExt.ext (map_one g) rfl
  have hTilt : F (⟨0,ι σ*d⁻¹.val⟩ : TrivSqZeroExt R R) =
      ⟨0,(g.comp ι) σ*(Units.map g.toMonoidHom d)⁻¹.val⟩ :=
    TrivSqZeroExt.ext (map_zero g) (map_mul g _ _)
  have h := (P.map iR).map_rows F D E _ _ hDE hAngle
    ⟨1,ι k⟩ ⟨0,ι t⟩ ⟨1,ι (-k)⟩ ⟨0,ι σ*d⁻¹.val⟩ j
  rw [hP,hK,hT,hNu,hTilt] at h
  exact congrArg TrivSqZeroExt.snd h

theorem CircularRecurrenceScalars.fromRing_firstAtUnit
    (x : CircularParameters A) (y : CircularCompletion A) (f : A →+* K) (ι : K →+* R)
    (w wInv etaInv half third : A) (hw : f w = (x.map f).w)
    (hW : f wInv = (f w)⁻¹) (hEta : f etaInv = (f x.eta)⁻¹)
    (hHalf : f half = (2 : K)⁻¹) (hThird : f third = (3 : K)⁻¹)
    (d : Rˣ) (k t : A) (j : Fin 3) :
    (fromRing x y w wInv etaInv half third).firstAtUnit (ι.comp f) d k t j =
      circularLinearCoefficientRows (x.map f) (y.map f) ι d 1 (f k) (f t) j := by
  let P := fromRing x y w wInv etaInv half third
  let D := linearCoefficientAngle d.val
  let θ : DiskPolynomial (TrivSqZeroExt R R) → DiskPolynomial (TrivSqZeroExt R R) := AddMonoidAlgebra.map D
  let σ := -(2*P.w*(1-P.eta^4)*k+2*P.eta^2*t)
  have hσ : f σ = -(2*(x.map f).w*(1-(x.map f).eta^4)*f k+2*(x.map f).eta^2*f t) := by
    simp only [σ,P,fromRing,CircularParameters.map,map_neg,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat,hw]
  have h := fromRing_specializes x y f ((TrivSqZeroExt.inlHom R R).comp ι)
    w wInv etaInv half third hw hW hEta hHalf hThird D θ
    ⟨1,ι (f k)⟩ ⟨0,ι (f t)⟩ ⟨1,ι (f (-k))⟩ ⟨0,ι (f σ)*d⁻¹.val⟩
  have h' := congrArg TrivSqZeroExt.snd (congrFun h j)
  let U := (TrivSqZeroExt.inlHom R R).comp ι
  have hRows := DiskCoefficientEvaluation.rows_eq (x.map f) (y.map f) U D
    ⟨1,ι (f k)⟩ ⟨0,ι (f t)⟩ ⟨1,ι (f (-k))⟩ ⟨0,ι (f σ)*d⁻¹.val⟩ j
  have hResult : circularLinearCoefficientRows (x.map f) (y.map f) ι d 1 (f k) (f t) j =
      (DiskCoefficientEvaluation.rows (x.map f) (y.map f) U D
        ⟨1,ι (f k)⟩ ⟨0,ι (f t)⟩ ⟨1,ι (f (-k))⟩ ⟨0,ι (f σ)*d⁻¹.val⟩ j).snd := by
    simp only [circularLinearCoefficientRows,map_one,one_mul,div_one,map_neg,hσ]
    rfl
  exact h'.trans ((congrArg TrivSqZeroExt.snd hRows).symm.trans hResult.symm)

end GarrenBoozer.Generic
