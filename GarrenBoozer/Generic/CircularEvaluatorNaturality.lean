import GarrenBoozer.Generic.CircularEvaluator
import GarrenBoozer.NearAxis.EvaluatorNaturality

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K R : Type*} [Field K] [CommRing R]

section ChangeScalars

variable {S : Type*} [CommRing S]

def CircularTargets.map (f : R →+* S) (p : CircularTargets R) : CircularTargets S :=
  ⟨MvPolynomial.map f p.pitch, MvPolynomial.map f p.metric,
    MvPolynomial.map f p.jacobian, MvPolynomial.map f p.covariantU,
    MvPolynomial.map f p.covariantV⟩

@[simp] theorem circularTargets_map (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (f : R →+* S) :
    (circularTargets x y ι).map f = circularTargets x y (f.comp ι) := by
  simp [circularTargets, CircularTargets.map, uPoly, vPoly, MvPolynomial.map_map]

@[simp] theorem circularTargets_map_pitch (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (f : R →+* S) :
    MvPolynomial.map f (circularTargets x y ι).pitch = (circularTargets x y (f.comp ι)).pitch :=
  congrArg CircularTargets.pitch (circularTargets_map x y ι f)

@[simp] theorem circularTargets_map_covariantU (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (f : R →+* S) :
    MvPolynomial.map f (circularTargets x y ι).covariantU = (circularTargets x y (f.comp ι)).covariantU :=
  congrArg CircularTargets.covariantU (circularTargets_map x y ι f)

@[simp] theorem circularTargets_map_covariantV (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (f : R →+* S) :
    MvPolynomial.map f (circularTargets x y ι).covariantV = (circularTargets x y (f.comp ι)).covariantV :=
  congrArg CircularTargets.covariantV (circularTargets_map x y ι f)

theorem circularParticularStep_map (f : R →+* S) (n : ℕ) (ι : K →+* R) (q : DiskJetData R)
    (D : DiskPolynomial R → DiskPolynomial R) (E : DiskPolynomial S → DiskPolynomial S)
    (hDE : ∀ p, MvPolynomial.map f (D p) = E (MvPolynomial.map f p))
    (κ τ κInv normalInv : R) (P : CircularTargets R) :
    (circularParticularStep n ι q D κ τ κInv normalInv P).map f =
      circularParticularStep n (f.comp ι) (q.map f) E (f κ) (f τ) (f κInv) (f normalInv) (P.map f) := by
  have h := map_triangularShapeCoefficients f (n := n) q D E hDE 1 κ τ (ι (((n : K)+1)⁻¹))
    (ι (1/2)*κInv) normalInv 0 (fun j => ι (((j : K)+1)⁻¹))
    P.pitch P.covariantU P.covariantV P.metric P.jacobian
  rw [map_one f, map_zero f, map_mul f (ι (1/2)) κInv] at h
  have hz := congrArg Prod.fst h
  have hx := congrArg (fun v => v.2.1) h
  have hy := congrArg (fun v => v.2.2) h
  dsimp only [] at hz hx hy
  simp only [circularParticularStep, DiskJetData.map_add, map_singleShapeTerm f D E hDE,
    CircularTargets.map, RingHom.comp_apply, Function.comp_def]
  exact congrArg₂ (·+·)
    (congrArg₂ (·+·) (congrArg (fun z => q.map f+singleShapeTerm E 2 z) hz)
      (congrArg (singleShapeTerm E 0) hx))
    (congrArg (singleShapeTerm E 1) hy)

private theorem leadingPlanarEllipse_map (f : R →+* S) (a b c da db dc : R) :
    (leadingPlanarEllipse a b c da db dc).map f =
      leadingPlanarEllipse (f a) (f b) (f c) (f da) (f db) (f dc) := by
  apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
    simp [leadingPlanarEllipse, uPoly, vPoly]

theorem circularCompatibilityRows_map (f : R →+* S)
    (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* R)
    (D : R → R) (D' : S → S) (angle : DiskPolynomial R → DiskPolynomial R)
    (angle' : DiskPolynomial S → DiskPolynomial S)
    (hD : ∀ a, f (D a) = D' (f a))
    (hAngle : ∀ p, MvPolynomial.map f (angle p) = angle' (MvPolynomial.map f p))
    (κ τ κInv σ : R) (j : Fin 3) :
    f (circularCompatibilityRows x y ι D angle κ τ κInv σ j) =
      circularCompatibilityRows x y (f.comp ι) D' angle' (f κ) (f τ) (f κInv) (f σ) j := by
  fin_cases j <;>
    simp [circularCompatibilityRows, circularParticularStep_map f _ ι _ angle angle' hAngle,
      leadingPlanarEllipse_map, hD, map_transverseCoefficient, map_diskCurlRow, map_freeBinormalData,
      map_ofNat, circularTargets_map]

end ChangeScalars

end

end GarrenBoozer.Generic
