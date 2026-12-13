import GarrenBoozer.Generic.CircularEvaluatorNaturality

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Finsupp

noncomputable section

/-- Scalar inputs to the circular recurrence. Division is completed
before the recurrence, so it can run over a localization and specialize
into two fields of different characteristic. -/
structure CircularRecurrenceScalars (R : Type*) [CommRing R] where
  targets : CircularTargets R
  eta : R
  etaInv : R
  w : R
  invTwoW : R
  invSixW : R
  half : R
  invSucc : ℕ → R

namespace CircularRecurrenceScalars

variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]

def ofParameters (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* R) :
    CircularRecurrenceScalars R :=
  ⟨circularTargets x y ι, ι x.eta, ι x.eta⁻¹, ι x.w, ι ((2*x.w)⁻¹), ι ((6*x.w)⁻¹),
    ι (1/2), fun j => ι (((j : K)+1)⁻¹)⟩

def map (f : R →+* S) (P : CircularRecurrenceScalars R) : CircularRecurrenceScalars S :=
  ⟨P.targets.map f, f P.eta, f P.etaInv, f P.w, f P.invTwoW, f P.invSixW, f P.half, f ∘ P.invSucc⟩

def step (P : CircularRecurrenceScalars R) (n : ℕ) (q : DiskJetData R)
    (D : DiskPolynomial R → DiskPolynomial R) (κ τ κInv normalInv : R) : DiskJetData R :=
  let t := P.targets
  let v := triangularShapeCoefficients (n := n) q D 1 κ τ (P.invSucc n)
    (P.half*κInv) normalInv 0 P.invSucc t.pitch t.covariantU t.covariantV t.metric t.jacobian
  ((q+singleShapeTerm D 2 v.1)+singleShapeTerm D 0 v.2.1)+singleShapeTerm D 1 v.2.2

def rows (P : CircularRecurrenceScalars R) (D : R → R)
    (angle : DiskPolynomial R → DiskPolynomial R) (κ τ κInv σ : R) : Fin 3 → R :=
  let t := P.targets
  let a := P.eta*κInv
  let c := κ*P.etaInv
  let b := σ*c
  let q₁ := leadingPlanarEllipse a b c (D a) (D b) (D c)
  let q₂ := P.step 1 q₁ angle κ τ κInv c
  let F₂ := q₂.curlRow 2 1 κ τ t.pitch t.covariantU t.covariantV
  let h₂ := transverseCoefficient F₂ 0 1*(a*P.invTwoW)
  let q₂' := q₂+freeBinormalData 0 h₂ (D h₂)
  let q₃ := P.step 2 q₂' angle κ τ κInv c
  let F₃ := q₃.curlRow 3 1 κ τ t.pitch t.covariantU t.covariantV
  let h₃ := transverseCoefficient F₃ 1 1*(a*P.invSixW)
  let b₀ := 2*b*P.w-D c
  ![transverseCoefficient F₂ 1 0+2*(c*D h₂+b₀*h₂),
    transverseCoefficient F₃ 2 0+3*(c*D h₃+b₀*h₃),
    transverseCoefficient F₃ 0 2]

set_option maxRecDepth 1024 in
theorem ofParameters_rows (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* R)
    (D : R → R) (angle : DiskPolynomial R → DiskPolynomial R) (κ τ κInv σ : R) :
    (ofParameters x y ι).rows D angle κ τ κInv σ =
      circularCompatibilityRows x y ι D angle κ τ κInv σ := by
  simp only [rows,step,ofParameters,circularCompatibilityRows,circularParticularStep]

theorem map_step (P : CircularRecurrenceScalars R) (f : R →+* S) (n : ℕ) (q : DiskJetData R)
    (D : DiskPolynomial R → DiskPolynomial R) (E : DiskPolynomial S → DiskPolynomial S)
    (hDE : ∀ p, MvPolynomial.map f (D p) = E (MvPolynomial.map f p))
    (κ τ κInv normalInv : R) :
    (P.step n q D κ τ κInv normalInv).map f =
      (P.map f).step n (q.map f) E (f κ) (f τ) (f κInv) (f normalInv) := by
  have h := map_triangularShapeCoefficients f (n := n) q D E hDE 1 κ τ (P.invSucc n)
    (P.half*κInv) normalInv 0 P.invSucc
    P.targets.pitch P.targets.covariantU P.targets.covariantV P.targets.metric P.targets.jacobian
  rw [map_one f,map_zero f,map_mul f] at h
  have hz := congrArg Prod.fst h
  have hx := congrArg (fun v => v.2.1) h
  have hy := congrArg (fun v => v.2.2) h
  dsimp only [] at hz hx hy
  simp only [step, DiskJetData.map_add, map_singleShapeTerm f D E hDE]
  exact congrArg₂ (·+·)
    (congrArg₂ (·+·) (congrArg (fun z => q.map f+singleShapeTerm E 2 z) hz)
      (congrArg (singleShapeTerm E 0) hx))
    (congrArg (singleShapeTerm E 1) hy)

private theorem map_ellipse (f : R →+* S) (a b c da db dc : R) :
    (leadingPlanarEllipse a b c da db dc).map f =
      leadingPlanarEllipse (f a) (f b) (f c) (f da) (f db) (f dc) := by
  apply congrArg₂ DiskJetData.mk <;> funext j <;> fin_cases j <;>
    simp [leadingPlanarEllipse,uPoly,vPoly]

theorem map_rows (P : CircularRecurrenceScalars R) (f : R →+* S)
    (D : R → R) (E : S → S) (angle : DiskPolynomial R → DiskPolynomial R)
    (angle' : DiskPolynomial S → DiskPolynomial S)
    (hDE : ∀ a, f (D a) = E (f a))
    (hAngle : ∀ p, MvPolynomial.map f (angle p) = angle' (MvPolynomial.map f p))
    (κ τ κInv σ : R) (j : Fin 3) :
    f (P.rows D angle κ τ κInv σ j) =
      (P.map f).rows E angle' (f κ) (f τ) (f κInv) (f σ) j := by
  fin_cases j <;>
    simp [rows,map_step P f _ _ angle angle' hAngle,map_ellipse,hDE,map_transverseCoefficient,
      map_diskCurlRow,map_freeBinormalData,DiskJetData.map_add,map,CircularTargets.map,map_ofNat]

private theorem primitiveVWith_congr_below {n : ℕ} (inv inv' : ℕ → R) {p : DiskPolynomial R}
    (hp : p.IsHomogeneous n) (h : ∀ j ≤ n, inv j = inv' j) :
    primitiveVWith inv p = primitiveVWith inv' p := by
  unfold primitiveVWith
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : d.degree = n := by
    rw [degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two] at hd'
  rw [h (d 1) (by omega)]

private theorem neg_component_mulC_homogeneous (n : ℕ) (p : DiskPolynomial R) (s : R) :
    (-(homogeneousComponent n p)*C s).IsHomogeneous n := by
  rw [mul_comm]
  exact (homogeneousComponent_isHomogeneous n p).neg.C_mul s

private theorem triangular_congr_invSucc (n : ℕ) (q : DiskJetData R)
    (D : DiskPolynomial R → DiskPolynomial R) (L κ τ ΛZ ΛX ΛY : R)
    (inv inv' : ℕ → R) (h : ∀ j ≤ n, inv j = inv' j)
    (pitch u v metric J : DiskPolynomial R) :
    triangularShapeCoefficients (n := n) q D L κ τ ΛZ ΛX ΛY 0 inv pitch u v metric J =
      triangularShapeCoefficients (n := n) q D L κ τ ΛZ ΛX ΛY 0 inv' pitch u v metric J := by
  simp only [triangularShapeCoefficients,monomial_zero,add_zero,Prod.mk.injEq,true_and]
  apply primitiveVWith_congr_below _ _ _ h
  apply neg_component_mulC_homogeneous

/-- A homogeneous step of degree n+1 uses only reciprocals of the
integers from 1 through n+1. -/
theorem step_congr_invSucc (P : CircularRecurrenceScalars R) (inv : ℕ → R)
    (n : ℕ) (h : ∀ j ≤ n, P.invSucc j = inv j) (q : DiskJetData R)
    (D : DiskPolynomial R → DiskPolynomial R) (κ τ κInv normalInv : R) :
    P.step n q D κ τ κInv normalInv =
      {P with invSucc := inv}.step n q D κ τ κInv normalInv := by
  simp only [step,h n le_rfl,triangular_congr_invSucc n q D 1 κ τ (inv n) (P.half*κInv) normalInv
    P.invSucc inv h]

theorem rows_congr_invSucc (P : CircularRecurrenceScalars R) (inv : ℕ → R)
    (h : ∀ j ≤ 2, P.invSucc j = inv j) (D : R → R)
    (angle : DiskPolynomial R → DiskPolynomial R) (κ τ κInv σ : R) :
    P.rows D angle κ τ κInv σ = {P with invSucc := inv}.rows D angle κ τ κInv σ := by
  have h₁ := P.step_congr_invSucc inv 1 (fun j hj => h j (by omega))
  have h₂ := P.step_congr_invSucc inv 2 h
  simp only [rows,h₁,h₂]

end CircularRecurrenceScalars

end

end GarrenBoozer.Generic
