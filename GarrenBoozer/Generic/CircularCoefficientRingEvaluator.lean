import GarrenBoozer.Generic.CircularCoefficientEvaluator
import GarrenBoozer.Generic.CircularScalarRecurrence

namespace GarrenBoozer.Generic.DiskCoefficientEvaluation

open NearAxis MvPolynomial

variable {R : Type*} [CommRing R]

def particularStepWithConstants (n : ℕ) (q : Shape R) (D : R → R)
    (κ τ κInv normalInv half : R) (invSucc : ℕ → R) (P : Targets R) : Shape R :=
  let A := homogeneous n (q.rawCovariant 1 κ τ P.pitch P.covU 0)
  let B := homogeneous n (q.rawCovariant 1 κ τ P.pitch P.covV 1)
  let z := cache (n+1) (-(u*A+v*B)*scalar (invSucc n))
  let qZ := q+shapeTerm D 2 z
  let x := cache (n+1) (homogeneous (n+1) (qZ.rawMetric 1 κ τ P.pitch P.metric)*scalar (half*κInv))
  let qX := qZ+shapeTerm D 0 x
  let y := cache (n+1) (primitiveV invSucc (-homogeneous n (qX.rawJacobian 1 κ τ P.jacobian)*scalar normalInv))
  qX+shapeTerm D 1 y

theorem shapeOfPolynomial_stepWithConstants (P : CircularRecurrenceScalars R) (n : ℕ)
    (q : DiskJetData R) (D : R →+ R) (κ τ κInv normalInv : R) :
    shapeOfPolynomial (P.step n q (AddMonoidAlgebra.map D) κ τ κInv normalInv) =
      particularStepWithConstants n (shapeOfPolynomial q) D κ τ κInv normalInv P.half P.invSucc
        (targetsOfPolynomial P.targets) := by
  simp only [CircularRecurrenceScalars.step,triangularShapeCoefficients,particularStepWithConstants,
    targetsOfPolynomial,shapeOfPolynomial_add,shapeOfPolynomial_term,ofPolynomial_rawCovariant,
    ofPolynomial_rawMetric,ofPolynomial_rawJacobian,ofPolynomial_add,ofPolynomial_neg,ofPolynomial_mul,
    ofPolynomial_homogeneous,ofPolynomial_u,ofPolynomial_v,ofPolynomial_scalar,ofPolynomial_primitive,
    monomial_zero,add_zero,cache_eq]

/-- The same retained recurrence in a coefficient ring with supplied scalar
inverses. The operations also apply to a finite power-coordinate quotient. -/
def rowsWithConstants (P : Targets R) (eta etaInv w invTwoW invSixW half : R)
    (invSucc : ℕ → R) (D : R → R) (κ τ κInv σ : R) : Fin 3 → R :=
  let a := eta*κInv
  let c := κ*etaInv
  let b := σ*c
  let q₁ := leading a b c (D a) (D b) (D c)
  let q₂ := particularStepWithConstants 1 q₁ D κ τ κInv c half invSucc P
  let F₂ := cache 1 (q₂.curlRow 2 1 κ τ P.pitch P.covU P.covV)
  let h₂ := F₂.coeff 0 1*(a*invTwoW)
  let q₃ := particularStepWithConstants 2 (q₂+freeBinormal 0 h₂ (D h₂)) D κ τ κInv c half invSucc P
  let F₃ := cache 2 (q₃.curlRow 3 1 κ τ P.pitch P.covU P.covV)
  let h₃ := F₃.coeff 1 1*(a*invSixW)
  let b₀ := 2*b*w-D c
  ![F₂.coeff 1 0+2*(c*D h₂+b₀*h₂),F₃.coeff 2 0+3*(c*D h₃+b₀*h₃),F₃.coeff 0 2]

theorem rowsWithConstants_eq (P : CircularRecurrenceScalars R) (D : R →+ R)
    (κ τ κInv σ : R) :
    rowsWithConstants (targetsOfPolynomial P.targets) P.eta P.etaInv P.w P.invTwoW P.invSixW P.half
      P.invSucc D κ τ κInv σ = P.rows D (AddMonoidAlgebra.map D) κ τ κInv σ := by
  have hPitch : ofPolynomial P.targets.pitch = (targetsOfPolynomial P.targets).pitch := rfl
  have hU : ofPolynomial P.targets.covariantU = (targetsOfPolynomial P.targets).covU := rfl
  have hV : ofPolynomial P.targets.covariantV = (targetsOfPolynomial P.targets).covV := rfl
  unfold rowsWithConstants CircularRecurrenceScalars.rows
  simp only [← ofPolynomial_coeff,ofPolynomial_curlRow,shapeOfPolynomial_stepWithConstants,
    shapeOfPolynomial_add,shapeOfPolynomial_freeBinormal,shapeOfPolynomial_leading,hPitch,hU,hV,cache_eq]

end GarrenBoozer.Generic.DiskCoefficientEvaluation
