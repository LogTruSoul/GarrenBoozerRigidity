import GarrenBoozer.Generic.CircularParameters
import GarrenBoozer.NearAxis.TriangularEvaluator
import GarrenBoozer.NearAxis.PressureParticular
import GarrenBoozer.NearAxis.ClosureCoefficients
import GarrenBoozer.NearAxis.LeadingRiccati
import GarrenBoozer.NearAxis.EvaluatorNaturality

/-! A single polynomial evaluator of the manuscript's circular
compatibility rows. Its scalar ring can be a field, an amplitude ring,
or a Laurent-frequency amplitude ring. Only constant profile scalars
are divided in the source field. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

structure CircularCompletion (K : Type*) where
  mean : K
  cubicU : K
  shear : K

structure CircularTargets (R : Type*) [CommRing R] where
  pitch : DiskPolynomial R
  metric : DiskPolynomial R
  jacobian : DiskPolynomial R
  covariantU : DiskPolynomial R
  covariantV : DiskPolynomial R

variable {K R : Type*} [Field K] [CommRing R]

/-- The force-balance mean gives the quadratic coefficient of (H)
as (-p₂). Only this degree of (H) enters the four geometric rows.
The cubic target for the squared field-line length uses (H²/b²). -/
def circularTargets (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) : CircularTargets R :=
  let a := x.eta
  let w := x.w
  let p := x.pressureTwo
  let r : DiskPolynomial R := uPoly^2+vPoly^2
  let b₁ : DiskPolynomial R := C (ι a)*uPoly
  let b₂ : DiskPolynomial R := C (ι (y.mean+x.cosineTwo))*uPoly^2+
    C (ι (2*x.sineTwo))*uPoly*vPoly+C (ι (y.mean-x.cosineTwo))*vPoly^2
  let b₃ : DiskPolynomial R := C (ι y.cubicU)*uPoly^3+C (ι x.cubicUUV)*uPoly^2*vPoly+
    C (ι x.cubicUVV)*uPoly*vPoly^2+C (ι x.cubicVVV)*vPoly^3
  let inverseSquare := 1-2*b₁+3*b₁^2-2*b₂-4*b₁^3+6*b₁*b₂-2*b₃
  let H := 1-C (ι p)*r
  let T := H*inverseSquare
  let β := MvPolynomial.map ι (pressureBetaParticular a x.cosineTwo x.sineTwo p w 0 0)
  let J := C (ι x.currentTwo)+C (ι x.currentFour)*r
  ⟨C (ι w)+C (ι y.shear)*r, H*T, T, T*(β*uPoly-J*vPoly), T*(β*vPoly+J*uPoly)⟩

/-- The particular transverse shape without its pure-u binormal term. -/
def circularParticularStep (n : ℕ) (ι : K →+* R) (q : DiskJetData R)
    (angular : DiskPolynomial R → DiskPolynomial R) (κ τ κInv normalInv : R)
    (P : CircularTargets R) : DiskJetData R :=
  let invSucc := fun j : ℕ => ι (((j : K)+1)⁻¹)
  let v := triangularShapeCoefficients (n := n) q angular 1 κ τ (invSucc n)
    (ι (1/2)*κInv) normalInv 0 invSucc P.pitch P.covariantU P.covariantV P.metric P.jacobian
  ((q+singleShapeTerm angular 2 v.1)+singleShapeTerm angular 0 v.2.1)+singleShapeTerm angular 1 v.2.2

/-- The manuscript's three scalar closure rows, evaluated without
division by an expression depending on the Fourier frequency. -/
def circularCompatibilityRows (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) (D : R → R) (angular : DiskPolynomial R → DiskPolynomial R)
    (κ τ κInv σ : R) : Fin 3 → R :=
  let P := circularTargets x y ι
  let a := ι x.eta*κInv
  let c := κ*ι x.eta⁻¹
  let b := σ*c
  let q₁ := leadingPlanarEllipse a b c (D a) (D b) (D c)
  let q₂ := circularParticularStep 1 ι q₁ angular κ τ κInv c P
  let F₂ := q₂.curlRow 2 1 κ τ P.pitch P.covariantU P.covariantV
  let h₂ := transverseCoefficient F₂ 0 1*(a*ι ((2*x.w)⁻¹))
  let q₂' := q₂+freeBinormalData 0 h₂ (D h₂)
  let q₃ := circularParticularStep 2 ι q₂' angular κ τ κInv c P
  let F₃ := q₃.curlRow 3 1 κ τ P.pitch P.covariantU P.covariantV
  let h₃ := transverseCoefficient F₃ 1 1*(a*ι ((6*x.w)⁻¹))
  let b₀ := 2*b*ι x.w-D c
  ![transverseCoefficient F₂ 1 0+2*(c*D h₂+b₀*h₂),
    transverseCoefficient F₃ 2 0+3*(c*D h₃+b₀*h₃),
    transverseCoefficient F₃ 0 2]

/-- Exact constant-slice evaluation, with the toroidal derivatives zero. -/
def circularConstantRows (x : CircularParameters K) (y : CircularCompletion K) : Fin 3 → K :=
  circularCompatibilityRows x y (RingHom.id K) (fun _ => 0) (fun _ => 0) 1 0 1 0

/-- The two triangular affine solves in the constant equations. -/
def solveCircularCompletion (x : CircularParameters K) : CircularCompletion K :=
  let μ := -circularConstantRows x ⟨0, 0, 0⟩ 0/x.alpha
  let b := circularConstantRows x ⟨μ, 0, 0⟩
  let G := x.gamma
  ⟨μ, (G 0 1*b 2-G 1 1*b 1)/G.det, (G 1 0*b 1-G 0 0*b 2)/G.det⟩

theorem circularParameters_riccati (x : CircularParameters K) (h : x.Regular) :
    x.w*(1+x.eta^4) = 2*x.eta^2*x.currentTwo := by
  have h₀ : 1+x.eta^4 ≠ 0 := by
    intro h₀
    exact h (by simp [h₀])
  exact div_mul_cancel₀ _ h₀

end

end GarrenBoozer.Generic
