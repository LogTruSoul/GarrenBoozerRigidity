import GarrenBoozer.Generic.CircularEvaluator
import GarrenBoozer.Generic.DiskCoefficientEvaluation

/-! The exact scalar coefficient evaluator of the three circular rows. -/

namespace GarrenBoozer.Generic.DiskCoefficientEvaluation

open NearAxis Matrix MvPolynomial

variable {K R : Type*} [Field K] [CommRing R]

structure Shape (R : Type*) where
  shape : Fin 3 → Coefficients R
  toroidal : Fin 3 → Coefficients R

instance : Add (Shape R) := ⟨fun p q => ⟨p.shape+q.shape,p.toroidal+q.toroidal⟩⟩

def shapeTerm (D : R → R) (i : Fin 3) (p : Coefficients R) : Shape R :=
  ⟨Pi.single i p,Pi.single i (mapCoefficients D p)⟩

def leading (a b c a' b' c' : R) : Shape R :=
  ⟨![scalar a*u,scalar b*u+scalar c*v,0],![scalar a'*u,scalar b'*u+scalar c'*v,0]⟩

def vectorDot (p q : Fin 3 → Coefficients R) : Coefficients R := p 0*q 0+p 1*q 1+p 2*q 2

def vectorCross (p q : Fin 3 → Coefficients R) : Fin 3 → Coefficients R :=
  ![p 1*q 2-p 2*q 1,p 2*q 0-p 0*q 2,p 0*q 1-p 1*q 0]

def Shape.partial (q : Shape R) (j : Fin 2) : Fin 3 → Coefficients R := fun i => derivative j (q.shape i)

def Shape.toroidalChange (q : Shape R) (L κ τ : R) : Fin 3 → Coefficients R :=
  ![q.toroidal 0-scalar (L*τ)*q.shape 1+scalar (L*κ)*q.shape 2,
    q.toroidal 1+scalar (L*τ)*q.shape 0,q.toroidal 2-scalar (L*κ)*q.shape 0]

def Shape.toroidalTangent (q : Shape R) (L κ τ : R) : Fin 3 → Coefficients R :=
  ![0,0,scalar L]+q.toroidalChange L κ τ

def Shape.fieldLine (q : Shape R) (L κ τ : R) (pitch : Coefficients R) : Fin 3 → Coefficients R :=
  fun i => (![0,0,scalar L] : Fin 3 → Coefficients R) i+
    (q.toroidalChange L κ τ i+pitch*(u*q.partial 1 i-v*q.partial 0 i))

def Shape.rawJacobian (q : Shape R) (L κ τ : R) (rhs : Coefficients R) : Coefficients R :=
  vectorDot (vectorCross (q.partial 0) (q.partial 1)) (q.toroidalTangent L κ τ)-rhs

def Shape.rawMetric (q : Shape R) (L κ τ : R) (pitch rhs : Coefficients R) : Coefficients R :=
  vectorDot (q.fieldLine L κ τ pitch) (q.fieldLine L κ τ pitch)-rhs

def Shape.rawCovariant (q : Shape R) (L κ τ : R) (pitch rhs : Coefficients R) (j : Fin 2) : Coefficients R :=
  vectorDot (q.fieldLine L κ τ pitch) (q.partial j)-rhs

def Shape.curlRow (q : Shape R) (n : ℕ) (L κ τ : R) (pitch rhsU rhsV : Coefficients R) : Coefficients R :=
  derivative 0 (homogeneous n (q.rawCovariant L κ τ pitch rhsV 1))-
    derivative 1 (homogeneous n (q.rawCovariant L κ τ pitch rhsU 0))

def freeBinormal (k : ℕ) (h h' : R) : Shape R :=
  ⟨![0,scalar h*u^(k+2),0],![0,scalar h'*u^(k+2),0]⟩

structure Targets (R : Type*) where
  pitch : Coefficients R
  metric : Coefficients R
  jacobian : Coefficients R
  covU : Coefficients R
  covV : Coefficients R

def targets (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* R) : Targets R :=
  let a := x.eta
  let w := x.w
  let p := x.pressureTwo
  let c := x.cosineTwo
  let s := x.sineTwo
  let r := u^2+v^2
  let b₁ := scalar (ι a)*u
  let b₂ := scalar (ι (y.mean+c))*u^2+scalar (ι (2*s))*u*v+scalar (ι (y.mean-c))*v^2
  let b₃ := scalar (ι y.cubicU)*u^3+scalar (ι x.cubicUUV)*u^2*v+
    scalar (ι x.cubicUVV)*u*v^2+scalar (ι x.cubicVVV)*v^3
  let inverseSquare := 1-2*b₁+3*b₁^2-2*b₂-4*b₁^3+6*b₁*b₂-2*b₃
  let H := 1-scalar (ι p)*r
  let T := H*inverseSquare
  let β := scalar (ι ((-4*a*p)/w))*v+
    (scalar (ι ((2*p*s)/w))*u^2+scalar (ι (p*(3*a^2-4*c)/w))*u*v+scalar (ι ((-2*p*s)/w))*v^2)
  let J := scalar (ι x.currentTwo)+scalar (ι x.currentFour)*r
  ⟨cache 3 (scalar (ι w)+scalar (ι y.shear)*r),cache 3 (H*T),cache 3 T,
    cache 3 (T*(β*u-J*v)),cache 3 (T*(β*v+J*u))⟩

def particularStep (n : ℕ) (ι : K →+* R) (q : Shape R) (D : R → R) (κ τ κInv normalInv : R)
    (P : Targets R) : Shape R :=
  let invSucc := fun j : ℕ => ι (((j:K)+1)⁻¹)
  let A := homogeneous n (q.rawCovariant 1 κ τ P.pitch P.covU 0)
  let B := homogeneous n (q.rawCovariant 1 κ τ P.pitch P.covV 1)
  let z := cache (n+1) (-(u*A+v*B)*scalar (invSucc n))
  let qZ := q+shapeTerm D 2 z
  let x := cache (n+1) (homogeneous (n+1) (qZ.rawMetric 1 κ τ P.pitch P.metric)*scalar (ι (1/2)*κInv))
  let qX := qZ+shapeTerm D 0 x
  let y := cache (n+1) (primitiveV invSucc (-homogeneous n (qX.rawJacobian 1 κ τ P.jacobian)*scalar normalInv))
  qX+shapeTerm D 1 y

private def selectRows {α : Type*} (j : Fin 3) (first : α) (later : Unit → α × α) : α :=
  if j=0 then first else if j=1 then (later ()).1 else (later ()).2

private theorem selectRows_eq {α : Type*} (j : Fin 3) (first : α) (later : Unit → α × α) :
    selectRows j first later = ![first,(later ()).1,(later ()).2] j := by
  fin_cases j <;> rfl

def rows (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* R) (D : R → R)
    (κ τ κInv σ : R) (j : Fin 3) : R :=
  let P := targets x y ι
  let a := ι x.eta*κInv
  let c := κ*ι x.eta⁻¹
  let b := σ*c
  let q₁ := leading a b c (D a) (D b) (D c)
  let q₂ := particularStep 1 ι q₁ D κ τ κInv c P
  let F₂ := cache 1 (q₂.curlRow 2 1 κ τ P.pitch P.covU P.covV)
  let h₂ := F₂.coeff 0 1*(a*ι ((2*x.w)⁻¹))
  let b₀ := 2*b*ι x.w-D c
  selectRows j (F₂.coeff 1 0+2*(c*D h₂+b₀*h₂)) fun _ =>
    let q₃ := particularStep 2 ι (q₂+freeBinormal 0 h₂ (D h₂)) D κ τ κInv c P
    let F₃ := cache 2 (q₃.curlRow 3 1 κ τ P.pitch P.covU P.covV)
    let h₃ := F₃.coeff 1 1*(a*ι ((6*x.w)⁻¹))
    (F₃.coeff 2 0+3*(c*D h₃+b₀*h₃),F₃.coeff 0 2)

noncomputable def shapeOfPolynomial (q : DiskJetData R) : Shape R :=
  ⟨fun i => ofPolynomial (q.shape i),fun i => ofPolynomial (q.toroidal i)⟩

noncomputable def targetsOfPolynomial (P : CircularTargets R) : Targets R :=
  ⟨ofPolynomial P.pitch,ofPolynomial P.metric,ofPolynomial P.jacobian,
    ofPolynomial P.covariantU,ofPolynomial P.covariantV⟩

@[simp] theorem shapeOfPolynomial_add (q r : DiskJetData R) :
    shapeOfPolynomial (q+r)=shapeOfPolynomial q+shapeOfPolynomial r := by
  unfold shapeOfPolynomial
  change Shape.mk _ _=Shape.mk _ _
  congr 1 <;> funext i <;> exact ofPolynomial_add _ _

@[simp] theorem shapeOfPolynomial_term (D : R →+ R) (i : Fin 3) (p : DiskPolynomial R) :
    shapeOfPolynomial (singleShapeTerm (AddMonoidAlgebra.map D) i p)=shapeTerm D i (ofPolynomial p) := by
  unfold shapeOfPolynomial shapeTerm singleShapeTerm
  congr 1 <;> funext j <;> by_cases h : j=i
  all_goals simp [h]

@[simp] theorem shapeOfPolynomial_leading (a b c a' b' c' : R) :
    shapeOfPolynomial (leadingPlanarEllipse a b c a' b' c')=leading a b c a' b' c' := by
  unfold shapeOfPolynomial leadingPlanarEllipse leading
  congr 1 <;> funext i <;> fin_cases i <;> simp

@[simp] theorem shapeOfPolynomial_freeBinormal (k : ℕ) (h h' : R) :
    shapeOfPolynomial (freeBinormalData k h h')=freeBinormal k h h' := by
  unfold shapeOfPolynomial freeBinormalData freeBinormal
  congr 1 <;> funext i <;> fin_cases i <;> simp

@[simp] theorem ofPolynomial_partial (q : DiskJetData R) (j : Fin 2) (i : Fin 3) :
    ofPolynomial (q.partial j i)=(shapeOfPolynomial q).partial j i := by
  exact ofPolynomial_derivative j (q.shape i)

@[simp] theorem ofPolynomial_toroidalChange (q : DiskJetData R) (L κ τ : R) (i : Fin 3) :
    ofPolynomial (q.toroidalChange L κ τ i)=(shapeOfPolynomial q).toroidalChange L κ τ i := by
  fin_cases i <;> simp [DiskJetData.toroidalChange,Shape.toroidalChange,shapeOfPolynomial]

@[simp] theorem ofPolynomial_toroidalTangent (q : DiskJetData R) (L κ τ : R) (i : Fin 3) :
    ofPolynomial (q.toroidalTangent L κ τ i)=(shapeOfPolynomial q).toroidalTangent L κ τ i := by
  fin_cases i <;> simp [DiskJetData.toroidalTangent,Shape.toroidalTangent]

@[simp] theorem ofPolynomial_fieldLine (q : DiskJetData R) (L κ τ : R) (pitch : DiskPolynomial R) (i : Fin 3) :
    ofPolynomial (q.fieldLine L κ τ pitch i)=(shapeOfPolynomial q).fieldLine L κ τ (ofPolynomial pitch) i := by
  fin_cases i <;> simp [DiskJetData.fieldLine,DiskJetData.fieldLineChange,Shape.fieldLine]

@[simp] theorem ofPolynomial_dot (p q : ShapeVector R) :
    ofPolynomial (p ⬝ᵥ q)=vectorDot (fun i => ofPolynomial (p i)) (fun i => ofPolynomial (q i)) := by
  simp [dotProduct,Fin.sum_univ_three,vectorDot]

@[simp] theorem ofPolynomial_cross (p q : ShapeVector R) (i : Fin 3) :
    ofPolynomial ((p ⨯₃ q) i)=vectorCross (fun i => ofPolynomial (p i)) (fun i => ofPolynomial (q i)) i := by
  fin_cases i <;> simp [cross_apply, vectorCross]

@[simp] theorem ofPolynomial_rawJacobian (q : DiskJetData R) (L κ τ : R) (rhs : DiskPolynomial R) :
    ofPolynomial (q.rawJacobian L κ τ rhs)=(shapeOfPolynomial q).rawJacobian L κ τ (ofPolynomial rhs) := by
  simp [DiskJetData.rawJacobian, Shape.rawJacobian]

@[simp] theorem ofPolynomial_rawMetric (q : DiskJetData R) (L κ τ : R) (pitch rhs : DiskPolynomial R) :
    ofPolynomial (q.rawMetric L κ τ pitch rhs)=(shapeOfPolynomial q).rawMetric L κ τ (ofPolynomial pitch) (ofPolynomial rhs) := by
  simp [DiskJetData.rawMetric, Shape.rawMetric]

@[simp] theorem ofPolynomial_rawCovariant (q : DiskJetData R) (L κ τ : R) (pitch rhs : DiskPolynomial R) (j : Fin 2) :
    ofPolynomial (q.rawCovariant L κ τ pitch rhs j)=
      (shapeOfPolynomial q).rawCovariant L κ τ (ofPolynomial pitch) (ofPolynomial rhs) j := by
  simp [DiskJetData.rawCovariant, Shape.rawCovariant]

@[simp] theorem ofPolynomial_curlRow (q : DiskJetData R) (n : ℕ) (L κ τ : R)
    (pitch rhsU rhsV : DiskPolynomial R) :
    ofPolynomial (q.curlRow n L κ τ pitch rhsU rhsV)=
      (shapeOfPolynomial q).curlRow n L κ τ (ofPolynomial pitch) (ofPolynomial rhsU) (ofPolynomial rhsV) := by
  simp [DiskJetData.curlRow,transverseCurl,Shape.curlRow]

@[simp] theorem targetsOfPolynomial_circularTargets (x : CircularParameters K) (y : CircularCompletion K)
    (ι : K →+* R) : targetsOfPolynomial (circularTargets x y ι)=targets x y ι := by
  have hβ (a c s p w : K) : pressureBetaParticular a c s p w 0 0 =
      C ((-4*a*p)/w)*vPoly+(C ((2*p*s)/w)*uPoly^2+C (p*(3*a^2-4*c)/w)*uPoly*vPoly+
        C ((-2*p*s)/w)*vPoly^2) := by
    simp only [pressureBetaParticular,map_zero,zero_mul,zero_add]
  simp only [targetsOfPolynomial,circularTargets,targets,hβ,map_add,map_mul,map_pow,
    MvPolynomial.map_C,show ∀ (f : K →+* R), MvPolynomial.map f uPoly=uPoly from fun _ => MvPolynomial.map_X _ _,
    show ∀ (f : K →+* R), MvPolynomial.map f vPoly=vPoly from fun _ => MvPolynomial.map_X _ _,
    ofPolynomial_add,ofPolynomial_sub,ofPolynomial_mul,ofPolynomial_pow,ofPolynomial_one,ofPolynomial_nat,
    ofPolynomial_scalar,ofPolynomial_u,ofPolynomial_v,scalar_add,scalar_mul,cache_eq]

@[simp] theorem shapeOfPolynomial_particularStep (n : ℕ) (ι : K →+* R) (q : DiskJetData R)
    (D : R →+ R) (κ τ κInv normalInv : R) (P : CircularTargets R) :
    shapeOfPolynomial (circularParticularStep n ι q (AddMonoidAlgebra.map D) κ τ κInv normalInv P)=
      particularStep n ι (shapeOfPolynomial q) D κ τ κInv normalInv (targetsOfPolynomial P) := by
  simp only [circularParticularStep,triangularShapeCoefficients,particularStep,targetsOfPolynomial,
    shapeOfPolynomial_add,shapeOfPolynomial_term,ofPolynomial_rawCovariant,ofPolynomial_rawMetric,
    ofPolynomial_rawJacobian,ofPolynomial_add,ofPolynomial_neg,ofPolynomial_mul,ofPolynomial_homogeneous,
    ofPolynomial_u,ofPolynomial_v,ofPolynomial_scalar,ofPolynomial_primitive,monomial_zero,add_zero,cache_eq]

theorem rows_eq (x : CircularParameters K) (y : CircularCompletion K) (ι : K →+* R) (D : R →+ R)
    (κ τ κInv σ : R) (j : Fin 3) :
    rows x y ι D κ τ κInv σ j =
      circularCompatibilityRows x y ι D (AddMonoidAlgebra.map D) κ τ κInv σ j := by
  have hP := targetsOfPolynomial_circularTargets x y ι
  have hPitch : ofPolynomial (circularTargets x y ι).pitch = (targets x y ι).pitch := congrArg Targets.pitch hP
  have hU : ofPolynomial (circularTargets x y ι).covariantU = (targets x y ι).covU := congrArg Targets.covU hP
  have hV : ofPolynomial (circularTargets x y ι).covariantV = (targets x y ι).covV := congrArg Targets.covV hP
  unfold rows circularCompatibilityRows
  simp only [selectRows_eq, Prod.fst, Prod.snd,← ofPolynomial_coeff,ofPolynomial_curlRow,shapeOfPolynomial_particularStep,
    shapeOfPolynomial_add,shapeOfPolynomial_freeBinormal,shapeOfPolynomial_leading,
    targetsOfPolynomial_circularTargets,hPitch,hU,hV,cache_eq]

end GarrenBoozer.Generic.DiskCoefficientEvaluation
