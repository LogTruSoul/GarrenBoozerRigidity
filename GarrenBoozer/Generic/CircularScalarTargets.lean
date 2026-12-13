import GarrenBoozer.Generic.CircularScalarRecurrence

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {R K S : Type*} [CommRing R] [Field K] [CommRing S]

def CircularParameters.map (x : CircularParameters R) (f : R →+* S) : CircularParameters S :=
  ⟨f x.pressureTwo,f x.currentTwo,f x.eta,f x.cosineTwo,f x.cubicUVV,f x.currentFour,
    f x.pressureFour,f x.sineTwo,f x.cubicUUV,f x.cubicVVV⟩

def CircularCompletion.map (y : CircularCompletion R) (f : R →+* S) : CircularCompletion S :=
  ⟨f y.mean,f y.cubicU,f y.shear⟩

/-- The static strength, flux and covariant polynomials over a
coefficient ring with the reciprocal pitch supplied explicitly. -/
def circularTargetsWithPitch (x : CircularParameters R) (y : CircularCompletion R)
    (w invW : R) : CircularTargets R :=
  let a := x.eta
  let p := x.pressureTwo
  let r : DiskPolynomial R := uPoly^2+vPoly^2
  let b₁ : DiskPolynomial R := C a*uPoly
  let b₂ : DiskPolynomial R := C (y.mean+x.cosineTwo)*uPoly^2+
    C (2*x.sineTwo)*uPoly*vPoly+C (y.mean-x.cosineTwo)*vPoly^2
  let b₃ : DiskPolynomial R := C y.cubicU*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+
    C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3
  let H := 1-C p*r
  let T := H*(1-2*b₁+3*b₁^2-2*b₂-4*b₁^3+6*b₁*b₂-2*b₃)
  let β := C (-4*a*p*invW)*vPoly+
    (C (2*p*x.sineTwo*invW)*uPoly^2+C (p*(3*a^2-4*x.cosineTwo)*invW)*uPoly*vPoly+
      C (-2*p*x.sineTwo*invW)*vPoly^2)
  let I := C x.currentTwo+C x.currentFour*r
  ⟨C w+C y.shear*r,H*T,T,T*(β*uPoly-I*vPoly),T*(β*vPoly+I*uPoly)⟩

theorem circularTargetsWithPitch_map (x : CircularParameters R) (y : CircularCompletion R)
    (f : R →+* K) (w invW : R) (hw : f w = (x.map f).w) (hInv : f invW = (f w)⁻¹) :
    (circularTargetsWithPitch x y w invW).map f =
      circularTargets (x.map f) (y.map f) (RingHom.id K) := by
  simp [circularTargetsWithPitch,CircularTargets.map,circularTargets,CircularParameters.map,
    CircularCompletion.map,pressureBetaParticular,div_eq_mul_inv,hw,hInv,uPoly,vPoly,map_ofNat]

theorem circularTargetsWithPitch_map_comp (x : CircularParameters R) (y : CircularCompletion R)
    (f : R →+* K) (ι : K →+* S) (w invW : R)
    (hw : f w = (x.map f).w) (hInv : f invW = (f w)⁻¹) :
    (circularTargetsWithPitch x y w invW).map (ι.comp f) =
      circularTargets (x.map f) (y.map f) ι := by
  rw [← RingHom.comp_id ι,← circularTargets_map,← circularTargetsWithPitch_map x y f w invW hw hInv]
  simp [CircularTargets.map,MvPolynomial.map_map]

def CircularRecurrenceScalars.fromRing (x : CircularParameters R) (y : CircularCompletion R)
    (w wInv etaInv half third : R) : CircularRecurrenceScalars R :=
  ⟨circularTargetsWithPitch x y w wInv,x.eta,etaInv,w,half*wInv,half*third*wInv,half,
    fun j => match j with
      | 0 => 1
      | 1 => half
      | _ => third⟩

/-- Specialize the closure equations from a common ring once the
required six scalar relations have been checked in the target field. -/
theorem CircularRecurrenceScalars.fromRing_specializes
    (x : CircularParameters R) (y : CircularCompletion R) (f : R →+* K) (ι : K →+* S)
    (w wInv etaInv half third : R) (hw : f w = (x.map f).w)
    (hW : f wInv = (f w)⁻¹) (hEta : f etaInv = (f x.eta)⁻¹)
    (hHalf : f half = (2 : K)⁻¹) (hThird : f third = (3 : K)⁻¹)
    (D : S → S) (angle : DiskPolynomial S → DiskPolynomial S) (κ τ κInv σ : S) :
    ((fromRing x y w wInv etaInv half third).map (ι.comp f)).rows D angle κ τ κInv σ =
      circularCompatibilityRows (x.map f) (y.map f) ι D angle κ τ κInv σ := by
  let P := ofParameters (x.map f) (y.map f) ι
  let Q := (fromRing x y w wInv etaInv half third).map (ι.comp f)
  have hQ : Q = {P with invSucc := Q.invSucc} := by
    have hSix : (2 : K)⁻¹ * (3 : K)⁻¹ = (6 : K)⁻¹ := by rw [← mul_inv]; norm_num
    simp [P,Q,fromRing,map,ofParameters,circularTargetsWithPitch_map_comp x y f ι w wInv hw hW,
      hw,hW,hEta,hHalf,hThird,hSix,CircularParameters.map,div_eq_mul_inv,mul_comm]
  have hI : ∀ j ≤ 2, P.invSucc j = Q.invSucc j := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl|rfl|rfl <;> norm_num [P,Q,fromRing,map,ofParameters,hHalf,hThird]
  calc
    Q.rows D angle κ τ κInv σ = P.rows D angle κ τ κInv σ :=
      (congrArg (fun A => A.rows D angle κ τ κInv σ) hQ).trans
        (P.rows_congr_invSucc Q.invSucc hI D angle κ τ κInv σ).symm
    _ = _ := ofParameters_rows _ _ _ _ _ _ _ _ _

end

end GarrenBoozer.Generic
