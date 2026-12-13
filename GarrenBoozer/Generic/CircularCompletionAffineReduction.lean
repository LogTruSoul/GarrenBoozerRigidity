import GarrenBoozer.Generic.CircularCompletionReduction
import GarrenBoozer.Generic.CircularCubicPivots

namespace GarrenBoozer.Generic

open Matrix

noncomputable section

variable {R K L : Type*} [CommRing R] [Field K] [Field L] [CharZero L]

/-- Constant circular rows with the small inverses supplied in the coefficient ring. -/
def circularConstantRowsFromRing (x : CircularParameters R) (y : CircularCompletion R)
    (w wInv etaInv half third : R) : Fin 3 → R :=
  (CircularRecurrenceScalars.fromRing x y w wInv etaInv half third).rows
    (fun _ => 0) (fun _ => 0) 1 0 1 0

theorem circularConstantRowsFromRing_map (x : CircularParameters R) (y : CircularCompletion R)
    (f : R →+* K) (w wInv etaInv half third : R)
    (hw : f w = (x.map f).w) (hwInv : f wInv = (f w)⁻¹)
    (hEtaInv : f etaInv = (f x.eta)⁻¹) (hHalf : f half = (2 : K)⁻¹)
    (hThird : f third = (3 : K)⁻¹) (j : Fin 3) :
    f (circularConstantRowsFromRing x y w wInv etaInv half third j) =
      circularConstantRows (x.map f) (y.map f) j := by
  have h := (CircularRecurrenceScalars.fromRing x y w wInv etaInv half third).map_rows f
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => map_zero f) (fun _ => map_zero (MvPolynomial.map f)) 1 0 1 0 j
  simp only [map_one,map_zero] at h
  have he := CircularRecurrenceScalars.fromRing_specializes x y f (RingHom.id K)
    w wInv etaInv half third hw hwInv hEtaInv hHalf hThird (fun _ => 0) (fun _ => 0) 1 0 1 0
  rw [RingHom.id_comp] at he
  exact h.trans (congrFun he j)

private def circularPivotsFromRing (x : CircularParameters R) (w etaInv : R) :
    R × Matrix (Fin 2) (Fin 2) R :=
  ⟨2*w*(x.eta^4-3)*etaInv^3,
    !![6*w*(x.eta^4-2)*etaInv^3, (x.eta^4+3)*etaInv^2;
       6*w*etaInv^3, (3*x.eta^4+1)*etaInv^2]⟩

private theorem circularPivotsFromRing_map (x : CircularParameters R) (f : R →+* K)
    (w etaInv : R) (hw : f w = (x.map f).w) (he : f etaInv = (f x.eta)⁻¹) :
    f (circularPivotsFromRing x w etaInv).1 = (x.map f).alpha ∧
      ∀ i j, f ((circularPivotsFromRing x w etaInv).2 i j) = (x.map f).gamma i j := by
  constructor
  · simp [circularPivotsFromRing,CircularParameters.alpha,CircularParameters.map,hw,he,
      div_eq_mul_inv,inv_pow,map_ofNat]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [circularPivotsFromRing,CircularParameters.gamma,CircularParameters.map,hw,he,
        div_eq_mul_inv,inv_pow,map_ofNat]

private theorem staticRowIndex_zero : (0 : Fin 2).succ = (1 : Fin 3) := by decide
private theorem staticRowIndex_one : (1 : Fin 2).succ = (2 : Fin 3) := by decide

/-- The affine row identities descend through a common coefficient ring. The
characteristic-zero embedding verifies the identities; the second scalar map
is allowed to take values in positive characteristic. -/
theorem circularConstantRows_affine_of_lifts
    (x : CircularParameters R) (y : CircularCompletion R)
    (exactMap : R →+* L) (residue : R →+* K) (hInjective : Function.Injective exactMap)
    (w wInv etaInv half third : R)
    (hwE : exactMap w = (x.map exactMap).w) (hWE : exactMap wInv = (exactMap w)⁻¹)
    (heE : exactMap etaInv = (exactMap x.eta)⁻¹) (hhE : exactMap half = (2 : L)⁻¹)
    (htE : exactMap third = (3 : L)⁻¹)
    (hwR : residue w = (x.map residue).w) (hWR : residue wInv = (residue w)⁻¹)
    (heR : residue etaInv = (residue x.eta)⁻¹) (hhR : residue half = (2 : K)⁻¹)
    (htR : residue third = (3 : K)⁻¹) (hReg : (x.map exactMap).Regular) :
    let X := x.map residue
    let Y := y.map residue
    let Z : CircularCompletion K := ⟨Y.mean,0,0⟩
    circularConstantRows X Y 0 = circularConstantRows X ⟨0,0,0⟩ 0+X.alpha*Y.mean ∧
      ∀ (i : Fin 2), circularConstantRows X Y i.succ-circularConstantRows X Z i.succ =
        X.gamma i 0*Y.cubicU+X.gamma i 1*Y.shear := by
  intro X Y Z
  let r (v : CircularCompletion R) := circularConstantRowsFromRing x v w wInv etaInv half third
  let z : CircularCompletion R := ⟨y.mean,0,0⟩
  let p := circularPivotsFromRing x w etaInv
  have hMapE (v : CircularCompletion R) (j : Fin 3) :
      exactMap (r v j) = circularConstantRows (x.map exactMap) (v.map exactMap) j :=
    circularConstantRowsFromRing_map x v exactMap w wInv etaInv half third hwE hWE heE hhE htE j
  have hMapR (v : CircularCompletion R) (j : Fin 3) :
      residue (r v j) = circularConstantRows X (v.map residue) j :=
    circularConstantRowsFromRing_map x v residue w wInv etaInv half third hwR hWR heR hhR htR j
  have hpE := circularPivotsFromRing_map x exactMap w etaInv hwE heE
  have hpR := circularPivotsFromRing_map x residue w etaInv hwR heR
  have hQuad : r y 0 = r ⟨0,0,0⟩ 0+p.1*y.mean := by
    apply hInjective
    simpa only [map_add,map_mul,hMapE,p,hpE.1,CircularCompletion.map,map_zero] using
      circularConstantRow_quadratic_affine (x.map exactMap) (y.map exactMap) hReg
  have hCubic (i : Fin 2) :
      r y i.succ-r z i.succ = p.2 i 0*y.cubicU+p.2 i 1*y.shear := by
    apply hInjective
    have h := congrFun (circularConstantRows_cubic_affine (x.map exactMap) (y.map exactMap) hReg) i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl <;>
      simpa only [map_sub,map_add,map_mul,hMapE,p,hpE.2,z,CircularCompletion.map,map_zero,
        mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
        staticRowIndex_zero,staticRowIndex_one] using h
  constructor
  · simpa only [map_add,map_mul,hMapR,p,hpR.1,X,Y,CircularCompletion.map,map_zero] using
      congrArg residue hQuad
  · intro i
    simpa only [map_sub,map_add,map_mul,hMapR,p,hpR.2,z,Z,Y,CircularCompletion.map,map_zero] using
      congrArg residue (hCubic i)

/-- The mean and cubic Cramer pivots give uniqueness over any field once the
three affine equations have been established. -/
theorem circularCompletion_of_zero_affine_rows (x : CircularParameters K)
    (y : CircularCompletion K) (ha : x.alpha ≠ 0) (hdet : x.gamma.det ≠ 0)
    (hz : circularConstantRows x y = 0)
    (hQuad : circularConstantRows x y 0 = circularConstantRows x ⟨0,0,0⟩ 0+x.alpha*y.mean)
    (hCubic : ∀ (i : Fin 2),
      circularConstantRows x y i.succ-circularConstantRows x ⟨y.mean,0,0⟩ i.succ =
        x.gamma i 0*y.cubicU+x.gamma i 1*y.shear) :
    y = solveCircularCompletion x := by
  have hm : -circularConstantRows x ⟨0,0,0⟩ 0/x.alpha = y.mean := by
    apply (div_eq_iff ha).2
    rw [hz,Pi.zero_apply] at hQuad
    linear_combination hQuad
  let z : CircularCompletion K := ⟨y.mean,0,0⟩
  let G := x.gamma
  have h₁ : -circularConstantRows x z 1 = G 0 0*y.cubicU+G 0 1*y.shear := by
    simpa only [hz,Pi.zero_apply,zero_sub,z,G,staticRowIndex_zero] using hCubic 0
  have h₂ : -circularConstantRows x z 2 = G 1 0*y.cubicU+G 1 1*y.shear := by
    simpa only [hz,Pi.zero_apply,zero_sub,z,G,staticRowIndex_one] using hCubic 1
  have hb : (G 0 1*circularConstantRows x z 2-G 1 1*circularConstantRows x z 1)/G.det = y.cubicU := by
    apply (div_eq_iff hdet).2
    rw [Matrix.det_fin_two]
    linear_combination G 1 1*h₁-G 0 1*h₂
  have hs : (G 1 0*circularConstantRows x z 1-G 0 0*circularConstantRows x z 2)/G.det = y.shear := by
    apply (div_eq_iff hdet).2
    rw [Matrix.det_fin_two]
    linear_combination G 0 0*h₂-G 1 0*h₁
  symm
  unfold solveCircularCompletion
  dsimp only
  rw [hm]
  rw [show _ = y.cubicU from hb,show _ = y.shear from hs]

/-- The static rows identify the completion after reduction when the affine
pivots can be certified in the characteristic-zero embedding. -/
theorem circularCompletion_of_lifted_zero_rows
    (x : CircularParameters R) (y : CircularCompletion R)
    (exactMap : R →+* L) (residue : R →+* K) (hInjective : Function.Injective exactMap)
    (w wInv etaInv half third : R)
    (hwE : exactMap w = (x.map exactMap).w) (hWE : exactMap wInv = (exactMap w)⁻¹)
    (heE : exactMap etaInv = (exactMap x.eta)⁻¹) (hhE : exactMap half = (2 : L)⁻¹)
    (htE : exactMap third = (3 : L)⁻¹)
    (hwR : residue w = (x.map residue).w) (hWR : residue wInv = (residue w)⁻¹)
    (heR : residue etaInv = (residue x.eta)⁻¹) (hhR : residue half = (2 : K)⁻¹)
    (htR : residue third = (3 : K)⁻¹) (hReg : (x.map exactMap).Regular)
    (ha : (x.map residue).alpha ≠ 0) (hd : (x.map residue).gamma.det ≠ 0)
    (hz : circularConstantRows (x.map residue) (y.map residue) = 0) :
    y.map residue = solveCircularCompletion (x.map residue) := by
  have h := circularConstantRows_affine_of_lifts x y exactMap residue hInjective w wInv etaInv half third
    hwE hWE heE hhE htE hwR hWR heR hhR htR hReg
  exact circularCompletion_of_zero_affine_rows _ _ ha hd hz h.1 h.2

end

end GarrenBoozer.Generic

