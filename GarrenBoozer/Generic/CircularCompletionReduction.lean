import GarrenBoozer.Generic.CircularScalarTargets

namespace GarrenBoozer.Generic

noncomputable section

variable {R K : Type*} [CommRing R] [Field K]

/-- The circular affine solve over a coefficient ring. Its two
nonconstant denominators are the quadratic pivot and cubic determinant. -/
def solveCircularCompletionWithPivots (x : CircularParameters R)
    (w wInv etaInv half third alphaInv detInv : R) (Γ : Matrix (Fin 2) (Fin 2) R) :
    CircularCompletion R :=
  let rows (y : CircularCompletion R) :=
    (CircularRecurrenceScalars.fromRing x y w wInv etaInv half third).rows
      (fun _ => 0) (fun _ => 0) 1 0 1 0
  let μ := -rows ⟨0,0,0⟩ 0*alphaInv
  let b := rows ⟨μ,0,0⟩
  ⟨μ,(Γ 0 1*b 2-Γ 1 1*b 1)*detInv,(Γ 1 0*b 1-Γ 0 0*b 2)*detInv⟩

theorem solveCircularCompletionWithPivots_map (x : CircularParameters R) (f : R →+* K)
    (w wInv etaInv half third alphaInv detInv : R) (Γ : Matrix (Fin 2) (Fin 2) R)
    (hw : f w = (x.map f).w) (hW : f wInv = (f w)⁻¹) (hEta : f etaInv = (f x.eta)⁻¹)
    (hHalf : f half = (2 : K)⁻¹) (hThird : f third = (3 : K)⁻¹)
    (hAlpha : f alphaInv = ((x.map f).alpha)⁻¹)
    (hGamma : Γ.map f = (x.map f).gamma) (hDet : f detInv = ((x.map f).gamma.det)⁻¹) :
    (solveCircularCompletionWithPivots x w wInv etaInv half third alphaInv detInv Γ).map f =
      solveCircularCompletion (x.map f) := by
  let rows (y : CircularCompletion R) :=
    (CircularRecurrenceScalars.fromRing x y w wInv etaInv half third).rows
      (fun _ => 0) (fun _ => 0) 1 0 1 0
  have hs (y : CircularCompletion R) (j : Fin 3) :
      f (rows y j) = circularConstantRows (x.map f) (y.map f) j := by
    have h := (CircularRecurrenceScalars.fromRing x y w wInv etaInv half third).map_rows f
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => map_zero f) (fun _ => map_zero (MvPolynomial.map f)) 1 0 1 0 j
    simp only [map_one,map_zero] at h
    have he := CircularRecurrenceScalars.fromRing_specializes x y f (RingHom.id K)
      w wInv etaInv half third hw hW hEta hHalf hThird (fun _ => 0) (fun _ => 0) 1 0 1 0
    rw [RingHom.id_comp] at he
    exact h.trans (congrFun he j)
  have hΓ (i j : Fin 2) : f (Γ i j) = (x.map f).gamma i j :=
    congrFun (congrFun hGamma i) j
  let μ := -rows ⟨0,0,0⟩ 0*alphaInv
  let ν := -circularConstantRows (x.map f) ⟨0,0,0⟩ 0/(x.map f).alpha
  have hμ : f μ = ν := by
    simp only [μ,ν,map_mul,map_neg,hs,CircularCompletion.map,map_zero,hAlpha,div_eq_mul_inv]
  let b := rows ⟨μ,0,0⟩
  let c := circularConstantRows (x.map f) ⟨ν,0,0⟩
  have hb (j : Fin 3) : f (b j) = c j := by
    simp only [b,c,hs,CircularCompletion.map,hμ,map_zero]
  let g := (x.map f).gamma
  change (⟨μ,(Γ 0 1*b 2-Γ 1 1*b 1)*detInv,(Γ 1 0*b 1-Γ 0 0*b 2)*detInv⟩ : CircularCompletion R).map f =
    ⟨ν,(g 0 1*c 2-g 1 1*c 1)/g.det,(g 1 0*c 1-g 0 0*c 2)/g.det⟩
  simp only [CircularCompletion.map,map_mul,map_sub,hμ,hb,hΓ,hDet,div_eq_mul_inv,g]

end

end GarrenBoozer.Generic
