import GarrenBoozer.NearAxis.ClosedCovariantRows
import GarrenBoozer.NearAxis.FreeBinormal
import GarrenBoozer.NearAxis.QuadraticAmplitudePolynomial

namespace GarrenBoozer.NearAxis

open MvPolynomial

noncomputable section

namespace AmplitudeTwo

variable {R : Type*} [CommRing R]

private def quadraticAddHom : AmplitudeTwo R →+ R where
  toFun := quadratic
  map_zero' := rfl
  map_add' := quadratic_add

/-- Extract the second-order amplitude without changing transverse degree. -/
def projectQuadraticDisk : DiskPolynomial (AmplitudeTwo R) →+ DiskPolynomial R where
  toFun := AddMonoidAlgebra.map quadraticAddHom
  map_zero' := by
    apply MvPolynomial.ext
    intro j
    rw [coeff_addMonoidAlgebraMap]
    exact map_zero _
  map_add' p q := by
    apply MvPolynomial.ext
    intro j
    simp only [coeff_addMonoidAlgebraMap,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]

@[simp] theorem coeff_projectQuadraticDisk (p : DiskPolynomial (AmplitudeTwo R))
    (j : Fin 2 →₀ ℕ) : (projectQuadraticDisk p).coeff j = (p.coeff j).quadratic := by
  change (AddMonoidAlgebra.map quadraticAddHom p).coeff j = quadraticAddHom (p.coeff j)
  exact coeff_addMonoidAlgebraMap quadraticAddHom p j

@[simp] theorem projectQuadraticDisk_insert (p : DiskPolynomial R) :
    projectQuadraticDisk (insertQuadraticDisk p) = p := by
  apply MvPolynomial.ext
  intro j
  simp only [coeff_projectQuadraticDisk,coeff_insertQuadraticDisk,pureQuadratic]

theorem projectQuadraticDisk_homogeneous {n : ℕ} {p : DiskPolynomial (AmplitudeTwo R)}
    (hp : p.IsHomogeneous n) : (projectQuadraticDisk p).IsHomogeneous n := by
  intro j hj
  apply hp
  intro h
  exact hj (by simp [h])

theorem projectQuadraticDisk_pderiv (j : Fin 2) (p : DiskPolynomial (AmplitudeTwo R)) :
    projectQuadraticDisk (pderiv j p) = pderiv j (projectQuadraticDisk p) := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_projectQuadraticDisk,coeff_pderiv,coeff_pderiv,coeff_projectQuadraticDisk]
  simp [quadratic_mul,quadratic_natCast,linear_natCast,constant_natCast]

theorem eval_projectQuadraticDisk (w : Fin 2 → R) (p : DiskPolynomial (AmplitudeTwo R)) :
    eval w (projectQuadraticDisk p) = (eval (scalar ∘ w) p).quadratic := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
      have hm : projectQuadraticDisk (monomial e a) = monomial e a.quadratic := by
        apply MvPolynomial.ext
        intro j
        by_cases hj : e = j <;> simp [coeff_projectQuadraticDisk,coeff_monomial,hj]
      rw [hm,eval_monomial,eval_monomial]
      have he : (e.prod fun i n => (scalar (w i))^n) = scalar (e.prod fun i n => (w i)^n) := by
        simp only [Finsupp.prod,map_prod,map_pow]
      rw [show (e.prod fun i n => (scalar ∘ w) i^n) = _ from he]
      simp only [quadratic_mul,constant_scalar,linear_scalar,quadratic_scalar,mul_zero,zero_add]
  | add p q hp hq =>
      simp only [map_add,quadratic_add,hp,hq]

end AmplitudeTwo

open AmplitudeTwo

/-- A vanishing degree-(n) covariant curl in the second variation has
a longitudinal shape correction of degree (n+1) in that same variation. -/
theorem DiskJetData.completeQuadraticCovariantRows {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (q : DiskJetData (AmplitudeTwo R)) (hq : q.VanishesBelow 1)
    (κ τ : AmplitudeTwo R) (pitch rhsU rhsV : DiskPolynomial (AmplitudeTwo R))
    (D : DiskPolynomial (AmplitudeTwo R) → DiskPolynomial (AmplitudeTwo R))
    (hD : ∀ p, p.IsHomogeneous (n+1) → (D p).IsHomogeneous (n+1))
    (hCurl : projectQuadraticDisk (q.curlRow n 1 κ τ pitch rhsU rhsV) = 0) :
    ∃ Z : DiskPolynomial R, Z.IsHomogeneous (n+1) ∧
      let r := singleShapeTerm D 2 (insertQuadraticDisk Z)
      r.VanishesBelow (n+1) ∧
        projectQuadraticDisk (homogeneousComponent n ((q+r).rawCovariant 1 κ τ pitch rhsU 0)) = 0 ∧
        projectQuadraticDisk (homogeneousComponent n ((q+r).rawCovariant 1 κ τ pitch rhsV 1)) = 0 := by
  let u := homogeneousComponent n (q.rawCovariant 1 κ τ pitch rhsU 0)
  let v := homogeneousComponent n (q.rawCovariant 1 κ τ pitch rhsV 1)
  let a := projectQuadraticDisk u
  let b := projectQuadraticDisk v
  have ha : a.IsHomogeneous n := projectQuadraticDisk_homogeneous (homogeneousComponent_isHomogeneous _ _)
  have hb : b.IsHomogeneous n := projectQuadraticDisk_homogeneous (homogeneousComponent_isHomogeneous _ _)
  have hC : transverseCurl a b = 0 := by
    change projectQuadraticDisk (transverseCurl u v) = 0 at hCurl
    simpa only [transverseCurl,map_sub,projectQuadraticDisk_pderiv,a,b] using hCurl
  have hn : ((n+1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  obtain ⟨hZ, hU, hV⟩ :=
    homogeneousClosedCovariant_primitive ha hb hC 1 ((n+1 : ℕ) : R)⁻¹
      (by rw [mul_one,mul_inv_cancel₀ hn])
  let Z := -(uPoly*a+vPoly*b)*C (((n+1 : ℕ) : R)⁻¹)
  change Z.IsHomogeneous (n+1) at hZ
  have hI : (insertQuadraticDisk Z).IsHomogeneous (n+1) := by
    have h := homogeneousComponent_isHomogeneous (n+1) (insertQuadraticDisk Z)
    rwa [homogeneousComponent_insertQuadraticDisk,homogeneousComponent_eq_self hZ] at h
  let r := singleShapeTerm D 2 (insertQuadraticDisk Z)
  have hr : r.VanishesBelow (n+1) := by
    intro j
    by_cases hj : j = 2
    · subst j
      exact ⟨by simpa [r,singleShapeTerm] using vanishesBelow_of_homogeneous hI,
        by simpa [r,singleShapeTerm] using vanishesBelow_of_homogeneous (hD _ hI)⟩
    · simp [r,singleShapeTerm,Pi.single_eq_of_ne hj,VanishesBelow.zero]
  have hz : homogeneousComponent (n+1) (r.shape 2) = insertQuadraticDisk Z := by
    simpa [r,singleShapeTerm] using homogeneousComponent_eq_self hI
  refine ⟨Z,hZ,hr,?_,?_⟩
  · rw [DiskJetData.rawCovariant_update hq hr,hz,C_1,one_mul,map_add,
      projectQuadraticDisk_pderiv,projectQuadraticDisk_insert]
    simpa only [map_one,one_mul] using hU
  · rw [DiskJetData.rawCovariant_update hq hr,hz,C_1,one_mul,map_add,
      projectQuadraticDisk_pderiv,projectQuadraticDisk_insert]
    simpa only [map_one,one_mul] using hV

end

end GarrenBoozer.NearAxis
