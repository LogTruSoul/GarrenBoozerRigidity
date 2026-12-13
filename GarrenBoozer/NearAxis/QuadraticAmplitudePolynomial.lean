import GarrenBoozer.NearAxis.AmplitudeTruncation
import GarrenBoozer.NearAxis.JetOrder

namespace GarrenBoozer.NearAxis

open MvPolynomial

namespace AmplitudeTwo

variable {R : Type*} [CommRing R]

/-- The parameter-zero evaluation in the retained amplitude ring. -/
def constantHom : AmplitudeTwo R →+* R where
  toFun := constant
  map_zero' := constant_zero
  map_one' := constant_one
  map_add' := constant_add
  map_mul' := constant_mul

@[simp] theorem constantHom_apply (p : AmplitudeTwo R) : constantHom p = p.constant := rfl

/-- A term of pure degree two in the deformation parameter. -/
def pureQuadratic (a : R) : AmplitudeTwo R := ⟨0,0,a⟩

theorem pureQuadratic_mul (a : R) (p : AmplitudeTwo R) :
    pureQuadratic a*p = pureQuadratic (a*p.constant) := by
  ext <;> simp [pureQuadratic]

/-- Place each scalar coefficient at degree two in the deformation
parameter, preserving its transverse monomial. -/
noncomputable def insertQuadraticDisk (p : DiskPolynomial R) : DiskPolynomial (AmplitudeTwo R) :=
  C (pureQuadratic 1) * MvPolynomial.map scalar p

theorem coeff_insertQuadraticDisk (p : DiskPolynomial R) (i : Fin 2 →₀ ℕ) :
    (insertQuadraticDisk p).coeff i = pureQuadratic (p.coeff i) := by
  simp [insertQuadraticDisk,coeff_C_mul,coeff_map,pureQuadratic_mul]

theorem insertQuadraticDisk_add (p q : DiskPolynomial R) :
    insertQuadraticDisk (p+q) = insertQuadraticDisk p+insertQuadraticDisk q := by
  simp [insertQuadraticDisk,mul_add]

@[simp] theorem insertQuadraticDisk_zero :
    insertQuadraticDisk (0 : DiskPolynomial R) = 0 := by simp [insertQuadraticDisk]

theorem insertQuadraticDisk_sub (p q : DiskPolynomial R) :
    insertQuadraticDisk (p-q) = insertQuadraticDisk p-insertQuadraticDisk q := by
  simp [insertQuadraticDisk,mul_sub]

@[simp] theorem map_constantHom_insertQuadraticDisk (p : DiskPolynomial R) :
    MvPolynomial.map constantHom (insertQuadraticDisk p) = 0 := by
  simp [insertQuadraticDisk,pureQuadratic]

@[simp] theorem constantHom_scalar (a : R) : constantHom (scalar a) = a := rfl

theorem homogeneousComponent_insertQuadraticDisk (p : DiskPolynomial R) (n : ℕ) :
    homogeneousComponent n (insertQuadraticDisk p) =
      insertQuadraticDisk (homogeneousComponent n p) := by
  apply MvPolynomial.ext
  intro i
  by_cases hi : i.degree = n <;>
    simp [coeff_insertQuadraticDisk,coeff_homogeneousComponent,hi,show pureQuadratic (0 : R) = 0 from rfl]

theorem eval_insertQuadraticDisk (v : Fin 2 → R) (p : DiskPolynomial R) :
    eval (scalar ∘ v) (insertQuadraticDisk p) = pureQuadratic (eval v p) := by
  rw [insertQuadraticDisk,map_mul,eval_C,eval_map,← eval₂_comp]
  simp [pureQuadratic_mul]

theorem insertQuadraticDisk_pderiv (j : Fin 2) (p : DiskPolynomial R) :
    pderiv j (insertQuadraticDisk p) = insertQuadraticDisk (pderiv j p) := by
  rw [insertQuadraticDisk,pderiv_mul,pderiv_C,zero_mul,zero_add,insertQuadraticDisk,pderiv_map]

theorem insertQuadraticDisk_vanishesBelow (p : DiskPolynomial R) {n : ℕ}
    (h : VanishesBelow n p) : VanishesBelow n (insertQuadraticDisk p) := by
  intro i hi
  rw [coeff_insertQuadraticDisk,h i hi]
  rfl

/-- Only the constant parameter coefficient can multiply a pure
quadratic response within a second-order deformation jet. -/
theorem mul_insertQuadraticDisk (p : DiskPolynomial (AmplitudeTwo R)) (q : DiskPolynomial R) :
    p*insertQuadraticDisk q = insertQuadraticDisk (MvPolynomial.map constantHom p * q) := by
  have he : C (pureQuadratic 1)*p =
      C (pureQuadratic 1)*MvPolynomial.map scalar (MvPolynomial.map constantHom p) := by
    apply MvPolynomial.ext
    intro i
    simp only [coeff_C_mul,coeff_map,pureQuadratic_mul,constantHom_apply,constant_scalar]
  unfold insertQuadraticDisk
  rw [map_mul,← mul_assoc,mul_comm p (C (pureQuadratic 1)),he,mul_assoc]

end AmplitudeTwo

end GarrenBoozer.NearAxis
