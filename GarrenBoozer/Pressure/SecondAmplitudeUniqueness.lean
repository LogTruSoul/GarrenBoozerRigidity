import GarrenBoozer.NearAxis.AmplitudeTruncation
import GarrenBoozer.NearAxis.FreeBinormal
import GarrenBoozer.NearAxis.TriangularUniqueness
import Mathlib.Basic.Complex.Basic

/-! The homogeneous shape uniqueness theorem over the normalized pressure
branch's second-amplitude coefficient ring. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial

noncomputable section

private def amplitudeAngleAdd (d : ℂ) : AmplitudeTwo ℂ →+ AmplitudeTwo ℂ where
  toFun := AmplitudeTwo.angle d
  map_zero' := by apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle]
  map_add' _ _ := by apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle, mul_add]

/-- The toroidal derivative multiplies the amplitude coefficient of order `j`
by `j*d` and leaves the transverse monomial unchanged. -/
def diskAmplitudeAngle (d : ℂ) (p : DiskPolynomial (AmplitudeTwo ℂ)) : DiskPolynomial (AmplitudeTwo ℂ) :=
  AddMonoidAlgebra.map (amplitudeAngleAdd d) p

@[simp] theorem coeff_diskAmplitudeAngle (d : ℂ) (p : DiskPolynomial (AmplitudeTwo ℂ)) (a : Fin 2 →₀ ℕ) :
    (diskAmplitudeAngle d p).coeff a = AmplitudeTwo.angle d (p.coeff a) := by
  exact coeff_addMonoidAlgebraMap (amplitudeAngleAdd d) p a

theorem diskAmplitudeAngle_homogeneous (d : ℂ) {n : ℕ} {p : DiskPolynomial (AmplitudeTwo ℂ)}
    (hp : p.IsHomogeneous n) : (diskAmplitudeAngle d p).IsHomogeneous n := by
  intro a ha
  apply hp
  intro h
  apply ha
  rw [coeff_diskAmplitudeAngle, h]
  apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle]

@[simp] theorem diskAmplitudeAngle_monomial (d : ℂ) (a : Fin 2 →₀ ℕ) (v : AmplitudeTwo ℂ) :
    diskAmplitudeAngle d (monomial a v) = monomial a (AmplitudeTwo.angle d v) := by
  ext1 b
  by_cases h : a = b
  · simp [coeff_monomial, h]
  · simp [coeff_monomial, h]
    apply AmplitudeTwo.ext <;> simp [AmplitudeTwo.angle]

theorem diskAmplitudeAngle_add (d : ℂ) (p q : DiskPolynomial (AmplitudeTwo ℂ)) :
    diskAmplitudeAngle d (p+q) = diskAmplitudeAngle d p + diskAmplitudeAngle d q := by
  ext1 a
  simp only [coeff_diskAmplitudeAngle, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact map_add (amplitudeAngleAdd d) (p.coeff a) (q.coeff a)

theorem diskAmplitudeAngle_C_mul_powers (d : ℂ) (a : AmplitudeTwo ℂ) (i j : ℕ) :
    diskAmplitudeAngle d (C a*uPoly^i*vPoly^j) = C (AmplitudeTwo.angle d a)*uPoly^i*vPoly^j := by
  have h (b : AmplitudeTwo ℂ) : C b*uPoly^i*vPoly^j =
      monomial (Finsupp.single 0 i+Finsupp.single 1 j) b := by
    rw [uPoly, vPoly, C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [h, diskAmplitudeAngle_monomial, ← h]

theorem diskAmplitudeAngle_C_mul_u_pow (d : ℂ) (a : AmplitudeTwo ℂ) (n : ℕ) :
    diskAmplitudeAngle d (C a*uPoly^n) = C (AmplitudeTwo.angle d a)*uPoly^n := by
  simpa using diskAmplitudeAngle_C_mul_powers d a n 0

theorem diskAmplitudeAngle_C_mul_v_pow (d : ℂ) (a : AmplitudeTwo ℂ) (n : ℕ) :
    diskAmplitudeAngle d (C a*vPoly^n) = C (AmplitudeTwo.angle d a)*vPoly^n := by
  simpa using diskAmplitudeAngle_C_mul_powers d a 0 n

theorem diskAmplitudeAngle_C_mul_uv (d : ℂ) (a : AmplitudeTwo ℂ) :
    diskAmplitudeAngle d (C a*uPoly*vPoly) = C (AmplitudeTwo.angle d a)*uPoly*vPoly := by
  simpa using diskAmplitudeAngle_C_mul_powers d a 1 1

theorem diskAmplitudeAngle_homogeneousComponent (d : ℂ) (n : ℕ) (p : DiskPolynomial (AmplitudeTwo ℂ)) :
    diskAmplitudeAngle d (homogeneousComponent n p) = homogeneousComponent n (diskAmplitudeAngle d p) := by
  ext1 a
  simp only [coeff_diskAmplitudeAngle, coeff_homogeneousComponent]
  split <;> simp [AmplitudeTwo.angle] <;> rfl

/-- The normalized curvature and its quadratic amplitude inverse. -/
def circularModalCurvature (k k₂ : ℂ) : AmplitudeTwo ℂ := ⟨1, k, k₂⟩

def circularModalEllipseFactor (k k₂ : ℂ) : AmplitudeTwo ℂ := ⟨1, -k, k^2-k₂⟩

def circularModalTorsion (d k σ σ₂ : ℂ) : AmplitudeTwo ℂ :=
  ⟨0, -d*σ/2, -d*σ₂-d*k*σ-(σ^2+4*k^2)/6⟩

theorem circularModalCurvature_mul_ellipseFactor (k k₂ : ℂ) :
    circularModalCurvature k k₂ * circularModalEllipseFactor k k₂ = 1 := by
  apply AmplitudeTwo.ext <;> simp [circularModalCurvature, circularModalEllipseFactor]
  ring

private theorem secondAmplitude_nat_succ_unit (n : ℕ) : IsUnit ((n : AmplitudeTwo ℂ)+1) := by
  have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h := (isUnit_iff_ne_zero.mpr hn).map AmplitudeTwo.scalar
  simpa using h

private theorem secondAmplitude_nat_succ_inverse (n : ℕ) :
    ((n+1 : ℕ) : AmplitudeTwo ℂ)*AmplitudeTwo.scalar (((n : ℂ)+1)⁻¹) = 1 := by
  rw [← map_natCast AmplitudeTwo.scalar, ← map_mul, Nat.cast_add, Nat.cast_one,
      mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), map_one]

/-- On the normalized circular branch, two compatible homogeneous shape steps
of the actual second-amplitude ring agree in the tangent and normal directions.
Their binormal difference is the one pure `u^(n+1)` coefficient. -/
theorem circularSecondAmplitudeShapeStep_unique_mod_binormal {n : ℕ} (hn : 0 < n)
    (q : DiskJetData (AmplitudeTwo ℂ)) (s₁ s₂ : HomogeneousShapeStep (AmplitudeTwo ℂ) (n+1))
    (d k k₂ σ σ₂ : ℂ) (pitch rhsA rhsC rhsS rhsJ : DiskPolynomial (AmplitudeTwo ℂ))
    (hq : q.VanishesBelow 1) (hu : (q.partial 0 0).coeff 0 = circularModalEllipseFactor k k₂)
    (hv : (q.partial 1 0).coeff 0 = 0)
    (h₁ : s₁.Compatible q (diskAmplitudeAngle d) 1 (circularModalCurvature k k₂)
      (circularModalTorsion d k σ σ₂) pitch rhsA rhsC rhsS rhsJ)
    (h₂ : s₂.Compatible q (diskAmplitudeAngle d) 1 (circularModalCurvature k k₂)
      (circularModalTorsion d k σ σ₂) pitch rhsA rhsC rhsS rhsJ) :
    s₁.tangent = s₂.tangent ∧ s₁.normal = s₂.normal ∧
      ∃ b : AmplitudeTwo ℂ, s₁.binormal-s₂.binormal = monomial (Finsupp.single 0 (n+1)) b := by
  let a := circularModalEllipseFactor k k₂
  let κ := circularModalCurvature k k₂
  let τ := circularModalTorsion d k σ σ₂
  have hInv : κ*a = 1 := circularModalCurvature_mul_ellipseFactor k k₂
  have hTwo : (2 : AmplitudeTwo ℂ) * AmplitudeTwo.scalar (1/2) = 1 := by
    rw [← map_ofNat AmplitudeTwo.scalar, ← map_mul]
    norm_num
  apply homogeneousShapeStep_unique_mod_binormal hn q s₁ s₂ (diskAmplitudeAngle d) a 1 κ τ
    (AmplitudeTwo.scalar (((n : ℂ)+1)⁻¹)) (AmplitudeTwo.scalar (1/2)*a) κ
    pitch rhsA rhsC rhsS rhsJ (fun _ hp ↦ diskAmplitudeAngle_homogeneous d hp)
    secondAmplitude_nat_succ_unit hq hu hv ?_ ?_ ?_ h₁ h₂
  · simpa only [mul_one] using secondAmplitude_nat_succ_inverse n
  · calc
      2 * (1 : AmplitudeTwo ℂ)^2 * κ * (AmplitudeTwo.scalar (1/2)*a) =
          (2*AmplitudeTwo.scalar (1/2))*(κ*a) := by ring
      _ = 1 := by rw [hTwo, hInv, mul_one]
  · simpa [mul_comm] using hInv

/-- With the coefficientwise angular derivative, a pure binormal difference
between two homogeneous steps is exactly the corresponding free shape term. -/
theorem circularSecondAmplitudeShapeStep_apply_eq_add_free {j : ℕ}
    (q : DiskJetData (AmplitudeTwo ℂ)) (s s' : HomogeneousShapeStep (AmplitudeTwo ℂ) (j+2))
    (d : ℂ) (b : AmplitudeTwo ℂ) (hZ : s.tangent = s'.tangent) (hX : s.normal = s'.normal)
    (hY : s.binormal-s'.binormal = monomial (Finsupp.single 0 (j+2)) b) :
    s.apply q (diskAmplitudeAngle d) =
      s'.apply q (diskAmplitudeAngle d) + freeBinormalData j b (AmplitudeTwo.angle d b) := by
  let p : DiskPolynomial (AmplitudeTwo ℂ) := C b*uPoly^(j+2)
  have hp : p = monomial (Finsupp.single 0 (j+2)) b := by
    unfold p uPoly
    exact C_mul_X_pow_eq_monomial ..
  have hY' : s.binormal = s'.binormal+p := by
    rw [hp]
    linear_combination hY
  have hAngle : diskAmplitudeAngle d p = C (AmplitudeTwo.angle d b)*uPoly^(j+2) :=
    diskAmplitudeAngle_C_mul_u_pow d b (j+2)
  have hTerm : singleShapeTerm (diskAmplitudeAngle d) 1 (s'.binormal+p) =
      singleShapeTerm (diskAmplitudeAngle d) 1 s'.binormal + freeBinormalData j b (AmplitudeTwo.angle d b) := by
    apply congrArg₂ DiskJetData.mk
    · funext i
      fin_cases i <;> simp [singleShapeTerm, freeBinormalData, p]
    · funext i
      fin_cases i <;> simp [singleShapeTerm, freeBinormalData, diskAmplitudeAngle_add, hAngle]
  unfold HomogeneousShapeStep.apply
  rw [hZ, hX, hY', hTerm]
  simp only [DiskJetData.add_assoc]

end
end GarrenBoozer.Pressure
