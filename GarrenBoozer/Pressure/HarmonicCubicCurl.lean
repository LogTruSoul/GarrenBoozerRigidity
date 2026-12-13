import GarrenBoozer.NearAxis.AmplitudeTruncation
import GarrenBoozer.NearAxis.FreeBinormal
import GarrenBoozer.Pressure.HarmonicCubicAudit

/-! The Frenet covariant cross term for the cubic cosine perturbation in
the pressure statement audit. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Matrix
open AmplitudeTwo

noncomputable section

private abbrev A := AmplitudeTwo ℂ
private abbrev Disk := DiskPolynomial A

private def leadingEllipse (d k σ : ℂ) : DiskJetData A :=
  ⟨![C ⟨1,-k,0⟩*uPoly, C ⟨0,σ,0⟩*uPoly+C ⟨1,k,0⟩*vPoly, 0],
    ![C ⟨0,-d*k,0⟩*uPoly, C ⟨0,d*σ,0⟩*uPoly+C ⟨0,d*k,0⟩*vPoly, 0]⟩

/-- The normal and binormal terms come from the cubic metric and Jacobian
corrections. The particular binormal has zero constant of integration in `v`. -/
private def cosineShape (d k σ : ℂ) : DiskJetData A :=
  let X := uPoly^3-3*uPoly*vPoly^2
  let Y := -(3*uPoly^2*vPoly)+vPoly^3
  ⟨![C ⟨0,1,-k⟩*X, C ⟨0,1,k⟩*Y-C ⟨0,0,3*σ⟩*uPoly*vPoly^2, 0],
    ![C ⟨0,d,-2*d*k⟩*X, C ⟨0,d,2*d*k⟩*Y-C ⟨0,0,6*d*σ⟩*uPoly*vPoly^2, 0]⟩

theorem harmonicCosineShape_metric (d k σ : ℂ) :
    C (⟨1,k,0⟩ : A) * (cosineShape d k σ).shape 0 =
      C (⟨0,1,0⟩ : A) * (uPoly^3-3*uPoly*vPoly^2) := by
  have hp : (⟨1,k,0⟩ : A) * ⟨0,1,-k⟩ = ⟨0,1,0⟩ := by
    ext <;> simp
  change C (⟨1,k,0⟩ : A) * (C (⟨0,1,-k⟩ : A) * _) = _
  rw [← mul_assoc, ← map_mul, hp]

theorem harmonicCosineShape_linearJacobian (d k σ : ℂ) :
    let q := leadingEllipse d k σ
    let r := cosineShape d k σ
    q.partial 0 0 * r.partial 1 1 + r.partial 0 0 * q.partial 1 1 -
      r.partial 1 0 * q.partial 0 1 = 0 := by
  let a : A := ⟨1,-k,0⟩
  let b : A := ⟨0,σ,0⟩
  let c : A := ⟨1,k,0⟩
  let η : A := ⟨0,1,0⟩
  have ex : (⟨0,1,-k⟩ : A) = a*η := by apply AmplitudeTwo.ext <;> simp [a,η]
  have ey : (⟨0,1,k⟩ : A) = c*η := by apply AmplitudeTwo.ext <;> simp [c,η]
  have es : (⟨0,0,3*σ⟩ : A) = scalar 3*(b*η) := by
    apply AmplitudeTwo.ext <;> simp [b,η]
  have ha : (⟨1,-k,0⟩ : A) = a := rfl
  have hb : (⟨0,σ,0⟩ : A) = b := rfl
  have hc : (⟨1,k,0⟩ : A) = c := rfl
  have hderiv (j : Fin 2) : pderiv j (3 : Disk) = 0 := (pderiv j).map_natCast 3
  have hthree : scalar (3 : ℂ) = (3 : A) := map_natCast (scalar : ℂ →+* A) 3
  have hCthree : C (3 : A) = (3 : Disk) := map_natCast C 3
  simp only [leadingEllipse, cosineShape, DiskJetData.partial, cons_val_zero, cons_val_one]
  change _ = (0 : Disk)
  rw [ex, ey, es, ha, hb, hc]
  simp [pderiv_X, uPoly, vPoly, hderiv, hthree, hCthree]
  ring

private def harmonicCovariantCross (d k τ σ : ℂ) (j : Fin 2) : Disk :=
  let q := leadingEllipse d k σ
  let r := cosineShape d k σ
  let pitch : Disk := C (AmplitudeTwo.scalar (1/3))
  (q.fieldLine 1 ⟨1,k,0⟩ ⟨0,τ,0⟩ pitch ⬝ᵥ r.partial j) +
    (r.fieldLineChange 1 ⟨1,k,0⟩ ⟨0,τ,0⟩ pitch ⬝ᵥ q.partial j)

private def harmonicCrossCurl (d k τ σ : ℂ) : Disk :=
  transverseCurl (harmonicCovariantCross d k τ σ 0) (harmonicCovariantCross d k τ σ 1)

private def curlRay (d k τ σ : ℂ) (u v : A) : A :=
  eval ![u,v] (harmonicCrossCurl d k τ σ)

/-- Covariant curl terms linear in a cubic cosine correction. The first component
includes the binormal correction that cancels the mixed transverse coefficient. -/
def harmonicCrossRows (d k τ σ : ℂ) : Fin 2 → A :=
  let f20 := curlRay d k τ σ 1 0
  let f02 := curlRay d k τ σ 0 1
  let f11 := curlRay d k τ σ 1 1 - f20 - f02
  let h := (⟨1,-k,0⟩ : A) * scalar (1/2) * f11
  ![f20 + 3*((⟨1,k,0⟩ : A)*angle d h +
      ((⟨0,2*σ/3,0⟩ : A) - ⟨0,d*k,0⟩)*h), f02]

private theorem scalarProj (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : A).constant = OfNat.ofNat n := constant_natCast n

private theorem linearProj (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : A).linear = 0 := linear_natCast n

private theorem quadraticProj (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : A).quadratic = 0 := quadratic_natCast n

private theorem pderiv_ofNat (j : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    pderiv j (ofNat(n) : Disk) = 0 := (pderiv j).map_natCast n

set_option maxHeartbeats 1500000 in
theorem harmonicCrossCurl_cosine_algebraic (d k τ σ : ℂ) (h : d*σ = -2*τ) :
    (harmonicCrossRows d k τ σ 1).quadratic = 16*k+12*τ := by
  simp only [harmonicCrossRows, Matrix.cons_val_one, Matrix.cons_val_zero,
    curlRay, harmonicCrossCurl, transverseCurl]
  simp [harmonicCovariantCross, leadingEllipse, cosineShape, DiskJetData.fieldLine,
    DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
    dotProduct, Fin.sum_univ_three, pderiv_X, uPoly, vPoly, pderiv_ofNat]
  norm_num [scalarProj, linearProj, quadraticProj]
  linear_combination -6*h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem harmonicCrossCurl_cosine_differential (d k τ σ : ℂ) (h : d*σ = -2*τ) :
    (harmonicCrossRows d k τ σ 0).quadratic = -72*d^2*k-16*k+84*τ := by
  simp only [harmonicCrossRows, Matrix.cons_val_zero,
    curlRay, harmonicCrossCurl, transverseCurl]
  simp [harmonicCovariantCross, leadingEllipse, cosineShape, DiskJetData.fieldLine,
    DiskJetData.fieldLineChange, DiskJetData.toroidalChange, DiskJetData.partial,
    dotProduct, Fin.sum_univ_three, pderiv_X, uPoly, vPoly, pderiv_ofNat, AmplitudeTwo.angle]
  norm_num [scalarProj, linearProj, quadraticProj]
  linear_combination -42*h

theorem modeTwoCosineIncrement_from_covariant_cross (c : ℝ) :
    let d : ℂ := 2*Complex.I
    let k : ℂ := -(4 : ℂ) * stagedAxisB (c : ℂ)
    let τ : ℂ := (4 : ℂ) * stagedAxisA (c : ℂ) 4
    let F := harmonicCrossRows d k τ (-2*τ/d)
    (![0, (F 0).quadratic, (F 1).quadratic] : Fin 3 → ℂ) =
      fun j => (modeTwoCosineIncrement c j : ℂ) := by
  intro d k τ F
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have h : d * (-2*τ/d) = -2*τ := by
    field_simp
  have hd₂ : d^2 = -4 := by
    dsimp only [d]
    rw [mul_pow, Complex.I_sq]
    norm_num
  funext i
  fin_cases i
  · simp [modeTwoCosineIncrement]
  · change (F 0).quadratic = _
    rw [harmonicCrossCurl_cosine_differential d k τ _ h, hd₂]
    simp [k, τ, stagedAxisA, stagedAxisB, modeTwoCosineIncrement]
    ring
  · change (F 1).quadratic = _
    rw [harmonicCrossCurl_cosine_algebraic d k τ _ h]
    simp [k, τ, stagedAxisA, stagedAxisB, modeTwoCosineIncrement]
    ring

end

end GarrenBoozer.Pressure
