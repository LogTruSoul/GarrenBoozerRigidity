import GarrenBoozer.Pressure.RawStrengthResponse

/-! The quartic strength freedom in the circular pressure recurrence. -/

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Matrix

noncomputable section

private abbrev Disk := DiskPolynomial ℂ
private abbrev Cubic := Fin 4 → ℂ

private def poloidal (p : Disk) : Disk := uPoly*pderiv 1 p-vPoly*pderiv 0 p

/-- The degree-three mode operator at the circular pitch 1/3. -/
def fourthOrderPoloidalMode (d : ℂ) (w : Cubic) : Cubic :=
  ![d*w 0+w 1/3, d*w 1-w 0+2*w 2/3, d*w 2-2*w 1/3+w 3, d*w 3-w 2/3]

private def spin (w : Cubic) : Cubic := fourthOrderPoloidalMode 0 w

theorem fourthOrderPoloidalMode_surjective (d : ℂ) (h₁ : d^2+1 ≠ 0) (h₂ : d^2+1/9 ≠ 0) :
    Function.Surjective (fourthOrderPoloidalMode d) := by
  intro f
  let g := spin f
  let h := spin (spin f)
  let j := spin (spin (spin f))
  let Δ := (d^2+1)*(d^2+1/9)
  have hΔ : Δ ≠ 0 := mul_ne_zero h₁ h₂
  refine ⟨fun k => ((d^3+10*d/9)*f k-(d^2+10/9)*g k+d*h k-j k)/Δ, ?_⟩
  funext k
  fin_cases k <;> simp [fourthOrderPoloidalMode, g,h,j,spin] <;> field_simp [hΔ] <;>
    dsimp only [Δ] <;> ring

private def quarticNormal (w : Cubic) : Disk :=
  C (-w 1/12)*uPoly^4 + C (-w 2/3)*uPoly*vPoly^3 + C (-w 3/4)*vPoly^4

private def quarticBinormal (w : Cubic) : Disk :=
  C (w 0/4)*uPoly^4+C (w 1/3)*uPoly^3*vPoly+C (w 2/12)*vPoly^4

private theorem quarticCorrection_div (w : Cubic) :
    pderiv 0 (quarticNormal w) + pderiv 1 (quarticBinormal w) = 0 := by
  have h₁ := congrArg (C (σ := Fin 2)) (show 4*(-w 1/12)+w 1/3 = (0 : ℂ) by ring)
  have h₂ := congrArg (C (σ := Fin 2)) (show -w 2/3+4*(w 2/12) = (0 : ℂ) by ring)
  simp only [map_mul, map_add, map_ofNat, map_zero] at h₁ h₂
  simp [quarticNormal, quarticBinormal, pderiv_X, uPoly, vPoly]
  linear_combination (MvPolynomial.X (0 : Fin 2))^3*h₁+(MvPolynomial.X (1 : Fin 2))^3*h₂

private theorem quarticCorrection_curl (w : Cubic) :
    pderiv 0 (quarticBinormal w) - pderiv 1 (quarticNormal w) = cubicDiskForm w := by
  have h₀ := congrArg (C (σ := Fin 2)) (show 4*(w 0/4)-w 0 = (0 : ℂ) by ring)
  have h₁ := congrArg (C (σ := Fin 2)) (show 3*(w 1/3)-w 1 = (0 : ℂ) by ring)
  have h₂ := congrArg (C (σ := Fin 2)) (show -3*(-w 2/3)-w 2 = (0 : ℂ) by ring)
  have h₃ := congrArg (C (σ := Fin 2)) (show -4*(-w 3/4)-w 3 = (0 : ℂ) by ring)
  simp only [map_mul, map_sub, map_neg, map_ofNat, map_zero] at h₀ h₁ h₂ h₃
  simp [quarticNormal, quarticBinormal, cubicDiskForm, pderiv_X, uPoly, vPoly]
  let u : Disk := MvPolynomial.X (0 : Fin 2)
  let v : Disk := MvPolynomial.X (1 : Fin 2)
  linear_combination u^3*h₀ + u^2*v*h₁ + u*v^2*h₂ + v^3*h₃

private theorem cubicMode_eval (d : ℂ) (w : Cubic) :
    C d*cubicDiskForm w+C (1/3 : ℂ)*poloidal (cubicDiskForm w) =
      cubicDiskForm (fourthOrderPoloidalMode d w) := by
  simp [poloidal, cubicDiskForm, fourthOrderPoloidalMode, pderiv_X, uPoly, vPoly]
  simp only [div_eq_mul_inv, map_mul, map_ofNat]
  have h := congrArg (C (σ := Fin 2)) (show 3*(1/3 : ℂ) = 1 by norm_num)
  simp only [map_mul, map_ofNat, map_one] at h
  simp only [div_eq_mul_inv, one_mul] at h
  let u : Disk := MvPolynomial.X (0 : Fin 2)
  let v : Disk := MvPolynomial.X (1 : Fin 2)
  linear_combination (-C (w 0)*u^2*v+C (w 3)*u*v^2)*h

/- The linear covariant change at the circle, with X/Y the degree-four change.
It is the cross term of the two dot products in A and C. -/
private def leadingCircle : DiskJetData ℂ := ⟨![uPoly,vPoly,0], 0⟩

private def planarCorrection (d : ℂ) (X Y : Disk) : DiskJetData ℂ :=
  ⟨![X,Y,0], ![C d*X,C d*Y,0]⟩

private def covariantCrossAtCircle (d : ℂ) (X Y : Disk) (j : Fin 2) : Disk :=
  let q := leadingCircle
  let r := planarCorrection d X Y
  let w : Disk := C (1/3 : ℂ)
  (q.fieldLine 1 1 0 w ⬝ᵥ r.partial j) +
    (r.fieldLineChange 1 1 0 w ⬝ᵥ q.partial j)

theorem covariantCrossAtCircle_eq_rawIncrement (d : ℂ) (X Y : Disk) (j : Fin 2) :
    let q := leadingCircle
    let r := planarCorrection d X Y
    let w : Disk := C (1/3 : ℂ)
    covariantCrossAtCircle d X Y j =
      (q+r).rawCovariant 1 1 0 w 0 j - q.rawCovariant 1 1 0 w 0 j -
        (r.fieldLineChange 1 1 0 w ⬝ᵥ r.partial j) := by
  simp [covariantCrossAtCircle, DiskJetData.rawCovariant, DiskJetData.fieldLine_add,
    DiskJetData.partial_add, dotProduct, Fin.sum_univ_three]
  ring

private theorem curl_covariantCrossAtCircle (d : ℂ) (X Y : Disk)
    (hdiv : pderiv 0 X+pderiv 1 Y = 0) :
    transverseCurl (covariantCrossAtCircle d X Y 0) (covariantCrossAtCircle d X Y 1) =
      let W := pderiv 0 Y-pderiv 1 X
      C d*W+C (1/3 : ℂ)*poloidal W := by
  simp [covariantCrossAtCircle, leadingCircle, planarCorrection, transverseCurl, poloidal,
    DiskJetData.fieldLine, DiskJetData.fieldLineChange, DiskJetData.toroidalChange,
    DiskJetData.partial, dotProduct, Fin.sum_univ_three, pderiv_X, uPoly, vPoly,
    pderiv_comm (0 : Fin 2) (1 : Fin 2)]
  linear_combination (2*C ((3 : ℂ)⁻¹))*hdiv

theorem circularPitch_cubicMode_noncharacteristic (n : ℤ) (h₁ : n ≠ 1) (h₂ : n ≠ -1) :
    (((n : ℂ)*Complex.I)^2+1 ≠ 0) ∧ (((n : ℂ)*Complex.I)^2+1/9 ≠ 0) := by
  have hsq : ((n : ℂ)*Complex.I)^2 = -(n : ℂ)^2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hsq]
  constructor
  · intro h
    have hc : (n : ℂ)^2 = 1 := by linear_combination -h
    have hn : n^2 = 1 := by exact_mod_cast hc
    have hh : (n-1)*(n+1) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp hh with hh|hh <;> omega
  · intro h
    have hc : ((3*n : ℤ) : ℂ)^2 = 1 := by
      push_cast
      linear_combination -9*h
    have hn : (3*n)^2 = 1 := by exact_mod_cast hc
    have hh : (3*n-1)*(3*n+1) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp hh with hh|hh <;> omega

/-- At non-characteristic toroidal frequency, varying the quartic strength and
the free binormal integration coefficient can realize any degree-three
covariant curl. The change preserves the required degree-three Jacobian. -/
theorem fourthOrderStrength_realizes_cubicCurl (d : ℂ)
    (h₁ : d^2+1 ≠ 0) (h₂ : d^2+1/9 ≠ 0) (f : Cubic) :
    ∃ w : Cubic,
      pderiv 0 (quarticNormal w)+pderiv 1 (quarticBinormal w) = 0 ∧
      transverseCurl
          (covariantCrossAtCircle d (quarticNormal w) (quarticBinormal w) 0)
          (covariantCrossAtCircle d (quarticNormal w) (quarticBinormal w) 1) = cubicDiskForm f := by
  obtain ⟨w, hw⟩ := fourthOrderPoloidalMode_surjective d h₁ h₂ f
  refine ⟨w, quarticCorrection_div w, ?_⟩
  rw [curl_covariantCrossAtCircle _ _ _ (quarticCorrection_div w)]
  dsimp only
  rw [quarticCorrection_curl, cubicMode_eval, hw]

theorem fourthOrderStrength_realizes_cubicCurl_at_integer (n : ℤ)
    (h₁ : n ≠ 1) (h₂ : n ≠ -1) (f : Cubic) :
    let d := (n : ℂ)*Complex.I
    ∃ w : Cubic,
      pderiv 0 (quarticNormal w)+pderiv 1 (quarticBinormal w) = 0 ∧
      transverseCurl
        (covariantCrossAtCircle d (quarticNormal w) (quarticBinormal w) 0)
        (covariantCrossAtCircle d (quarticNormal w) (quarticBinormal w) 1) = cubicDiskForm f := by
  obtain ⟨h, h'⟩ := circularPitch_cubicMode_noncharacteristic n h₁ h₂
  exact fourthOrderStrength_realizes_cubicCurl _ h h' f

end

end GarrenBoozer.Pressure
