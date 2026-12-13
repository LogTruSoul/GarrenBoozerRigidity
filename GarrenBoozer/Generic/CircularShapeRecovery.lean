import GarrenBoozer.Generic.CircularEvaluator

/-! Agreement of the common circular evaluator with a retained
homogeneous shape step. The free coefficient is the pure-u
binormal term, as in the manuscript's triangular recurrence. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Finsupp

noncomputable section

variable {K R : Type*} [Field K] [CharZero K] [CommRing R]

theorem circularParticularStep_addFree_of_compatible (j : ℕ) (ι : K →+* R)
    (q : DiskJetData R) (s : HomogeneousShapeStep R (j+2))
    (D : DiskPolynomial R → DiskPolynomial R) (angle : R → R)
    (hD : ∀ p, p.IsHomogeneous (j+2) → (D p).IsHomogeneous (j+2))
    (hAdd : ∀ p r, D (p+r) = D p+D r)
    (hPure : ∀ r, D (C r*uPoly^(j+2)) = C (angle r)*uPoly^(j+2))
    (a κ τ κInv aInv : R) (P : CircularTargets R)
    (hq : q.VanishesBelow 1) (hu : (q.partial 0 0).coeff 0 = a)
    (hv : (q.partial 1 0).coeff 0 = 0) (hκ : κ*κInv = 1) (ha : a*aInv = 1)
    (hRows : s.Compatible q D 1 κ τ P.pitch P.covariantU P.covariantV P.metric P.jacobian) :
    let h := s.binormal.coeff (single 0 (j+2))
    s.apply q D = circularParticularStep (j+1) ι q D κ τ κInv aInv P+
      freeBinormalData j h (angle h) := by
  intro h
  let n := j+1
  let inv := fun d : ℕ => ι (((d : K)+1)⁻¹)
  have hNonzero (d : ℕ) : (d : K)+1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero d)
  have hInv (d : ℕ) : ((d : R)+1)*inv d = 1 := by
    simpa only [inv, map_mul, map_add, map_natCast, map_one] using
      congrArg ι (mul_inv_cancel₀ (hNonzero d))
  have hN (d : ℕ) : IsUnit ((d : R)+1) := by
    simpa only [map_natCast, map_add, map_one] using (isUnit_iff_ne_zero.mpr (hNonzero d)).map ι
  have hDenZ : (↑(n+1) : R)*1*inv n = 1 := by
    simpa only [Nat.cast_succ, mul_one] using hInv n
  have h₂ : (2 : R)*ι (1/2) = 1 := by
    rw [← map_ofNat ι 2, ← map_mul]
    norm_num
  have hDenX : 2*(1 : R)^2*κ*(ι (1/2)*κInv) = 1 := by
    calc
      _ = (2*ι (1/2))*(κ*κInv) := by ring
      _ = 1 := by rw [h₂, hκ, mul_one]
  have hDenY : (1 : R)*a*aInv = 1 := by simpa using ha
  have hstep := triangularShapeCoefficients_of_compatible (n := n) (Nat.succ_pos j)
    q s D a 1 κ τ (inv n) (ι (1/2)*κInv) aInv inv P.pitch P.covariantU P.covariantV P.metric P.jacobian
    hD hN (fun k _ => hInv k) hq hu hv hDenZ hDenX hDenY hRows
  let v := triangularShapeCoefficients (n := n) q D 1 κ τ (inv n) (ι (1/2)*κInv) aInv 0 inv
    P.pitch P.covariantU P.covariantV P.metric P.jacobian
  have hZ : v.1 = s.tangent := congrArg Prod.fst hstep
  have hX : v.2.1 = s.normal := congrArg (fun r => r.2.1) hstep
  have hY₀ := congrArg (fun r => r.2.2) hstep
  have hY : s.binormal = v.2.2+C h*uPoly^(j+2) := by
    rw [show C h*uPoly^(j+2) = monomial (single 0 (j+2)) h from C_mul_X_pow_eq_monomial ..]
    simpa only [triangularShapeCoefficients, v, monomial_zero, add_zero] using hY₀.symm
  have hBinormal : singleShapeTerm D 1 (v.2.2+C h*uPoly^(j+2)) =
      singleShapeTerm D 1 v.2.2+freeBinormalData j h (angle h) := by
    apply congrArg₂ DiskJetData.mk <;> funext i <;> fin_cases i <;>
      simp [singleShapeTerm, freeBinormalData, hAdd, hPure]
  change ((q+singleShapeTerm D 2 s.tangent)+singleShapeTerm D 0 s.normal)+
      singleShapeTerm D 1 s.binormal =
    (((q+singleShapeTerm D 2 v.1)+singleShapeTerm D 0 v.2.1)+singleShapeTerm D 1 v.2.2)+
      freeBinormalData j h (angle h)
  rw [← hZ, ← hX, hY, hBinormal]
  simp only [DiskJetData.add_assoc]

end

end GarrenBoozer.Generic
