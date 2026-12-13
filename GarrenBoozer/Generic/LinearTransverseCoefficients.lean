import GarrenBoozer.Generic.LinearQuadraticCovariantScalars

/-! Coefficient rules for formal transverse differentiation, multiplication
by a disk coordinate, and poloidal rotation. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [CommRing K]

theorem transverseCoefficient_add (p q : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (p+q) i j = transverseCoefficient p i j+transverseCoefficient q i j := by
  simp [transverseCoefficient]

theorem transverseCoefficient_sub (p q : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (p-q) i j = transverseCoefficient p i j-transverseCoefficient q i j := by
  simp [transverseCoefficient]

theorem transverseCoefficient_neg (p : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (-p) i j = -transverseCoefficient p i j := by simp [transverseCoefficient]

theorem transverseCoefficient_scalar (c : K) (p : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (C c*p) i j = c*transverseCoefficient p i j := by
  simp [transverseCoefficient,coeff_C_mul]

theorem transverseCoefficient_u_succ (p : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (uPoly*p) (i+1) j = transverseCoefficient p i j := by
  have h : (Finsupp.single (0:Fin 2) 1+Finsupp.single 0 i)+Finsupp.single 1 j =
      Finsupp.single 0 (i+1)+Finsupp.single 1 j := by rw [← Finsupp.single_add,add_comm 1 i]
  rw [transverseCoefficient,← h,add_assoc,show (uPoly : DiskPolynomial K) = MvPolynomial.X 0 from rfl,coeff_X_mul]
  rfl

theorem transverseCoefficient_v_succ (p : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (vPoly*p) i (j+1) = transverseCoefficient p i j := by
  have h : (Finsupp.single (1:Fin 2) 1+Finsupp.single 0 i)+Finsupp.single 1 j =
      Finsupp.single 0 i+Finsupp.single 1 (j+1) := by rw [add_comm (Finsupp.single 1 1),add_assoc,← Finsupp.single_add,add_comm 1 j]
  rw [transverseCoefficient,← h,add_assoc,show (vPoly : DiskPolynomial K) = MvPolynomial.X 1 from rfl,coeff_X_mul]
  rfl

theorem transverseCoefficient_u_zero (p : DiskPolynomial K) (j : ℕ) :
    transverseCoefficient (uPoly*p) 0 j = 0 := by
  simp [transverseCoefficient,uPoly,coeff_X_mul',Finsupp.mem_support_iff]

theorem transverseCoefficient_v_zero (p : DiskPolynomial K) (i : ℕ) :
    transverseCoefficient (vPoly*p) i 0 = 0 := by
  simp [transverseCoefficient,vPoly,coeff_X_mul',Finsupp.mem_support_iff]

theorem transverseCoefficient_pderiv_u (p : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (pderiv 0 p) i j = ((i:K)+1)*transverseCoefficient p (i+1) j := by
  simp only [transverseCoefficient,coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0:Fin 2) ≠ 1 by decide),add_zero,Nat.cast_add,Nat.cast_one]
  rw [add_right_comm,← Finsupp.single_add,mul_comm]

theorem transverseCoefficient_pderiv_v (p : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (pderiv 1 p) i j = ((j:K)+1)*transverseCoefficient p i (j+1) := by
  simp only [transverseCoefficient,coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (1:Fin 2) ≠ 0 by decide),zero_add,Nat.cast_add,Nat.cast_one]
  rw [add_assoc,← Finsupp.single_add,mul_comm]

theorem transverseCoefficient_rotation_12 (p : DiskPolynomial K) :
    transverseCoefficient (frequencyDiskRotation p) 1 2 =
      3*transverseCoefficient p 0 3-2*transverseCoefficient p 2 1 := by
  unfold frequencyDiskRotation
  have hu : transverseCoefficient (uPoly*pderiv 1 p) 1 2 = transverseCoefficient (pderiv 1 p) 0 2 :=
    transverseCoefficient_u_succ _ 0 2
  have hv : transverseCoefficient (vPoly*pderiv 0 p) 1 2 = transverseCoefficient (pderiv 0 p) 1 1 :=
    transverseCoefficient_v_succ _ 1 1
  rw [transverseCoefficient_sub,hu,hv,transverseCoefficient_pderiv_u,transverseCoefficient_pderiv_v]
  norm_num

theorem transverseCoefficient_rotation_21 (p : DiskPolynomial K) :
    transverseCoefficient (frequencyDiskRotation p) 2 1 =
      2*transverseCoefficient p 1 2-3*transverseCoefficient p 3 0 := by
  unfold frequencyDiskRotation
  have hu : transverseCoefficient (uPoly*pderiv 1 p) 2 1 = transverseCoefficient (pderiv 1 p) 1 1 :=
    transverseCoefficient_u_succ _ 1 1
  have hv : transverseCoefficient (vPoly*pderiv 0 p) 2 1 = transverseCoefficient (pderiv 0 p) 2 0 :=
    transverseCoefficient_v_succ _ 2 0
  rw [transverseCoefficient_sub,hu,hv,transverseCoefficient_pderiv_u,transverseCoefficient_pderiv_v]
  norm_num

theorem transverseCoefficient_rotation_30 (p : DiskPolynomial K) :
    transverseCoefficient (frequencyDiskRotation p) 3 0 = transverseCoefficient p 2 1 := by
  unfold frequencyDiskRotation
  have ht : transverseCoefficient (uPoly*pderiv 1 p) 3 0 = transverseCoefficient (pderiv 1 p) 2 0 :=
    transverseCoefficient_u_succ _ 2 0
  rw [transverseCoefficient_sub,ht,transverseCoefficient_v_zero,transverseCoefficient_pderiv_v]
  simp

theorem transverseCoefficient_rotation_03 (p : DiskPolynomial K) :
    transverseCoefficient (frequencyDiskRotation p) 0 3 = -transverseCoefficient p 1 2 := by
  unfold frequencyDiskRotation
  have ht : transverseCoefficient (vPoly*pderiv 0 p) 0 3 = transverseCoefficient (pderiv 0 p) 0 2 :=
    transverseCoefficient_v_succ _ 0 2
  rw [transverseCoefficient_sub,ht,transverseCoefficient_u_zero,transverseCoefficient_pderiv_u]
  simp

end

end GarrenBoozer.Generic
