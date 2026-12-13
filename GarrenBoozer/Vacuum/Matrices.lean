import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace GarrenBoozer.Vacuum

open Matrix

/-- The block Gram matrix of the quadratic and cubic angular monomials.
Its cubic block is also the pressure-branch matrix. -/
def Wv : Matrix (Fin 7) (Fin 7) ℚ := (1/16 : ℚ) •
  !![6,0,2,0,0,0,0;
     0,2,0,0,0,0,0;
     2,0,6,0,0,0,0;
     0,0,0,5,0,1,0;
     0,0,0,0,1,0,1;
     0,0,0,1,0,1,0;
     0,0,0,0,1,0,5]

def WvInv : Matrix (Fin 7) (Fin 7) ℚ :=
  !![3,0,-1,0,0,0,0;
     0,8,0,0,0,0,0;
     -1,0,3,0,0,0,0;
     0,0,0,4,0,-4,0;
     0,0,0,0,20,0,-4;
     0,0,0,-4,0,20,0;
     0,0,0,0,-4,0,4]

def Lv : Matrix (Fin 3) (Fin 7) ℚ :=
  !![1,0,1,0,0,0,0;
     0,1/2,0,0,1,0,3;
     4,0,3,3,0,1,0]

def vacuumDual : Matrix (Fin 3) (Fin 3) ℚ :=
  !![4,0,14; 0,34,0; 14,0,83]

def vacuumDualInv : Matrix (Fin 3) (Fin 3) ℚ :=
  !![83/136,0,-7/68; 0,1/34,0; -7/68,0,1/34]

def weightedRightInverse : Matrix (Fin 7) (Fin 3) ℚ :=
  (1/17 : ℚ) • !![5,0,1; 0,2,0; 12,0,-1; -14,0,4; 0,4,0; -14,0,4; 0,4,0]

theorem Wv_inverse : Wv * WvInv = 1 ∧ WvInv * Wv = 1 := by decide +kernel

theorem vacuum_dual_gram : Lv * WvInv * Lvᵀ = vacuumDual := by decide +kernel

theorem vacuum_dual_inverse : vacuumDual * vacuumDualInv = 1 ∧ vacuumDualInv * vacuumDual = 1 := by
  decide +kernel

theorem vacuum_weighted_right_inverse :
    WvInv * Lvᵀ * vacuumDualInv = weightedRightInverse ∧ Lv * weightedRightInverse = 1 := by
  decide +kernel

end GarrenBoozer.Vacuum
