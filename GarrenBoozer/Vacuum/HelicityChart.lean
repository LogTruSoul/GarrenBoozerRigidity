import GarrenBoozer.Vacuum.ToroidalReferencePitch

namespace GarrenBoozer.Vacuum

open Geometry

/-- The integer helicity relabeling, applied to the whole chart, preserves
its exact Cartesian contravariant equation with the adjusted pitch. -/
theorem exact_contravariant_changeDiskHelicity (k : ℤ) {chart : Vec3 ℝ → Vec3 ℝ}
    {a : Vec3 ℝ} {rate T : ℝ} {B : Vec3 ℝ → Vec3 ℝ}
    (hChart : DifferentiableAt ℝ chart (changeDiskHelicity (-k) a))
    (hContra : let b := changeDiskHelicity (-k) a
      fderiv ℝ chart b ![-rate*b 1,rate*b 0,1] = T • B (chart b)) :
    fderiv ℝ (chart ∘ changeDiskHelicity (-k)) a ![-(rate-k)*a 1,(rate-k)*a 0,1] =
      T • B ((chart ∘ changeDiskHelicity (-k)) a) := by
  have hF : DifferentiableAt ℝ (changeDiskHelicity (-k)) a :=
    ((changeDiskHelicity_contDiff (-k) (n := 1)).differentiable (by norm_num)) a
  rw [(hChart.hasFDerivAt.comp a hF.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  have hDir := fderiv_changeDiskHelicity_direction (-k) (rate-k) a
  dsimp only at hDir
  rw [Int.cast_neg,sub_neg_eq_add,sub_add_cancel] at hDir
  rw [hDir]
  exact hContra

/-- The inverse helicity relabeling is regular along the whole family and
its transverse initial section at zero toroidal label is unchanged. -/
theorem changeDiskHelicity_zeroSection (k : ℤ) (u v : ℝ) :
    changeDiskHelicity k ![u,v,0] = ![u,v,0] := by
  ext i
  fin_cases i <;> simp [changeDiskHelicity,boozerLineCoordinates]

end GarrenBoozer.Vacuum
