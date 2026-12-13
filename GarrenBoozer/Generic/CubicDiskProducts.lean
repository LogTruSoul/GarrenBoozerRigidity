import GarrenBoozer.Generic.DiskCoefficientEvaluation

/-! Degree-three transverse coefficients of a product in a commutative ring. -/

namespace GarrenBoozer.Generic.DiskCoefficientEvaluation

variable {R : Type*} [CommRing R]

theorem coeff_mul30 (p q : Coefficients R) :
    (p*q).coeff 3 0 =
      p.coeff 0 0*q.coeff 3 0+p.coeff 1 0*q.coeff 2 0+
      p.coeff 2 0*q.coeff 1 0+p.coeff 3 0*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 4 ×ˢ Finset.range 1, p.coeff r.1 r.2*q.coeff (3-r.1) (0-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ, add_assoc]

theorem coeff_mul21 (p q : Coefficients R) :
    (p*q).coeff 2 1 =
      p.coeff 0 0*q.coeff 2 1+p.coeff 0 1*q.coeff 2 0+
      p.coeff 1 0*q.coeff 1 1+p.coeff 1 1*q.coeff 1 0+
      p.coeff 2 0*q.coeff 0 1+p.coeff 2 1*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 3 ×ˢ Finset.range 2, p.coeff r.1 r.2*q.coeff (2-r.1) (1-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ, add_assoc]

theorem coeff_mul12 (p q : Coefficients R) :
    (p*q).coeff 1 2 =
      p.coeff 0 0*q.coeff 1 2+p.coeff 0 1*q.coeff 1 1+
      p.coeff 0 2*q.coeff 1 0+p.coeff 1 0*q.coeff 0 2+
      p.coeff 1 1*q.coeff 0 1+p.coeff 1 2*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 2 ×ˢ Finset.range 3, p.coeff r.1 r.2*q.coeff (1-r.1) (2-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ, add_assoc]

theorem coeff_mul03 (p q : Coefficients R) :
    (p*q).coeff 0 3 =
      p.coeff 0 0*q.coeff 0 3+p.coeff 0 1*q.coeff 0 2+
      p.coeff 0 2*q.coeff 0 1+p.coeff 0 3*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 1 ×ˢ Finset.range 4, p.coeff r.1 r.2*q.coeff (0-r.1) (3-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ, add_assoc]

end GarrenBoozer.Generic.DiskCoefficientEvaluation
