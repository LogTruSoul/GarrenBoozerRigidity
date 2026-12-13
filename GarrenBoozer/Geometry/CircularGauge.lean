import GarrenBoozer.Geometry.CircularAxis
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Axisymmetric and rigid normal displacements of the unit circle, and
the tangential displacement induced by a change of angular label. -/

namespace GarrenBoozer.Geometry

open Matrix

/-- Infinitesimal translation and rotation with prescribed first angular
harmonics of the radial and vertical displacements. -/
noncomputable def rigidCircleDisplacement (a b c d e : ℝ) (φ : ℝ) : Vec3 ℝ :=
  ![a, b, e] + (![d, -c, 0] ⨯₃ circleRadial φ)

theorem rigidCircleDisplacement_components (a b c d e φ : ℝ) :
    rigidCircleDisplacement a b c d e φ ⬝ᵥ circleRadial φ =
      a*Real.cos φ + b*Real.sin φ ∧
    rigidCircleDisplacement a b c d e φ ⬝ᵥ basisPhi =
      c*Real.cos φ + d*Real.sin φ + e := by
  constructor <;>
    simp [rigidCircleDisplacement, circleRadial, cross_apply, basisPhi, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- Changing the angular label contributes exactly an arbitrary tangent
vector at first order. -/
theorem circle_reparametrization_tangent (φ s : ℝ) :
    HasDerivAt (fun δ : ℝ => circleRadial (φ+δ*s)) (s • circleTangent φ) 0 := by
  have ht : HasDerivAt (fun δ : ℝ => φ+δ*s) s 0 := by
    change HasDerivAt ((fun _ : ℝ => φ) + fun δ => δ*s) s 0
    simpa only [id_eq, zero_add, one_mul] using
      (hasDerivAt_const (0 : ℝ) φ).add ((hasDerivAt_id 0).mul_const s)
  have hc := (hasDerivAt_circleRadial φ).scomp_of_eq 0 ht (by simp)
  simpa [Function.comp_def] using hc

/-- All normal displacements supported in the zero and first harmonic have
the indicated rigid part and the axisymmetric radial change. Any remaining
tangential component can be realized by the angular relabeling derivative. -/
theorem circle_normal_modes_decomposition (a b c d e radius φ : ℝ) :
    ∃ v : Vec3 ℝ,
      v = radius • circleRadial φ + rigidCircleDisplacement a b c d e φ ∧
      v ⬝ᵥ circleRadial φ = radius + a*Real.cos φ + b*Real.sin φ ∧
      v ⬝ᵥ basisPhi = c*Real.cos φ + d*Real.sin φ + e := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [rigidCircleDisplacement, circleRadial, cross_apply, dotProduct, Fin.sum_univ_three,
      smul_eq_mul]
    linear_combination radius * Real.sin_sq_add_cos_sq φ
  · simp [rigidCircleDisplacement, circleRadial, cross_apply, basisPhi, dotProduct,
      Fin.sum_univ_three, smul_eq_mul]
    ring

end GarrenBoozer.Geometry
