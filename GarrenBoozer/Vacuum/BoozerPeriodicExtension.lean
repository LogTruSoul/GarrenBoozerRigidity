import GarrenBoozer.Vacuum.CanonicalBoozerGeometry

namespace GarrenBoozer.Vacuum

open Filter Topology Set Geometry NearAxis Matrix

def chartBase (q : ℝ × Vec3 ℝ) : ℝ × Transverse :=
  (q.1, ![q.2 0, q.2 1])

private theorem continuous_chartBase : Continuous chartBase := by
  unfold chartBase
  fun_prop

@[simp] theorem chartBase_slice (δ t : ℝ) (w : Transverse) :
    chartBase (δ, transverseSlice t w) = (δ,w) := by
  rw [transverseSlice_coordinates]
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> rfl

/-- Extend a chart from its parameter and transverse domain, keeping the
periodic angular lifts on that domain. -/
noncomputable def extendPeriodicBoozerChart {V : Type*} [Zero V] (U : Set (ℝ × Transverse))
    (X : ℝ × Vec3 ℝ → V) (q : ℝ × Vec3 ℝ) : V := by
  classical
  exact if chartBase q ∈ U then X q else 0

theorem extendPeriodicBoozerChart_eventuallyEq {V : Type*} [Zero V] {U : Set (ℝ × Transverse)}
    (X : ℝ × Vec3 ℝ → V) {q : ℝ × Vec3 ℝ} (hU : U ∈ 𝓝 (chartBase q)) :
    extendPeriodicBoozerChart U X =ᶠ[𝓝 q] X := by
  filter_upwards [continuous_chartBase.continuousAt.preimage_mem_nhds hU] with p hp
  exact ite_eq_left (show chartBase p ∈ U from hp)

theorem extendPeriodicBoozerChart_eq {V : Type*} [Zero V] {U : Set (ℝ × Transverse)}
    (X : ℝ × Vec3 ℝ → V) {q : ℝ × Vec3 ℝ} (hq : chartBase q ∈ U) :
    extendPeriodicBoozerChart U X q = X q := ite_eq_left hq

theorem chartBase_diskPsi (scale : ℝ → ℝ) (q : ℝ × Vec3 ℝ) :
    diskPsi (scale (chartBase q).1) (transverseSlice 0 (chartBase q).2) = diskPsi (scale q.1) q.2 := by
  simp [chartBase,diskPsi,transverseSlice_coordinates]

theorem paired_extendPeriodicBoozerChart {V : Type*} [Zero V] (U : Set (ℝ × Transverse))
    (X : ℝ × Vec3 ℝ → V) (period : ℝ)
    (hPer : ∀ p ∈ U, Function.Periodic (fun t => X (p.1,transverseSlice t p.2)) period) :
    ∀ p : ℝ × Transverse,
      Function.Periodic (fun t => extendPeriodicBoozerChart U X (p.1,transverseSlice t p.2)) period := by
  intro p t
  rcases p with ⟨δ,w⟩
  by_cases hp : (δ,w) ∈ U
  · have h (u : ℝ) : extendPeriodicBoozerChart U X (δ,transverseSlice u w) = X (δ,transverseSlice u w) := by
      have hu : chartBase (δ,transverseSlice u w) ∈ U := by rwa [chartBase_slice]
      exact extendPeriodicBoozerChart_eq X hu
    change extendPeriodicBoozerChart U X (δ,transverseSlice (t+period) w) =
      extendPeriodicBoozerChart U X (δ,transverseSlice t w)
    rw [h (t+period),h t]
    exact hPer (δ,w) hp t
  · have h (u : ℝ) : extendPeriodicBoozerChart U X (δ,transverseSlice u w) = 0 := by
      have hu : chartBase (δ,transverseSlice u w) ∉ U := by rwa [chartBase_slice]
      exact ite_eq_right hu
    change extendPeriodicBoozerChart U X (δ,transverseSlice (t+period) w) =
      extendPeriodicBoozerChart U X (δ,transverseSlice t w)
    rw [h (t+period),h t]

end GarrenBoozer.Vacuum
