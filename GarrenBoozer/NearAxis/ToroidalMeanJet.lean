import GarrenBoozer.NearAxis.DiskTaylorInjective
import GarrenBoozer.NearAxis.PhysicalPressureMean

namespace GarrenBoozer.NearAxis

open AddCircle Filter MeasureTheory
open scoped Topology

/-- A transverse Taylor polynomial that is already toroidally constant
agrees with the Taylor polynomial of the actual toroidal mean. The
integration acts on the compact angular trace before differentiation. -/
theorem diskTaylor_toroidalMean_eq_of_constant_jet {T : ℝ} [Fact (0 < T)]
    {F : Transverse → C(AddCircle T,ℂ)} {f : ℝ → Transverse → ℝ}
    (n : ℕ) (hF : ContDiffAt ℝ n F 0) (hf : ∀ t, ContDiffAt ℝ n (f t) 0)
    (hEval : ∀ᶠ w : Transverse in 𝓝 0, ∀ t : ℝ, F w (t : AddCircle T) = (f t w : ℂ))
    (hSame : ∀ t, diskTaylor (f t) n = diskTaylor (f 0) n) :
    diskTaylor (fun w => (fourierCoefficientCLM 0 (F w)).re) n = diskTaylor (f 0) n := by
  let L : C(AddCircle T,ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((fourierCoefficientCLM 0).restrictScalars ℝ)
  let E (t : ℝ) : C(AddCircle T,ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ (t : AddCircle T)
  have hDeriv (k : ℕ) (hk : k ≤ n) (t : ℝ) :
      (E t).compContinuousMultilinearMap (iteratedFDeriv ℝ k F 0) =
        Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ k (f 0) 0) := by
    have he : E t ∘ F =ᶠ[𝓝 (0 : Transverse)] Complex.ofRealCLM ∘ f t :=
      hEval.mono (fun _ hw => hw t)
    have h := (he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
    rw [(E t).iteratedFDeriv_comp_left hF (by exact_mod_cast hk),
      Complex.ofRealCLM.iteratedFDeriv_comp_left (hf t) (by exact_mod_cast hk),
      diskTaylor_iteratedFDeriv_eq (hf t) (hf 0) (hSame t) hk] at h
    exact h
  have hMean (k : ℕ) (hk : k ≤ n) :
      iteratedFDeriv ℝ k (fun w => (fourierCoefficientCLM 0 (F w)).re) 0 =
        iteratedFDeriv ℝ k (f 0) 0 := by
    change iteratedFDeriv ℝ k (L ∘ F) 0 = _
    rw [L.iteratedFDeriv_comp_left hF (by exact_mod_cast hk)]
    ext v
    let d := iteratedFDeriv ℝ k F 0 v
    let c := iteratedFDeriv ℝ k (f 0) 0 v
    have he : (d : AddCircle T → ℂ) = fun _ => (c : ℂ) := by
      funext θ
      obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact congrArg (fun u : Transverse [×k]→L[ℝ] ℂ => u v) (hDeriv k hk t)
    change (fourierCoeff (d : AddCircle T → ℂ) 0).re = c
    rw [he, fourierCoeff_const]
    simp
  unfold diskTaylor
  apply Finset.sum_congr rfl
  intro k hk
  rw [hMean k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

end GarrenBoozer.NearAxis
