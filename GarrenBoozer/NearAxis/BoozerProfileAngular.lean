import GarrenBoozer.NearAxis.PhysicalBeta
import GarrenBoozer.NearAxis.BoozerProfileAssembly

namespace GarrenBoozer.NearAxis

open Geometry Filter Set
open scoped Topology

theorem diskTaylor_congr_nearAxis {f g : Transverse → ℝ} (n : ℕ)
    (h : f =ᶠ[𝓝 0] g) : diskTaylor f n = diskTaylor g n := by
  unfold diskTaylor
  apply Finset.sum_congr rfl
  intro k _
  rw [(h.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]

/-- Exact QA and the derived nonresonant radial covector equations make
all retained geometric target polynomials independent of the toroidal
angle. This statement concerns the actual scalar Taylor data. -/
theorem boozerGeometricTargetsTaylor_toroidally_constant
    {B chart : Vec3 ℝ → Vec3 ℝ} {p b β : Vec3 ℝ → ℝ}
    {ι I G P : ℝ → ℝ} {B₀ N : ℝ} {strength : Transverse → ℝ} {s : Set Transverse}
    (a : ℝ) (hB₀ : 0 < B₀) (ha : 0 < a) (hs : IsOpen s) (h0 : (0 : Transverse) ∈ s)
    (hι : ContDiffOn ℝ 1 ι (Icc 0 (B₀*a/2)))
    (hw : ∀ j : ℤ, (j : ℝ) ≠ ι 0-N) (h₂w : ∀ j : ℤ, (j : ℝ) ≠ 2*(ι 0-N))
    (hβ : ∀ u ∈ s, ∀ t, ContDiffAt ℝ 2 β (transverseSlice t u))
    (hPer : ∀ u ∈ s, Function.Periodic (fun t => β (transverseSlice t u)) (2*Real.pi))
    (hStrength : ∀ u ∈ s, ∀ t : ℝ, b (transverseSlice t u) = strength u)
    (hTube : ∀ u ∈ s, u ≠ 0 → ∀ t : ℝ,
      ∃ χ ρ, BoozerEquilibriumAt B chart p b β χ ρ ι I G P (transverseSlice t u) B₀ N)
    (t₁ t₂ : ℝ) :
    boozerGeometricTargetsTaylor ι I G β b B₀ t₁ a =
      boozerGeometricTargetsTaylor ι I G β b B₀ t₂ a := by
  have hn : ∀ᶠ u in 𝓝 (0 : Transverse), u ∈ s := hs.mem_nhds h0
  have hb : b ∘ transverseSlice t₁ =ᶠ[𝓝 0] b ∘ transverseSlice t₂ :=
    hn.mono (fun u hu => (hStrength u hu t₁).trans (hStrength u hu t₂).symm)
  let wq := fun q : ℝ => ι (B₀*q/2)-N
  let ω₂ := iteratedDerivWithin 1 wq (Icc 0 a) 0
  have hPitch := boozerPitchTaylor_peano B₀ N a hB₀ ha hι
  have hPitchForm : boozerPitchTaylor ι B₀ N a =
      MvPolynomial.C (ι 0 - N) + MvPolynomial.C ω₂*radiusSquaredPolynomial := by
    simp [boozerPitchTaylor, ω₂, wq]
  rw [hPitchForm] at hPitch
  have hBeta := betaDiskTaylor_toroidally_constant_of_mhd (ι 0-N) ω₂ hs h0 hw h₂w hβ hPer hPitch
    (fun u hu hu' t => ⟨hStrength u hu t, hTube u hu hu' t⟩) t₁ t₂
  unfold boozerGeometricTargetsTaylor
  rw [diskTaylor_congr_nearAxis 3 hb, hBeta]

end GarrenBoozer.NearAxis
