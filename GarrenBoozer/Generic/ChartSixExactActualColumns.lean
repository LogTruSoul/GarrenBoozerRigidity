import GarrenBoozer.Generic.ChartSixExactKernelTransport
import GarrenBoozer.Generic.ChartSixExactTorsionResult
import GarrenBoozer.Generic.ChartSixPhysicalWitness73
import GarrenBoozer.Generic.ChartSixRootIsolation

namespace GarrenBoozer.Generic.SixWitness

open ChartSixExactInput WitnessData Set

/-- Both real embeddings of the six-dimensional elimination witness
give an actual first-order mode-two kernel. -/
theorem modeTwo_actualKernel (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    let X := coefficients c (modeTwoParameter c)
    ∃ k τ : ℂ, (k ≠ 0 ∨ τ ≠ 0) ∧ CircularFirstModeRows X (solveCircularCompletion X) 2 (by decide) k τ :=
  modeTwo_kernel_of_checked_torsion c hc fun j => ChartSixExactTorsion.exactColumn j

/-- Every real embedding gives a genuine first-order resonance inside the uniform rigidity set. -/
theorem modeTwo_actual_resonant_member (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    let X := coefficients c (modeTwoParameter c)
    realPoint X.coordinates ∈ circularRigidityOpen ∧
      (∃ k τ : ℂ, (k ≠ 0 ∨ τ ≠ 0) ∧ CircularFirstModeRows X (solveCircularCompletion X) 2 (by decide) k τ) :=
  ⟨(circularRigidityOpen_mem _).2 ⟨.six, chartSix_real_valid c hc⟩,
    modeTwo_actualKernel c hc⟩

/-- The same witness parameters also lie in the reflection-symmetric open set. -/
theorem modeTwo_actual_symmetric_member (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    let X := coefficients c (modeTwoParameter c)
    realPoint (fun i : Fin 7 => X.coordinates (Fin.castLE (by decide) i)) ∈
      circularSymmetricRigidityOpen := by
  intro X
  have hSymmetric : X.reflectionSymmetric := ⟨rfl, rfl, rfl⟩
  exact (circularSymmetricRigidityOpen_mem X hSymmetric).2 (modeTwo_actual_resonant_member c hc).1

/-- The two isolated real roots in the manuscript both give actual resonant members. -/
theorem modeTwo_actual_resonant_members_in_manuscript_intervals :
    ∃ a ∈ Ioo (-138/67 : ℝ) (-35/17), ∃ b ∈ Ioo (-73/41 : ℝ) (-89/50),
      ∀ c : ℝ, c = a ∨ c = b →
        let X := coefficients c (modeTwoParameter c)
        realPoint X.coordinates ∈ circularRigidityOpen ∧
          (∃ k τ : ℂ, (k ≠ 0 ∨ τ ≠ 0) ∧
            CircularFirstModeRows X (solveCircularCompletion X) 2 (by decide) k τ) := by
  obtain ⟨a, ha, b, hb, hroots, _⟩ := chartSix_quartic_two_isolated_simple_roots
  exact ⟨a, ha, b, hb, fun c hc => modeTwo_actual_resonant_member c ((hroots c).2 hc)⟩

end GarrenBoozer.Generic.SixWitness
#print axioms GarrenBoozer.Generic.SixWitness.modeTwo_actualKernel 
#print axioms GarrenBoozer.Generic.SixWitness.modeTwo_actual_resonant_member 
#print axioms GarrenBoozer.Generic.SixWitness.modeTwo_actual_symmetric_member 
#print axioms GarrenBoozer.Generic.SixWitness.modeTwo_actual_resonant_members_in_manuscript_intervals
