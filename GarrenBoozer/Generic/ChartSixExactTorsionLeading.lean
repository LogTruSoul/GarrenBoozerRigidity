import GarrenBoozer.Generic.ChartSixExactPhaseSupport
import GarrenBoozer.Generic.ChartSixExactTargetBatch12

namespace GarrenBoozer.Generic.ChartSixExactTorsion

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

def k : F := 0
def t : F := 1
def κ : A := ⟨1, S k⟩
def τ : A := ⟨0, S t⟩
def ν : A := ⟨1, S (-k)⟩
def tilt : F := -(2*wBase*(1-x.eta^4)*k+2*x.eta^2*t)
def σ : A := ⟨0, S tilt*d⁻¹.val⟩
def a : A := E x.eta*ν
def c : A := κ*E etaInv
def b : A := σ*c
def q₁ : Shape A := DiskCoefficientEvaluation.leading a b c (D a) (D b) (D c)

set_option maxRecDepth 8192 in
theorem tilt_checked : S tilt*d⁻¹.val = ⟨![⟨![0, 0, 0, 0]⟩, ⟨![8/25, 0, 0, 0]⟩]⟩ := by
  apply FrequencyQuotientCoordinates.ext
  funext i
  fin_cases i <;> apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

theorem sigma_checked : σ = ⟨0, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![8/25, 0, 0, 0]⟩]⟩⟩ := by
  exact TrivSqZeroExt.ext rfl tilt_checked

set_option maxRecDepth 8192 in
theorem leading_nu_checked : ν = ⟨S ⟨![1, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  apply TrivSqZeroExt.ext <;> apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 8192 in
theorem leading_a_checked : a = ⟨S ⟨![4/5, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  rw [a, leading_nu_checked]
  apply TrivSqZeroExt.ext <;> apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 8192 in
theorem leading_b_checked : b = ⟨S ⟨![0, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![2/5, 0, 0, 0]⟩]⟩⟩ := by
  rw [b, sigma_checked]
  apply TrivSqZeroExt.ext <;> apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 8192 in
theorem leading_c_checked : c = ⟨S ⟨![5/4, 0, 0, 0]⟩, ⟨![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]⟩⟩ := by
  apply TrivSqZeroExt.ext <;> apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

end

end GarrenBoozer.Generic.ChartSixExactTorsion
