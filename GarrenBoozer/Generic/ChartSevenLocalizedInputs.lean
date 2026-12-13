import GarrenBoozer.Foundations.GoodReduction
import GarrenBoozer.Generic.CircularScalarTargets
import GarrenBoozer.Generic.RationalWitnessParameters

namespace GarrenBoozer.Generic

open GoodReductionRing

noncomputable section

/-- Integer denominators used by the rational witness and its
triangular recurrence, recorded before either specialization. -/
def ChartSevenGoodPrime (p : ℕ) : Prop :=
  ∀ b : ℤ, b ∈ ([2,3,4,5,7,9,2800,509985,1038591029113640997750,969351627172731597900] : List ℤ) →
    (b : ZMod p) ≠ 0

theorem chartSevenGoodPrime73 : ChartSevenGoodPrime 73 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem chartSevenGoodPrime113 : ChartSevenGoodPrime 113 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {p : ℕ} [Fact (Nat.Prime p)]

local notation "red" => (Int.castRingHom (ZMod p))
abbrev ChartSevenLocalRing (p : ℕ) [Fact (Nat.Prime p)] := GoodReductionRing (Int.castRingHom (ZMod p))
local notation "L" => ChartSevenLocalRing p

def chartSevenLocalExact : L →+* ℚ :=
  exactValue red (Int.castRingHom ℚ) Int.cast_injective

def chartSevenLocalParameters (hp : ChartSevenGoodPrime p) : CircularParameters L :=
  ⟨fraction red (-1) 9 (hp 9 (by decide)),fraction red 881 2800 (hp 2800 (by decide)),
    fraction red 4 5 (hp 5 (by decide)),3,5,1,2,1,3,2⟩

def chartSevenLocalCompletion (hp : ChartSevenGoodPrime p) : CircularCompletion L :=
  ⟨fraction red (-396898) 509985 (hp 509985 (by decide)),
    fraction red (-4290008416620495351409) 1038591029113640997750
      (hp 1038591029113640997750 (by decide)),
    fraction red (-13711858586433008371631) 969351627172731597900
      (hp 969351627172731597900 (by decide))⟩

@[simp] theorem chartSevenLocalParameters_exact (hp : ChartSevenGoodPrime p) :
    (chartSevenLocalParameters hp).map chartSevenLocalExact = chartSevenParameters ℚ := by
  simp [CircularParameters.map,chartSevenLocalParameters,chartSevenLocalExact,chartSevenParameters,map_ofNat]

@[simp] theorem chartSevenLocalParameters_residue (hp : ChartSevenGoodPrime p) :
    (chartSevenLocalParameters hp).map (residue red) = chartSevenParameters (ZMod p) := by
  simp [CircularParameters.map,chartSevenLocalParameters,chartSevenParameters,map_ofNat]

@[simp] theorem chartSevenLocalCompletion_exact (hp : ChartSevenGoodPrime p) :
    (chartSevenLocalCompletion hp).map chartSevenLocalExact = chartSevenCompletionCandidate ℚ := by
  simp [CircularCompletion.map,chartSevenLocalCompletion,chartSevenLocalExact,chartSevenCompletionCandidate]

@[simp] theorem chartSevenLocalCompletion_residue (hp : ChartSevenGoodPrime p) :
    (chartSevenLocalCompletion hp).map (residue red) = chartSevenCompletionCandidate (ZMod p) := by
  simp [CircularCompletion.map,chartSevenLocalCompletion,chartSevenCompletionCandidate]

def chartSevenLocalScalars (hp : ChartSevenGoodPrime p) : CircularRecurrenceScalars L :=
  CircularRecurrenceScalars.fromRing (chartSevenLocalParameters hp) (chartSevenLocalCompletion hp)
    (fraction red 2 7 (hp 7 (by decide))) (fraction red 7 2 (hp 2 (by decide)))
    (fraction red 5 4 (hp 4 (by decide))) (fraction red 1 2 (hp 2 (by decide)))
    (fraction red 1 3 (hp 3 (by decide)))

variable {S : Type*} [CommRing S]

theorem chartSevenLocalScalars_exact (hp : ChartSevenGoodPrime p) (ι : ℚ →+* S)
    (D : S → S) (angle : NearAxis.DiskPolynomial S → NearAxis.DiskPolynomial S)
    (κ τ κInv σ : S) :
    ((chartSevenLocalScalars hp).map (ι.comp chartSevenLocalExact)).rows D angle κ τ κInv σ =
      circularCompatibilityRows (chartSevenParameters ℚ) (chartSevenCompletionCandidate ℚ)
        ι D angle κ τ κInv σ := by
  simp only [chartSevenLocalScalars]
  rw [CircularRecurrenceScalars.fromRing_specializes,chartSevenLocalParameters_exact,
    chartSevenLocalCompletion_exact]
  · rw [chartSevenLocalParameters_exact,chartSevenParameters_pitch]
    simp [chartSevenLocalExact]
  · norm_num [chartSevenLocalExact]
  · norm_num [chartSevenLocalExact,chartSevenLocalParameters]
  · simp [chartSevenLocalExact]
  · simp [chartSevenLocalExact]

theorem chartSevenLocalScalars_residue (hp : ChartSevenGoodPrime p)
    (hPitch : (chartSevenParameters (ZMod p)).w = 2/7) (ι : ZMod p →+* S)
    (D : S → S) (angle : NearAxis.DiskPolynomial S → NearAxis.DiskPolynomial S)
    (κ τ κInv σ : S) :
    ((chartSevenLocalScalars hp).map (ι.comp (residue red))).rows D angle κ τ κInv σ =
      circularCompatibilityRows (chartSevenParameters (ZMod p)) (chartSevenCompletionCandidate (ZMod p))
        ι D angle κ τ κInv σ := by
  simp only [chartSevenLocalScalars]
  rw [CircularRecurrenceScalars.fromRing_specializes,chartSevenLocalParameters_residue,
    chartSevenLocalCompletion_residue]
  · simp [hPitch]
  · simp [div_eq_mul_inv,mul_comm]
  · simp [chartSevenLocalParameters,div_eq_mul_inv,mul_comm]
  · simp
  · simp

end

end GarrenBoozer.Generic
