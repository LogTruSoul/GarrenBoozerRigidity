import GarrenBoozer.Generic.CircularCompletionAffineReduction
import GarrenBoozer.Generic.ChartSevenLocalizedInputs
import GarrenBoozer.Generic.SymmetricWitnessInputs

namespace GarrenBoozer.Generic.SixWitness

open GoodReductionRing

noncomputable section

variable {p : ℕ} [Fact (Nat.Prime p)]

local notation "red" => Int.castRingHom (ZMod p)
local notation "L" => ChartSevenLocalRing p

private def sliceLift (hp : ChartSevenGoodPrime p) (c t : ℤ) : CircularParameters L :=
  { chartSevenLocalParameters hp with
    cosineTwo := c
    cubicUVV := t
    currentFour := 0
    pressureFour := 0
    sineTwo := 0
    cubicUUV := 0
    cubicVVV := 0 }

private theorem sliceLift_exact (hp : ChartSevenGoodPrime p) (c t : ℤ) :
    (sliceLift hp c t).map chartSevenLocalExact = coefficients (c : ℚ) t := by
  simp [CircularParameters.map,sliceLift,chartSevenLocalParameters,chartSevenLocalExact,coefficients]

private theorem sliceLift_residue (hp : ChartSevenGoodPrime p) (c t : ℤ) :
    (sliceLift hp c t).map (residue red) = coefficients (c : ZMod p) t := by
  simp [CircularParameters.map,sliceLift,chartSevenLocalParameters,coefficients]

private theorem completion_of_residue_rows (hp : ChartSevenGoodPrime p) (c t μ b s : ℤ)
    (hw : (chartSevenParameters (ZMod p)).w = 2/7)
    (ha : (chartSevenParameters (ZMod p)).alpha ≠ 0)
    (hd : (chartSevenParameters (ZMod p)).gamma.det ≠ 0)
    (hz : circularConstantRows (coefficients (c : ZMod p) t) ⟨μ,b,s⟩ = 0) :
    solveCircularCompletion (coefficients (c : ZMod p) t) = ⟨μ,b,s⟩ := by
  let e : L →+* ℚ := chartSevenLocalExact (p := p)
  let f : L →+* ZMod p := residue red
  let x : CircularParameters L := sliceLift hp c t
  let y : CircularCompletion L := ⟨μ,b,s⟩
  let w : L := fraction red 2 7 (hp 7 (by decide))
  let wInv : L := fraction red 7 2 (hp 2 (by decide))
  let etaInv : L := fraction red 5 4 (hp 4 (by decide))
  let half : L := fraction red 1 2 (hp 2 (by decide))
  let third : L := fraction red 1 3 (hp 3 (by decide))
  have he : Function.Injective e := exactValue_injective red (Int.castRingHom ℚ) Int.cast_injective
  have hxE : x.map e = coefficients (c : ℚ) t := sliceLift_exact hp c t
  have hxR : x.map f = coefficients (c : ZMod p) t := sliceLift_residue hp c t
  have hyR : y.map f = (⟨μ,b,s⟩ : CircularCompletion (ZMod p)) := by
    simp [y,f,CircularCompletion.map]
  have hPitchE : (coefficients (c : ℚ) t).w = 2/7 := chartSevenParameters_pitch
  have hPitchR : (coefficients (c : ZMod p) t).w = 2/7 := hw
  have hEtaE : e x.eta = (4 : ℚ)/5 := congrArg CircularParameters.eta hxE
  have hEtaR : f x.eta = (4 : ZMod p)/5 := congrArg CircularParameters.eta hxR
  have hwE : e w = (x.map e).w := by
    rw [hxE,hPitchE]
    simp [w,e,chartSevenLocalExact]
  have hwR : f w = (x.map f).w := by
    rw [hxR,hPitchR]
    simp [w,f]
  have hWE : e wInv = (e w)⁻¹ := by norm_num [wInv,w,e,chartSevenLocalExact]
  have hWR : f wInv = (f w)⁻¹ := by simp [wInv,w,f,div_eq_mul_inv,mul_comm]
  have heE : e etaInv = (e x.eta)⁻¹ := by
    rw [hEtaE]
    norm_num [etaInv,e,chartSevenLocalExact]
  have heR : f etaInv = (f x.eta)⁻¹ := by
    rw [hEtaR]
    simp [etaInv,f,div_eq_mul_inv,mul_comm]
  have hhE : e half = (2 : ℚ)⁻¹ := by simp [half,e,chartSevenLocalExact]
  have htE : e third = (3 : ℚ)⁻¹ := by simp [third,e,chartSevenLocalExact]
  have hhR : f half = (2 : ZMod p)⁻¹ := by simp [half,f]
  have htR : f third = (3 : ZMod p)⁻¹ := by simp [third,f]
  have hReg : (x.map e).Regular := by rw [hxE]; exact chartSevenParameters_regular
  have hAlpha : (x.map f).alpha ≠ 0 := by rw [hxR]; exact ha
  have hDet : (x.map f).gamma.det ≠ 0 := by rw [hxR]; exact hd
  have hRows : circularConstantRows (x.map f) (y.map f) = 0 := by rw [hxR,hyR]; exact hz
  have hCompletion : y.map f = solveCircularCompletion (x.map f) :=
    circularCompletion_of_lifted_zero_rows x y e f he w wInv etaInv half third
      hwE hWE heE hhE htE hwR hWR heR hhR htR hReg hAlpha hDet hRows
  rw [hxR,hyR] at hCompletion
  exact hCompletion.symm

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩
private instance : Fact (Nat.Prime 113) := ⟨by decide⟩

theorem completion73_of_staticRows
    (hz : circularConstantRows (coefficients (8 : ZMod 73) 26) ⟨64,14,42⟩ = 0) :
    solveCircularCompletion (coefficients (8 : ZMod 73) 26) = ⟨64,14,42⟩ := by
  have h := chartSevenParameters_good73.2
  exact completion_of_residue_rows chartSevenGoodPrime73 8 26 64 14 42
    h.1 h.2.1 h.2.2.1 hz

theorem completion113_of_staticRows
    (hz : circularConstantRows (coefficients (42 : ZMod 113) 60) ⟨22,74,112⟩ = 0) :
    solveCircularCompletion (coefficients (42 : ZMod 113) 60) = ⟨22,74,112⟩ := by
  have h := chartSevenParameters_good113.2
  exact completion_of_residue_rows chartSevenGoodPrime113 42 60 22 74 112
    h.1 h.2.1 h.2.2.1 hz

end

end GarrenBoozer.Generic.SixWitness
