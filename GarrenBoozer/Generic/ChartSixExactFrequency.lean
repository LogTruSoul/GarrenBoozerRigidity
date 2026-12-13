import GarrenBoozer.Generic.FrequencyQuotientRootEvaluation
import GarrenBoozer.Generic.CharacteristicZeroWitnesses
import GarrenBoozer.Generic.SymmetricWitnessInputs
import GarrenBoozer.Generic.QuotientCoordinateReduction
import Mathlib.Analysis.Complex.Basic

namespace GarrenBoozer.Generic.SixWitness

open Polynomial FrequencyQuotientCoordinates WitnessData

noncomputable section

def cosineTail : Fin 4 → ℚ :=
  fun i => ((chart6WitnessQuartic.getD i.val 0 : ℤ) : ℚ)/(chart6WitnessQuartic.getD 4 0 : ℤ)

abbrev CosineCoordinates := FrequencyQuotientCoordinates cosineTail

instance : Nontrivial CosineCoordinates :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg (fun x : CosineCoordinates => x.coeff 0) h)⟩⟩

def modeTwoTail : Fin 2 → CosineCoordinates := ![4,0]

abbrev ModeTwoCoordinates := FrequencyQuotientCoordinates modeTwoTail

private theorem cosineTail_root (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    (monicModulus cosineTail).eval₂ (algebraMap ℚ ℝ) c = 0 := by
  have h : (monicModulus cosineTail).eval₂ (algebraMap ℚ ℝ) c =
      Pressure.evalInt c chart6WitnessQuartic/(chart6WitnessQuartic.getD 4 0 : ℤ) := by
    norm_num [monicModulus,lowPolynomial,cosineTail,Fin.sum_univ_succ,chart6WitnessQuartic,
      Pressure.evalInt,Pressure.evalCoeffs]
    ring
  rw [h,hc,zero_div]

def cosineEvaluation (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) : CosineCoordinates →+* ℝ :=
  evaluateAtRoot cosineTail (algebraMap ℚ ℝ) c (cosineTail_root c hc)

private theorem modeTwoTail_root (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    (monicModulus modeTwoTail).eval₂ (Complex.ofRealHom.comp (cosineEvaluation c hc)) (2*Complex.I) = 0 := by
  simp [monicModulus,lowPolynomial,modeTwoTail,Fin.sum_univ_two,mul_pow,Complex.I_sq]
  norm_num [map_ofNat]

def modeTwoEvaluation (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) : ModeTwoCoordinates →+* ℂ :=
  evaluateAtRoot modeTwoTail (Complex.ofRealHom.comp (cosineEvaluation c hc)) (2*Complex.I) (modeTwoTail_root c hc)

theorem modeTwoEvaluation_cosine (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    modeTwoEvaluation c hc (scalarHom modeTwoTail (frequencyRoot cosineTail)) = (c : ℂ) := by
  simp [modeTwoEvaluation,cosineEvaluation]

theorem modeTwoEvaluation_frequency (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    modeTwoEvaluation c hc (frequencyRoot modeTwoTail) = 2*Complex.I := by
  simp [modeTwoEvaluation]

private theorem evalInt_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) (p : List ℤ) : f (Pressure.evalInt a p) = Pressure.evalInt (f a) p := by
  simp only [Pressure.evalInt,Pressure.evalCoeffs_map,Int.coe_castRingHom,map_intCast]

private def realScalar : ℚ →+* CosineCoordinates := scalarHom cosineTail

private theorem cosineEvaluation_realScalar (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) (q : ℚ) :
    cosineEvaluation c hc (realScalar q) = (q : ℝ) := by
  simp [cosineEvaluation,realScalar]

def cosineParameters : CircularParameters CosineCoordinates :=
  ⟨realScalar (-1/9),realScalar (881/2800),realScalar (4/5),frequencyRoot cosineTail,
    Pressure.evalInt (frequencyRoot cosineTail) chart6WitnessTNumerator*realScalar ((chart6WitnessTDenominator : ℚ)⁻¹),
    0,0,0,0,0⟩

theorem cosineEvaluation_parameters (c : ℝ) (hc : Pressure.evalInt c chart6WitnessQuartic = 0) :
    cosineParameters.map (cosineEvaluation c hc) =
      coefficients c (Pressure.evalInt c chart6WitnessTNumerator/(chart6WitnessTDenominator : ℝ)) := by
  have h : cosineEvaluation c hc (frequencyRoot cosineTail) = c := by simp [cosineEvaluation]
  simp [cosineParameters,coefficients,CircularParameters.map,cosineEvaluation_realScalar,h,evalInt_map,div_eq_mul_inv]

def modeTwoUnit : ModeTwoCoordinatesˣ :=
  frequencyRootUnitWith modeTwoTail (realScalar (1/4)) (by
    change (4 : CosineCoordinates)*realScalar (1/4) = 1
    rw [← map_ofNat realScalar 4,← map_mul]
    norm_num)


end

end GarrenBoozer.Generic.SixWitness
