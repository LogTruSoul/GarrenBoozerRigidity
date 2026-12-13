import GarrenBoozer.Generic.WitnessQuarticIrreducible
import GarrenBoozer.Generic.QuotientCoordinateReduction

namespace GarrenBoozer.Generic

open Polynomial

noncomputable section

private def rationalQuartic (cs : List ℤ) : ℚ[X] :=
  (normalizedWitnessQuartic cs).map (Int.castRingHom ℚ)

abbrev WitnessIntegers (cs : List ℤ) := AdjoinRoot (normalizedWitnessQuartic cs)

private def rationalWitnessInclusion (cs : List ℤ) :
    WitnessIntegers cs →+* AdjoinRoot (rationalQuartic cs) :=
  AdjoinRoot.lift ((AdjoinRoot.of (rationalQuartic cs)).comp (Int.castRingHom ℚ))
    (AdjoinRoot.root (rationalQuartic cs)) (by
      rw [← Polynomial.eval₂_map]
      exact AdjoinRoot.eval₂_root _)

private theorem rationalWitnessInclusion_injective (cs : List ℤ) (hl : cs.getD 4 0 ≠ 0) :
    Function.Injective (rationalWitnessInclusion cs) := by
  let P := normalizedWitnessQuartic cs
  let f := Int.castRingHom ℚ
  have hm : P.Monic := normalizedWitnessQuartic_monic cs hl
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective (g := P) x
  have hMap : rationalWitnessInclusion cs (AdjoinRoot.mk P g) =
      AdjoinRoot.mk (rationalQuartic cs) (g.map f) := by
    rw [rationalWitnessInclusion,AdjoinRoot.lift_mk,← Polynomial.eval₂_map,
      ← AdjoinRoot.algebraMap_eq,← Polynomial.aeval_def,AdjoinRoot.aeval_eq]
  have hz : AdjoinRoot.mk (P.map f) (g.map f) = 0 := hMap.symm.trans hx
  have hmod := (modByMonic_eq_zero_iff_dvd (hm.map f)).2 (AdjoinRoot.mk_eq_zero.mp hz)
  rw [← map_modByMonic f hm] at hmod
  exact AdjoinRoot.mk_eq_zero.mpr ((modByMonic_eq_zero_iff_dvd hm).mp
    (Polynomial.map_injective f Int.cast_injective (hmod.trans (Polynomial.map_zero f).symm)))

/-- A residue map from the monic integral quotient at the root lc*c.
The original parameter c is recovered by dividing by the leading coefficient. -/
def witnessResidue {F : Type*} [Field F] (cs : List ℤ) (c : F)
    (hc : (witnessQuartic cs).eval₂ (Int.castRingHom F) c = 0) (hl : cs.getD 4 0 ≠ 0) :
    WitnessIntegers cs →+* F :=
  AdjoinRoot.lift (Int.castRingHom F) _ (normalizedWitnessQuartic_root cs c hc hl)

@[simp] theorem witnessResidue_root {F : Type*} [Field F] (cs : List ℤ) (c : F)
    (hc : (witnessQuartic cs).eval₂ (Int.castRingHom F) c = 0) (hl : cs.getD 4 0 ≠ 0) :
    witnessResidue cs c hc hl (AdjoinRoot.root (normalizedWitnessQuartic cs)) = ↑(cs.getD 4 0)*c :=
  by simp [witnessResidue]

def witnessExact {K : Type*} [Field K] [CharZero K] (cs : List ℤ) (c : K)
    (hc : (witnessQuartic cs).eval₂ (Int.castRingHom K) c = 0) (hl : cs.getD 4 0 ≠ 0) :
    WitnessIntegers cs →+* K :=
  witnessResidue cs c hc hl

/-- Every characteristic-zero embedding of an irreducible witness quartic
uses the same integral coefficient ring as its good-prime residue. -/
theorem witnessExact_injective {K : Type*} [Field K] [CharZero K] (cs : List ℤ) (c : K)
    (hc : (witnessQuartic cs).eval₂ (Int.castRingHom K) c = 0) (hl : cs.getD 4 0 ≠ 0)
    (hi : Irreducible ((normalizedWitnessQuartic cs).map (Int.castRingHom ℚ))) :
    Function.Injective (witnessExact cs c hc hl) := by
  let ι := rationalWitnessInclusion cs
  have hRoot : (rationalQuartic cs).eval₂ (algebraMap ℚ K) (↑(cs.getD 4 0)*c) = 0 := by
    rw [rationalQuartic,Polynomial.eval₂_map,
      RingHom.eq_intCast' ((algebraMap ℚ K).comp (Int.castRingHom ℚ))]
    exact normalizedWitnessQuartic_root cs c hc hl
  let g := AdjoinRoot.lift (algebraMap ℚ K) (↑(cs.getD 4 0)*c) hRoot
  let hi' : Fact (Irreducible (rationalQuartic cs)) := ⟨hi⟩
  have hg : Function.Injective g := g.injective
  have he : g.comp ι = witnessExact cs c hc hl := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro z
      simp [ι,rationalWitnessInclusion,g,witnessExact,witnessResidue]
    · change g (ι (AdjoinRoot.root (normalizedWitnessQuartic cs))) = _
      have hr : ι (AdjoinRoot.root (normalizedWitnessQuartic cs)) =
        AdjoinRoot.root (rationalQuartic cs) :=
        by simp [ι,rationalWitnessInclusion]
      rw [hr]
      simp [g,witnessExact,witnessResidue]
  rw [← he]
  exact hg.comp (rationalWitnessInclusion_injective cs hl)

namespace WitnessIntegers

variable {F : Type*} [Field F] {cs : List ℤ} {c : F}
  (hc : (witnessQuartic cs).eval₂ (Int.castRingHom F) c = 0) (hl : cs.getD 4 0 ≠ 0)

local notation "red" => witnessResidue cs c hc hl
local notation "L" => GoodReductionRing red

def cosine (h : (↑(cs.getD 4 0) : F) ≠ 0) : L :=
  GoodReductionRing.fraction red (AdjoinRoot.root _) (↑(cs.getD 4 0))
    (by rw [map_intCast]; exact h)

@[simp] theorem residue_cosine (h : (↑(cs.getD 4 0) : F) ≠ 0) :
    GoodReductionRing.residue red (cosine hc hl h) = c := by
  simp only [cosine,GoodReductionRing.residue_fraction,witnessResidue_root,map_intCast]
  rw [mul_comm, mul_div_cancel_right₀ _ h]

@[simp] theorem exact_cosine {K : Type*} [Field K] [CharZero K] (k : K)
    (hk : (witnessQuartic cs).eval₂ (Int.castRingHom K) k = 0)
    (hi : Irreducible ((normalizedWitnessQuartic cs).map (Int.castRingHom ℚ)))
    (h : (↑(cs.getD 4 0) : F) ≠ 0) :
    GoodReductionRing.exactValue red (witnessExact cs k hk hl)
      (witnessExact_injective cs k hk hl hi) (cosine hc hl h) = k := by
  have hLead : (↑(cs.getD 4 0) : K) ≠ 0 := Int.cast_ne_zero.mpr hl
  simp only [cosine,GoodReductionRing.exactValue_fraction,witnessExact,witnessResidue_root,map_intCast]
  rw [mul_comm,mul_div_cancel_right₀ _ hLead]

private theorem evalInt_map {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (v : S) (p : List ℤ) :
    f (Pressure.evalInt v p) = Pressure.evalInt (f v) p := by
  simp only [Pressure.evalInt,Pressure.evalCoeffs_map,Int.coe_castRingHom,map_intCast]

/-- Evaluate the affine-elimination polynomial for t in the same local
ring as c, so exact and finite-field evaluations use the same coefficients. -/
def solvedParameter (h : (↑(cs.getD 4 0) : F) ≠ 0) (p : List ℤ) (b : ℤ)
    (hb : (b : F) ≠ 0) : L :=
  Pressure.evalInt (cosine hc hl h) p*GoodReductionRing.fraction red 1 (b : WitnessIntegers cs)
    (by rw [map_intCast]; exact hb)

theorem residue_solvedParameter (h : (↑(cs.getD 4 0) : F) ≠ 0)
    (p : List ℤ) (b : ℤ) (hb : (b : F) ≠ 0) :
    GoodReductionRing.residue red (solvedParameter hc hl h p b hb) =
      Pressure.evalInt c p/(b : F) := by
  simp [solvedParameter,evalInt_map,div_eq_mul_inv]

theorem exact_solvedParameter {K : Type*} [Field K] [CharZero K] (k : K)
    (hk : (witnessQuartic cs).eval₂ (Int.castRingHom K) k = 0)
    (hi : Irreducible ((normalizedWitnessQuartic cs).map (Int.castRingHom ℚ)))
    (h : (↑(cs.getD 4 0) : F) ≠ 0) (p : List ℤ) (b : ℤ) (hb : (b : F) ≠ 0) :
    GoodReductionRing.exactValue red (witnessExact cs k hk hl)
      (witnessExact_injective cs k hk hl hi) (solvedParameter hc hl h p b hb) =
      Pressure.evalInt k p/(b : K) := by
  simp only [solvedParameter,map_mul,evalInt_map,GoodReductionRing.exactValue_fraction,
    map_intCast,map_one,exact_cosine hc hl k hk hi h,div_eq_mul_inv,one_mul]

end WitnessIntegers

end

end GarrenBoozer.Generic
