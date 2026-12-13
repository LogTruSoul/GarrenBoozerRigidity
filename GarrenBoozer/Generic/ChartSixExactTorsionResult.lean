import GarrenBoozer.Generic.ChartSixExactTorsionCurlTwo

namespace GarrenBoozer.Generic.ChartSixExactTorsion

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness ChartSixExactInput

noncomputable section

private def h₃ : A := F₃.coeff 1 1*(a*invSixW)

theorem exactColumnJetRows (j : Fin 3) :
    rowsWithConstants P (E x.eta) (E etaInv) (E wBase) invTwoW invSixW half invSucc D κ τ ν σ j =
      ![F₂.coeff 1 0+2*(c*D h₂+b₀*h₂), F₃.coeff 2 0+3*(c*D h₃+b₀*h₃), F₃.coeff 0 2] j := by
  have ha : E x.eta*ν = a := rfl
  have hc : κ*E etaInv = c := rfl
  have hb : σ*c = b := rfl
  have h₁ : DiskCoefficientEvaluation.leading a b c (D a) (D b) (D c) = q₁ := rfl
  have hF₂ : cache 1 (q₂.curlRow 2 1 κ τ P.pitch P.covU P.covV) = F₂ := rfl
  have hh₂ : F₂.coeff 0 1*(a*invTwoW) = h₂ := rfl
  have hF₃ : cache 2 (q₃.curlRow 3 1 κ τ P.pitch P.covU P.covV) = F₃ := rfl
  have hh₃ : F₃.coeff 1 1*(a*invSixW) = h₃ := rfl
  have hb₀ : 2*b*E wBase-D c = b₀ := rfl
  simp only [rowsWithConstants, ha, hc, hb, h₁, q₂_eq, hF₂, hh₂, q₂Plus_eq, q₃_eq, hF₃, hh₃, hb₀]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem exactColumnTrace (j : Fin 3) :
    rowsWithConstants P (E x.eta) (E etaInv) (E wBase) invTwoW invSixW half invSucc D κ τ ν σ j =
      ⟨0, S (torsionResponse j)⟩ := by
  rw [exactColumnJetRows]
  fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, F₂10_checked,
      h₂_checked, F₃20_checked, F₃11_checked, F₃02_checked, h₃, b₀, leading_a_checked,
      leading_b_checked, leading_c_checked, torsionResponse] <;>
    apply TrivSqZeroExt.ext <;>
    simp (config := {failIfUnchanged := false}) only [κ, τ, k, t, map_zero, map_one, exactFstE, exactSndE, exactFstD, exactSndD,
      TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      op_smul_eq_smul, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero,
      sub_self, sub_zero, exactScalars_mul] <;>
    apply FrequencyQuotientCoordinates.ext <;> funext i <;> fin_cases i <;>
    simp (config := {failIfUnchanged := false}) only [exactMode_mul_zero, exactMode_mul_one, exactMode_add, exactMode_sub, exactMode_neg,
      exactMode_scalar_zero, exactMode_scalar_one, exactMode_root_zero, exactMode_root_one,
      FrequencyQuotientCoordinates.coeff, Matrix.cons_val_zero, Matrix.cons_val_one, exactBaseScalar_mul,
      exactBaseMul_scalar, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero, sub_self, sub_zero] <;>
    apply FrequencyQuotientCoordinates.ext <;> funext l <;> fin_cases l <;> decide +kernel

theorem exactColumn (j : Fin 3) : coordinateRecurrence.firstAtUnit S d k t j = S (torsionResponse j) := by
  have hInv : (coordinateRecurrence.map E).invSucc = invSucc := by
    funext n
    cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  have h : firstWithTargets coordinateRecurrence P₀ S d k t j = S (torsionResponse j) := by
    change (rowsWithConstants P (E x.eta) (E etaInv) (E wBase) invTwoW invSixW half
      (coordinateRecurrence.map E).invSucc D κ τ ν σ j).snd = _
    rw [hInv]
    exact congrArg TrivSqZeroExt.snd (exactColumnTrace j)
  exact (firstWithTargets_eq_firstAtUnit coordinateRecurrence P₀ targets_eq_recurrence S d k t j).symm.trans h

end

end GarrenBoozer.Generic.ChartSixExactTorsion
#print axioms GarrenBoozer.Generic.ChartSixExactTorsion.exactColumn
