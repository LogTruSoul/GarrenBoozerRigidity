import GarrenBoozer.Generic.ChartSixExactFrequency
import GarrenBoozer.Generic.CircularCoefficientTargetsWithPitch
import GarrenBoozer.Generic.DiskTermProducts
import GarrenBoozer.Generic.CubicDiskProducts

namespace GarrenBoozer.Generic.ChartSixExactInput

open DiskCoefficientEvaluation NearAxis Matrix FrequencyQuotientCoordinates SixWitness 

noncomputable section

abbrev F := CosineCoordinates
abbrev R := ModeTwoCoordinates
abbrev A := TrivSqZeroExt R R
def x : CircularParameters F := cosineParameters
def y : CircularCompletion F := ⟨⟨![649217/509985, -1107/1619, 0, 0]⟩, ⟨![422613064322814993535376734253329/232868356376861406810131712000000, 1172831119901629075626396781/880076932641199572222720000, -12040917554973447211625/19158137309196181164032, 134657239746093750/4677279616502973917]⟩, ⟨![-781313334603113662000098738274987/815039247319014923835460992000000, -5573540100864418155376165343/3080269264244198502779520000, -129270930653344720090125/67053480582186634074112, -678544514648437500/4677279616502973917]⟩⟩
def curvatureResponse : Fin 3 → F := ![⟨![-26703529747/624731625, 42375/22666, 0, 0]⟩, ⟨![-22734594261123023349997325237/8489992159573072123286052000, 6459612938104791605405907947/23102019481831488770846400, -3107674421469416375625/65481914631041634838, 7207987500000000000/4677279616502973917]⟩, ⟨![52055261522908761480134193539/18192840341942297407041540000, 2590775009227750045851635869/23102019481831488770846400, 745762158602564921250/32740957315520817419, 39867187500000000000/4677279616502973917]⟩]
def torsionResponse : Fin 3 → F := ![⟨![95328179/4079880, 37500/1619, 0, 0]⟩, ⟨![81159587955228543327513109/55444846756395573050031360, -624296293966784294739613/4125360621755622994794, -618312615383598562500/4677279616502973917, 89302500000000000000/4677279616502973917]⟩, ⟨![42689650239104303/3262502479622400, -193338288491/4623728004, -127781250/2621161, 0]⟩]
def qScalar : ℚ →+* F := scalarHom cosineTail
def d : Rˣ := modeTwoUnit
def S : F →+* R := scalarHom modeTwoTail
def E : F →+* A := (TrivSqZeroExt.inlHom R R).comp S
def D : A →+ A := linearCoefficientAngle d.val
def wBase : F := qScalar (2/7)
def wInv : F := qScalar (7/2)
def etaInv : F := qScalar (5/4)
def half : A := E (qScalar (1/2))
def invTwoW : A := E (qScalar (1/2)*wInv)
def invSixW : A := E (qScalar (1/2)*qScalar (1/3)*wInv)
def invSucc : ℕ → A
  | 0 => E 1
  | 1 => E (qScalar (1/2))
  | _ => E (qScalar (1/3))
def P₀ : Targets F := targetsWithPitch x y wBase wInv
def P : Targets A := P₀.map E

def coordinateRecurrence : CircularRecurrenceScalars F :=
  CircularRecurrenceScalars.fromRing x y wBase wInv etaInv (qScalar (1/2)) (qScalar (1/3))

theorem targets_eq_recurrence : P₀ = targetsOfPolynomial coordinateRecurrence.targets := by
  exact (targetsOfPolynomial_circularTargetsWithPitch x y wBase wInv).symm

theorem base_cmul00 (p q : Coefficients F) :
    (p*q).coeff 0 0 = p.coeff 0 0*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 1 ×ˢ Finset.range 1, p.coeff r.1 r.2*q.coeff (0-r.1) (0-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem base_cmul10 (p q : Coefficients F) :
    (p*q).coeff 1 0 = p.coeff 0 0*q.coeff 1 0+p.coeff 1 0*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 2 ×ˢ Finset.range 1, p.coeff r.1 r.2*q.coeff (1-r.1) (0-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem base_cmul20 (p q : Coefficients F) :
    (p*q).coeff 2 0 = p.coeff 0 0*q.coeff 2 0+p.coeff 1 0*q.coeff 1 0+p.coeff 2 0*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 3 ×ˢ Finset.range 1, p.coeff r.1 r.2*q.coeff (2-r.1) (0-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem base_cmul01 (p q : Coefficients F) :
    (p*q).coeff 0 1 = p.coeff 0 0*q.coeff 0 1+p.coeff 0 1*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 1 ×ˢ Finset.range 2, p.coeff r.1 r.2*q.coeff (0-r.1) (1-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem base_cmul02 (p q : Coefficients F) :
    (p*q).coeff 0 2 = p.coeff 0 0*q.coeff 0 2+p.coeff 0 1*q.coeff 0 1+p.coeff 0 2*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 1 ×ˢ Finset.range 3, p.coeff r.1 r.2*q.coeff (0-r.1) (2-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ]

theorem base_cmul11 (p q : Coefficients F) :
    (p*q).coeff 1 1 =
      p.coeff 0 0*q.coeff 1 1+p.coeff 0 1*q.coeff 1 0+p.coeff 1 0*q.coeff 0 1+p.coeff 1 1*q.coeff 0 0 := by
  change (∑ r ∈ Finset.range 2 ×ˢ Finset.range 2, p.coeff r.1 r.2*q.coeff (1-r.1) (1-r.2)) = _
  simp [Finset.sum_product, Finset.sum_range_succ, add_assoc]

theorem base_cadd (p q : Coefficients F) (i j : ℕ) :
    (p+q).coeff i j = p.coeff i j+q.coeff i j := rfl

theorem base_csub (p q : Coefficients F) (i j : ℕ) :
    (p-q).coeff i j = p.coeff i j-q.coeff i j := rfl

theorem base_pow2 (p : Coefficients F) : p^2 = (1*p)*p := rfl

theorem base_pow3 (p : Coefficients F) : p^3 = ((1*p)*p)*p := rfl

theorem base_coeff_nat (n : ℕ) [OfNat F n] (i j : ℕ) :
    (OfNat.ofNat n : Coefficients F).coeff i j = (DiskCoefficientEvaluation.scalar (OfNat.ofNat n : F)).coeff i j := rfl

end

end GarrenBoozer.Generic.ChartSixExactInput
