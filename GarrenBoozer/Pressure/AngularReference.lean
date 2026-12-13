import GarrenBoozer.Pressure.AngularMixedRigidity
import GarrenBoozer.NearAxis.UniformAmplitude

namespace GarrenBoozer.Pressure

open NearAxis MvPolynomial Filter
open scoped Topology

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable section

variable {δ : ℝ}

local notation "Angle" => AddCircle (2*Real.pi)
local notation "U" => uniformTraceFunctions (X := Angle) δ

/-- A physical profile constant on each angular circle has
toroidally constant amplitudes, with its original reference value. -/
theorem circularReferenceProfile_of_uniform_trace (P : DiskPolynomial U)
    (P₀ : DiskPolynomial (AmplitudeTwo ℂ))
    (h : ∀ᶠ t in 𝓝 δ, ∀ θ : Angle,
      MvPolynomial.map (parameterTraceEvaluation δ t θ) P =
        MvPolynomial.map (parameterTraceEvaluation δ t 0) P)
    (h₀ : MvPolynomial.map (AmplitudeTwo.scalar.comp (parameterTraceEvaluation δ δ (0 : Angle))) P = P₀) :
    CircularReferenceProfile (MvPolynomial.map (uniformParameterAmplitudeHom δ) P) P₀ := by
  constructor
  · intro j
    rw [coeff_map]
    have hj : ∀ᶠ t in 𝓝 δ, ∀ θ : Angle, (P.coeff j).val t θ = (P.coeff j).val t 0 := by
      filter_upwards [h] with t ht θ
      have he := congrArg (fun p : DiskPolynomial ℂ => p.coeff j) (ht θ)
      change parameterTraceEvaluation δ t θ (P.coeff j) = parameterTraceEvaluation δ t 0 (P.coeff j)
      simpa only [coeff_map] using he
    constructor <;> intro θ
    · exact congrArg AmplitudeTwo.linear (uniformParameterAmplitudeHom_angleIndependent _ 0 hj θ)
    · exact congrArg AmplitudeTwo.quadratic (uniformParameterAmplitudeHom_angleIndependent _ 0 hj θ)
  · rw [MvPolynomial.map_map]
    exact h₀

private def constantAngularValue : ℂ →+* C(Angle,ℂ) where
  toFun := ContinuousMap.const Angle
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def referenceLift : ℂ →+* AngularAmplitude (2*Real.pi) :=
  AmplitudeTwo.scalar.comp constantAngularValue

private theorem referenceValue_lift :
    (angularReferenceValue (T := 2*Real.pi)).comp referenceLift = RingHom.id ℂ := by
  ext z
  rfl

/-- Choose a new polynomial representative of the constant parameter
order by replacing its angularly constant reference component. -/
def replaceAngularReference (P : DiskPolynomial (AngularAmplitude (2*Real.pi)))
    (P₀ : DiskPolynomial ℂ) : DiskPolynomial (AngularAmplitude (2*Real.pi)) :=
  P-MvPolynomial.map (referenceLift.comp angularReferenceValue) P+MvPolynomial.map referenceLift P₀

theorem replaceAngularReference_jetEq {n : ℕ} {P : DiskPolynomial (AngularAmplitude (2*Real.pi))}
    {P₀ : DiskPolynomial ℂ} (h : JetEq n (MvPolynomial.map angularReferenceValue P) P₀) :
    JetEq n (replaceAngularReference P P₀) P := by
  intro j hj
  have he := (h.map referenceLift) j hj
  rw [MvPolynomial.map_map] at he
  simp only [replaceAngularReference,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_sub]
  rw [he,sub_add_cancel]

/-- Replacing the reference preserves a toroidally constant
background at every coefficient. -/
theorem replaceAngularReference_background
    {P : DiskPolynomial (AngularAmplitude (2*Real.pi))} (P₀ : DiskPolynomial ℂ)
    (h : ∀ j, P.coeff j ∈ constantBackgroundAmplitudes (2*Real.pi)) :
    ∀ j, (replaceAngularReference P P₀).coeff j ∈ constantBackgroundAmplitudes (2*Real.pi) := by
  intro j
  have h' (θ : Angle) : (P.coeff j).constant θ = (P.coeff j).constant 0 := h j θ
  change ∀ θ, ((replaceAngularReference P P₀).coeff j).constant θ =
    ((replaceAngularReference P P₀).coeff j).constant 0
  intro θ
  simp [replaceAngularReference,referenceLift,constantAngularValue,AmplitudeTwo.scalar,coeff_map,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h' θ] <;> rfl

/-- The new reference polynomial is exactly the supplied scalar
representative, while both varying coefficients retain the original
axisymmetry conditions. -/
theorem circularReferenceProfile_replaceAngularReference
    {P : DiskPolynomial (AngularAmplitude (2*Real.pi))} {P₀ : DiskPolynomial ℂ}
    (h : ∀ j, (∀ θ, (P.coeff j).linear θ = (P.coeff j).linear 0) ∧
      (∀ θ, (P.coeff j).quadratic θ = (P.coeff j).quadratic 0)) :
    CircularReferenceProfile (replaceAngularReference P P₀) (MvPolynomial.map AmplitudeTwo.scalar P₀) := by
  constructor
  · intro j
    constructor <;> intro θ
    · simpa [replaceAngularReference,referenceLift,AmplitudeTwo.scalar,coeff_map,coeff_sub] using (h j).1 θ
    · simpa [replaceAngularReference,referenceLift,AmplitudeTwo.scalar,coeff_map,coeff_sub] using (h j).2 θ
  · have hRef : ((AmplitudeTwo.scalar.comp (angularReferenceValue (T := 2*Real.pi))).comp referenceLift) =
        (AmplitudeTwo.scalar : ℂ →+* AmplitudeTwo ℂ) := by
      rw [RingHom.comp_assoc,referenceValue_lift,RingHom.comp_id]
    have hRef' : (AmplitudeTwo.scalar.comp (angularReferenceValue (T := 2*Real.pi))).comp
        (referenceLift.comp (angularReferenceValue (T := 2*Real.pi))) =
        AmplitudeTwo.scalar.comp (angularReferenceValue (T := 2*Real.pi)) := by
      rw [← RingHom.comp_assoc,hRef]
    simp only [replaceAngularReference,map_add,map_sub,MvPolynomial.map_map,hRef,hRef',sub_self,zero_add]

end

end GarrenBoozer.Pressure
