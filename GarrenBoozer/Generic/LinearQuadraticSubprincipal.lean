import GarrenBoozer.Generic.LinearQuadraticPrincipal

/-! The next frequency coefficients of the quadratic terms. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

section Circular

variable {F : Type*} [Field F]

private theorem diskFrequencyLinear_line (e : ℤ) (a b : constantBaseFrequencies F) :
    diskFrequencyLinear e (C a*uPoly+C b*vPoly) = C (frequencyLinear e a)*uPoly+C (frequencyLinear e b)*vPoly := by
  simp only [map_add (diskFrequencyLinear (K:=F) e),diskFrequencyLinear_mul,diskFrequencyLinear_scalar,
    show diskFrequencyLinear e (uPoly : DiskPolynomial (constantBaseFrequencies F)) = 0 from diskFrequencyLinear_X e 0,
    show diskFrequencyLinear e (vPoly : DiskPolynomial (constantBaseFrequencies F)) = 0 from diskFrequencyLinear_X e 1,
    show diskFrequencyBase (uPoly : DiskPolynomial (constantBaseFrequencies F)) = uPoly from diskFrequencyBase_X 0,
    show diskFrequencyBase (vPoly : DiskPolynomial (constantBaseFrequencies F)) = vPoly from diskFrequencyBase_X 1,
    mul_zero,zero_add]

theorem frequencyPitch_coeff (x : CircularParameters F) (y : CircularCompletion F) :
    (circularTargets x y constantBaseFrequencyOfScalar).pitch.coeff 0 = constantBaseFrequencyOfScalar x.w := by
  let f : DiskPolynomial (constantBaseFrequencies F) →+* constantBaseFrequencies F := constantCoeff
  let U : DiskPolynomial (constantBaseFrequencies F) := uPoly
  let V : DiskPolynomial (constantBaseFrequencies F) := vPoly
  let w := constantBaseFrequencyOfScalar x.w
  let h := constantBaseFrequencyOfScalar y.shear
  have hU : f U = 0 := constantCoeff_X _ 0
  have hV : f V = 0 := constantCoeff_X _ 1
  have hr : f (U^2+V^2) = 0 := by
    rw [f.map_add,map_pow f U 2,map_pow f V 2,hU,hV]
    norm_num
  change f (C w+C h*(U^2+V^2)) = w
  rw [f.map_add,f.map_mul,hr,mul_zero,add_zero]
  exact constantCoeff_C (Fin 2) w

private theorem leadingPlanarEllipse_geometric_covariants {R : Type*} [CommRing R]
    (a b c a' b' c' w κ τ : R) (p : DiskPolynomial R) (hp : p.coeff 0 = w) :
    let q := leadingPlanarEllipse a b c a' b' c'
    homogeneousComponent 1 (q.rawCovariant 1 κ τ p 0 0) = linearCovariantU a b c a' b' c' w 1 τ 0 0 0 ∧
    homogeneousComponent 1 (q.rawCovariant 1 κ τ p 0 1) = linearCovariantV a b c b' c' w 1 τ 0 0 0 := by
  intro q
  have hU₀ : homogeneousComponent 1 (0 : DiskPolynomial R) = C 0*(C 0*uPoly-C 0*vPoly) := by simp
  have hV₀ : homogeneousComponent 1 (0 : DiskPolynomial R) = C 0*(C 0*vPoly+C 0*uPoly) := by simp
  exact ⟨leadingPlanarEllipse_covariantU a b c a' b' c' w 1 κ τ 0 0 0 p 0 hp hU₀,
    leadingPlanarEllipse_covariantV a b c a' b' c' w 1 κ τ 0 0 0 p 0 hp hV₀⟩

set_option maxHeartbeats 650000 in
/-- The frequency-constant part of the first variation of the quadratic
longitudinal correction is the single mixed monomial. -/
theorem circularFrequencyQuadraticTangent_trace_zero (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2 : F) ≠ 0) :
    diskFrequencyLinear 0 (circularFrequencyQuadraticTangent x y s k t) = C (t-2*x.eta^2*x.w*k)*uPoly*vPoly := by
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let S := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)
  let σ := baseFrequencyInput 0 (S/s) (-1) (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let b := σ*c
  let d := constantBaseFrequencyAngle s
  let w := constantBaseFrequencyOfScalar x.w
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let q := principalEllipse x s k t
  let m := t-2*x.eta^2*x.w*k
  have baseMul (u v : constantBaseFrequencies F) : frequencyBase (u*v) = frequencyBase u*frequencyBase v :=
    (frequencyBaseHom (K:=F)).map_mul u v
  have baseAdd (u v : constantBaseFrequencies F) : frequencyBase (u+v) = frequencyBase u+frequencyBase v :=
    (frequencyBaseHom (K:=F)).map_add u v
  have baseSub (u v : constantBaseFrequencies F) : frequencyBase (u-v) = frequencyBase u-frequencyBase v :=
    (frequencyBaseHom (K:=F)).toAddMonoidHom.map_sub u v
  have baseNeg (u : constantBaseFrequencies F) : frequencyBase (-u) = -frequencyBase u :=
    (frequencyBaseHom (K:=F)).toAddMonoidHom.map_neg u
  have baseD (u : constantBaseFrequencies F) : frequencyBase (d u) = 0 :=
    congrArg TrivSqZeroExt.fst (frequencyTrace_angle s u 0)
  have ba : frequencyBase a = x.eta := by simp [a,κInv,baseMul,frequencyBase_ofScalar,frequencyBase_input]
  have bc : frequencyBase c = x.eta⁻¹ := by simp [c,κ,baseMul,frequencyBase_ofScalar,frequencyBase_input]
  have bb : frequencyBase b = 0 := by simp [b,σ,bc,baseMul,frequencyBase_input]
  have bw : frequencyBase w = x.w := frequencyBase_ofScalar _
  have bt : frequencyBase τ = 0 := frequencyBase_input 0 t 0 (by decide)
  have la : frequencyLinear 0 a = -x.eta*k := by
    simp [a,κInv,frequencyLinear_mul,frequencyBase_ofScalar,frequencyLinear_ofScalar,frequencyLinear_input]
  have lc : frequencyLinear 0 c = x.eta⁻¹*k := by
    simp [c,κ,frequencyLinear_mul,frequencyBase_ofScalar,frequencyLinear_ofScalar,frequencyLinear_input]
  have lb : frequencyLinear 0 b = 0 := by
    simp [b,σ,frequencyLinear_mul,frequencyBase_input,frequencyLinear_input]
  have lw : frequencyLinear 0 w = 0 := frequencyLinear_ofScalar x.w 0
  have lt : frequencyLinear 0 τ = t := by simp [τ,frequencyLinear_input]
  have laD : frequencyLinear 0 (d a) = 0 := by
    rw [frequencyLinear_angle_trace]; simp [a,κInv,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input]
  have lcD : frequencyLinear 0 (d c) = 0 := by
    rw [frequencyLinear_angle_trace]; simp [c,κ,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input]
  have lbD : frequencyLinear 0 (d b) = S*x.eta⁻¹ := by
    rw [frequencyLinear_angle_trace]
    simp only [b,σ,frequencyLinear_mul,frequencyBase_input,zero_mul,zero_add,bc]
    norm_num only [Int.reduceNeg,sub_zero,zero_sub]
    rw [frequencyLinear_input,if_pos rfl]
    field_simp [hs]
  let R₁ := homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)
  let R₂ := homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)
  have hp : P.pitch.coeff 0 = w := frequencyPitch_coeff x y
  obtain ⟨hAraw,hCraw⟩ := leadingPlanarEllipse_geometric_covariants a b c (d a) (d b) (d c) w κ τ P.pitch hp
  change homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch 0 0) = _ at hAraw
  change homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch 0 1) = _ at hCraw
  have hStrip (rhs : DiskPolynomial (constantBaseFrequencies F)) (i : Fin 2)
      (hr : diskFrequencyLinear 0 rhs = 0) :
      diskFrequencyLinear 0 (homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch rhs i)) =
        diskFrequencyLinear 0 (homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch 0 i)) := by
    rw [diskFrequencyLinear_component,diskFrequencyLinear_component,DiskJetData.rawCovariant,DiskJetData.rawCovariant,
      map_sub (diskFrequencyLinear (K:=F) 0),hr,sub_zero,sub_zero]
  have hR₁ : diskFrequencyLinear 0 P.covariantU = 0 := by
    simpa only [P,RingHom.comp_id,circularTargets_map_covariantU] using
      diskScalar_zero_of_map 0 (circularTargets x y (RingHom.id F)).covariantU
  have hR₂ : diskFrequencyLinear 0 P.covariantV = 0 := by
    simpa only [P,RingHom.comp_id,circularTargets_map_covariantV] using
      diskScalar_zero_of_map 0 (circularTargets x y (RingHom.id F)).covariantV
  let E : constantBaseFrequencies F →+* DiskPolynomial (constantBaseFrequencies F) := C
  have hmC (u v : constantBaseFrequencies F) : (C (u*v) : DiskPolynomial _) = C u*C v := E.map_mul u v
  have haC (u v : constantBaseFrequencies F) : (C (u+v) : DiskPolynomial _) = C u+C v := E.map_add u v
  have hsC (u v : constantBaseFrequencies F) : (C (u-v) : DiskPolynomial _) = C u-C v := E.toAddMonoidHom.map_sub u v
  have hnC (u : constantBaseFrequencies F) : (C (-u) : DiskPolynomial _) = -C u := E.toAddMonoidHom.map_neg u
  have hzC : (C (0:constantBaseFrequencies F) : DiskPolynomial _) = 0 := E.map_zero
  have hoC : (C (1:constantBaseFrequencies F) : DiskPolynomial _) = 1 := E.map_one
  have hRA : diskFrequencyLinear 0 R₁ = C (-m)*vPoly := by
    rw [show R₁ = _ from rfl,hStrip _ _ hR₁,hAraw]
    have H : linearCovariantU a b c (d a) (d b) (d c) w 1 τ 0 0 0 =
        C (a*(d a-τ*b)+b*(d b+τ*a+w*c))*uPoly+C (a*(-τ*c-w*a)+b*(d c-w*b))*vPoly := by
      simp only [linearCovariantU,leadingNormal,leadingBinormal,one_mul,hmC,haC,hsC,hnC,
        hzC,hoC,one_mul,mul_one,zero_mul,mul_zero,sub_zero]
      ring
    rw [H,diskFrequencyLinear_line]
    simp only [frequencyLinear_mul,frequencyLinear_add,frequencyLinear_sub,frequencyLinear_neg,ba,bb,bc,bw,bt,
      baseD,baseMul,baseAdd,baseSub,baseNeg,la,lb,lc,lt,lw,laD,lbD,lcD,zero_mul,mul_zero,add_zero,zero_add,
      sub_zero,neg_zero,map_zero]
    congr 2
    dsimp [m]
    field_simp [ha]
    ring
  have hRC : diskFrequencyLinear 0 R₂ = C (-m)*uPoly := by
    rw [show R₂ = _ from rfl,hStrip _ _ hR₂,hCraw]
    have H : linearCovariantV a b c (d b) (d c) w 1 τ 0 0 0 =
        C (c*(d b+τ*a+w*c))*uPoly+C (c*(d c-w*b))*vPoly := by
      simp only [linearCovariantV,leadingBinormal,one_mul,hmC,haC,hsC,hzC,zero_mul,sub_zero]
      ring
    rw [H,diskFrequencyLinear_line]
    simp only [frequencyLinear_mul,frequencyLinear_add,frequencyLinear_sub,ba,bb,bc,bw,bt,
      baseD,baseMul,baseAdd,baseSub,la,lb,lc,lt,lw,lbD,lcD,zero_mul,mul_zero,add_zero,zero_add,
      sub_zero,map_zero]
    congr 2
    dsimp [m,S]
    field_simp [ha]
    ring
  change diskFrequencyLinear 0 (-(uPoly*R₁+vPoly*R₂)*C (constantBaseFrequencyOfScalar ((1+1:F)⁻¹))) = _
  simp only [diskFrequencyLinear_mul,diskFrequencyLinear_const,mul_zero,zero_add,diskFrequencyBase_C,
    frequencyBase_ofScalar,map_neg (diskFrequencyLinear (K:=F) 0),map_add (diskFrequencyLinear (K:=F) 0),
    show diskFrequencyLinear 0 uPoly = 0 from diskFrequencyLinear_X 0 0,
    show diskFrequencyLinear 0 vPoly = 0 from diskFrequencyLinear_X 0 1,
    show diskFrequencyBase uPoly = uPoly from diskFrequencyBase_X 0,
    show diskFrequencyBase vPoly = vPoly from diskFrequencyBase_X 1,zero_mul,add_zero,hRA,hRC,
    map_neg (MvPolynomial.C (σ:=Fin 2) (R:=F))]
  have h2' : (1+1:F) ≠ 0 := by convert h2 using 1 <;> norm_num
  have h : (C ((1+1:F)⁻¹)*2 : DiskPolynomial F) = 1 := by
    rw [← map_ofNat C 2,← map_mul,show (2:F) = 1+1 by norm_num,inv_mul_cancel₀ h2',map_one]
  calc
    _ = (C ((1+1:F)⁻¹)*2)*(C m*uPoly*vPoly) := by ring
    _ = _ := by rw [h,one_mul]

private theorem quadraticMetric_trace (e : ℤ) (D : ShapeVector (constantBaseFrequencies F))
    (h0 : VanishesBelow 1 (diskFrequencyBase (D 0))) (h1 : VanishesBelow 1 (diskFrequencyBase (D 1)))
    (l0 : VanishesBelow 1 (diskFrequencyLinear e (D 0))) (l1 : VanishesBelow 1 (diskFrequencyLinear e (D 1)))
    (l2 : VanishesBelow 2 (diskFrequencyLinear e (D 2))) (h2 : (diskFrequencyBase (D 2)).coeff 0 = 1) :
    let W := homogeneousComponent 1 (diskFrequencyBase (D 0))*homogeneousComponent 1 (diskFrequencyLinear e (D 0))+
      homogeneousComponent 1 (diskFrequencyBase (D 1))*homogeneousComponent 1 (diskFrequencyLinear e (D 1))+
      homogeneousComponent 2 (diskFrequencyLinear e (D 2))
    diskFrequencyLinear e (homogeneousComponent 2 (D ⬝ᵥ D)) = W+W := by
  intro W
  rw [diskFrequencyLinear_component]
  have he : diskFrequencyLinear e (D ⬝ᵥ D) =
      ∑ i, (diskFrequencyBase (D i)*diskFrequencyLinear e (D i)+
        diskFrequencyBase (D i)*diskFrequencyLinear e (D i)) := by
    simp only [dotProduct,map_sum (diskFrequencyLinear (K:=F) e),diskFrequencyLinear_mul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (diskFrequencyBase (D i)*diskFrequencyLinear e (D i)+·)
      (mul_comm _ _))
  rw [he, Fin.sum_univ_three]
  simp only [map_add, homogeneousComponent_mul_at_orders h0 l0, homogeneousComponent_mul_at_orders h1 l1,
    homogeneousComponent_mul_of_order l2,h2,map_one,one_mul,W]
  ring

private theorem diskFrequencyBase_scalar_map (p : DiskPolynomial F) :
    diskFrequencyBase (MvPolynomial.map constantBaseFrequencyOfScalar p) = p := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_diskFrequencyBase,MvPolynomial.coeff_map,frequencyBase_ofScalar]

private theorem diskFrequencyBase_add_typed (p q : DiskPolynomial (constantBaseFrequencies F)) :
    diskFrequencyBase (p+q) = diskFrequencyBase p+diskFrequencyBase q := (diskFrequencyBase (K:=F)).map_add p q

private theorem diskFrequencyBase_mul_typed (p q : DiskPolynomial (constantBaseFrequencies F)) :
    diskFrequencyBase (p*q) = diskFrequencyBase p*diskFrequencyBase q := (diskFrequencyBase (K:=F)).map_mul p q

private theorem fieldLineChange_longitudinal {R : Type*} [CommRing R]
    (D : DiskPolynomial R → DiskPolynomial R) (z p : DiskPolynomial R) (κ τ : R) :
    (singleShapeTerm D 2 z).fieldLineChange 1 κ τ p 0 = C κ*z ∧
    (singleShapeTerm D 2 z).fieldLineChange 1 κ τ p 1 = 0 ∧
    (singleShapeTerm D 2 z).fieldLineChange 1 κ τ p 2 = D z+p*(uPoly*pderiv 1 z-vPoly*pderiv 0 z) := by
  simp [DiskJetData.fieldLineChange,DiskJetData.toroidalChange, DiskJetData.partial,singleShapeTerm]

private theorem angular_two_form (A B : F) :
    uPoly*pderiv 1 (C A*uPoly^2-C B*vPoly^2)-vPoly*pderiv 0 (C A*uPoly^2-C B*vPoly^2) =
      C (-2*(A+B))*uPoly*vPoly := by
  simp [uPoly,vPoly,pderiv_X,map_mul,map_neg,map_add,map_sub,map_ofNat]
  ring

set_option maxHeartbeats 700000 in
theorem principalEllipse_base_velocity (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) :
    let q := principalEllipse x s k t
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let p := (circularTargets x y constantBaseFrequencyOfScalar).pitch
    homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ p 0)) = C (-x.w*x.eta)*vPoly ∧
    homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ p 1)) = C (x.w*x.eta⁻¹)*uPoly := by
  intro q κ τ p
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let σ := baseFrequencyInput 0 (-(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s) (-1) (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let b := σ*c
  let d := constantBaseFrequencyAngle s
  let w := constantBaseFrequencyOfScalar x.w
  have hf : q = leadingPlanarEllipse a b c (d a) (d b) (d c) := rfl
  have hp : p.coeff 0 = w := frequencyPitch_coeff x y
  obtain ⟨hU,hV⟩ := leadingPlanarEllipse_fieldLine a b c (d a) (d b) (d c) w 1 κ τ p hp
  rw [← hf] at hU hV
  have hMul (a b : constantBaseFrequencies F) : frequencyBase (a*b) = frequencyBase a*frequencyBase b :=
    (frequencyBaseHom (K:=F)).map_mul a b
  have hAdd (a b : constantBaseFrequencies F) : frequencyBase (a+b) = frequencyBase a+frequencyBase b :=
    (frequencyBaseHom (K:=F)).map_add a b
  have hSub (a b : constantBaseFrequencies F) : frequencyBase (a-b) = frequencyBase a-frequencyBase b :=
    (frequencyBaseHom (K:=F)).toAddMonoidHom.map_sub a b
  have hNeg (a : constantBaseFrequencies F) : frequencyBase (-a) = -frequencyBase a :=
    (frequencyBaseHom (K:=F)).toAddMonoidHom.map_neg a
  have hD (a : constantBaseFrequencies F) : frequencyBase (d a) = 0 :=
    congrArg TrivSqZeroExt.fst (frequencyTrace_angle s a 0)
  have ha : frequencyBase a = x.eta := by simp [a,κInv,hMul,frequencyBase_ofScalar,frequencyBase_input]
  have hc : frequencyBase c = x.eta⁻¹ := by simp [c,κ,hMul,frequencyBase_ofScalar,frequencyBase_input]
  have hb : frequencyBase b = 0 := by simp [b,σ,hc,hMul,frequencyBase_input]
  have hw : frequencyBase w = x.w := frequencyBase_ofScalar _
  have ht : frequencyBase τ = 0 := frequencyBase_input 0 t 0 (by decide)
  have baseU : diskFrequencyBase (uPoly : DiskPolynomial (constantBaseFrequencies F)) = uPoly := diskFrequencyBase_X 0
  have baseV : diskFrequencyBase (vPoly : DiskPolynomial (constantBaseFrequencies F)) = vPoly := diskFrequencyBase_X 1
  rw [← diskFrequencyBase_component, ← diskFrequencyBase_component,hU,hV]
  simp only [leadingNormal,leadingBinormal,one_mul,diskFrequencyBase_add_typed,diskFrequencyBase_mul_typed,
    diskFrequencyBase_C,baseU,baseV,hMul,hAdd,hSub,hNeg,hD,ha,hb,hc,hw,ht,zero_mul,mul_zero,zero_add,add_zero,
    neg_zero,neg_mul,sub_zero,zero_sub,map_zero,and_true]

set_option maxHeartbeats 850000 in
/-- At exponent one the normal quadratic correction is a mixed monomial.
The angular part of the tangent correction cancels the cross terms from the
leading ellipse's toroidal derivative in the metric row. -/
theorem circularFrequencyQuadraticNormal_trace_one (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2:F) ≠ 0) :
    diskFrequencyLinear 1 (circularFrequencyQuadraticNormal x y s k t) = C (s*(t-2*x.eta^2*x.w*k))*uPoly*vPoly := by
  let q := principalEllipse x s k t
  let z := circularFrequencyQuadraticTangent x y s k t
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let δ : DiskPolynomial (constantBaseFrequencies F) → DiskPolynomial (constantBaseFrequencies F) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let r := singleShapeTerm δ 2 z
  let qZ := q+r
  let D := qZ.fieldLine 1 κ τ P.pitch
  let Z₁ := C (s*k*x.eta^2/2)*uPoly^2-C (s*k*(x.eta⁻¹)^2/2)*vPoly^2
  let m := t-2*x.eta^2*x.w*k
  have hz₁ : diskFrequencyLinear 1 z = Z₁ := by
    simpa only [z,Z₁,ite_true] using circularFrequencyQuadraticTangent_trace x y s k t 1 (by decide)
  have hz₀ : diskFrequencyLinear 0 z = C m*uPoly*vPoly := circularFrequencyQuadraticTangent_trace_zero x y s k t hs ha h2
  have hZdeg := circularFrequencyQuadraticTangent_degree x y s k t
  have hR := circularFrequency_single_order s 2 z hZdeg
  have hZ₁deg : Z₁.IsHomogeneous 2 := by rw [← hz₁]; exact diskFrequencyLinear_homogeneous hZdeg 1
  have hZ₁ord := vanishesBelow_of_homogeneous hZ₁deg
  have hκ : frequencyLinear 1 κ = 0 := by simp [κ,frequencyLinear_input]
  have hτ : frequencyLinear 1 τ = 0 := by simp [τ,frequencyLinear_input]
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input 1 k 0 (by decide)
  have hp : diskFrequencyLinear 1 P.pitch = 0 := by
    simpa only [P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map 1 (circularTargets x y (RingHom.id F)).pitch
  have hp₀ : (diskFrequencyBase P.pitch).coeff 0 = x.w := by
    rw [coeff_diskFrequencyBase,show P.pitch.coeff 0 = constantBaseFrequencyOfScalar x.w from frequencyPitch_coeff x y,
      frequencyBase_ofScalar]
  obtain ⟨hS,hφ₀,hφ₁,hφ₂⟩ := principalEllipse_trace x s k t 1 (by decide)
  have hDq (i : Fin 3) : diskFrequencyLinear 1 (q.fieldLine 1 κ τ P.pitch i) = diskFrequencyLinear 1 (q.toroidal i) :=
    diskFrequencyLinear_fieldLine_of_zeroTrace 1 q κ τ _ hκ hτ hp hS i
  have hD : D = q.fieldLine 1 κ τ P.pitch+r.fieldLineChange 1 κ τ P.pitch := q.fieldLine_add r 1 κ τ P.pitch
  obtain ⟨hR₀,hR₁,hR₂⟩ := fieldLineChange_longitudinal δ z P.pitch κ τ
  change r.fieldLineChange 1 κ τ P.pitch 0 = _ at hR₀
  change r.fieldLineChange 1 κ τ P.pitch 1 = _ at hR₁
  change r.fieldLineChange 1 κ τ P.pitch 2 = _ at hR₂
  have lD₀ : diskFrequencyLinear 1 (D 0) = C (-s*x.eta*k)*uPoly+Z₁ := by
    rw [hD,Pi.add_apply,map_add (diskFrequencyLinear (K:=F) 1),hDq,hR₀,
      show diskFrequencyLinear 1 (q.toroidal 0) = _ from hφ₀,diskFrequencyLinear_mul,
      diskFrequencyBase_C,diskFrequencyLinear_scalar,hκ,hκ₀,hz₁,map_one,map_zero,zero_mul,add_zero,one_mul]
    simp
  have lD₁ : diskFrequencyLinear 1 (D 1) = C (s*x.eta⁻¹*k)*vPoly := by
    rw [hD,Pi.add_apply,map_add (diskFrequencyLinear (K:=F) 1),hDq,hR₁,map_zero,add_zero]
    simpa using hφ₁
  have lD₂ : diskFrequencyLinear 1 (D 2) = C s*(C m*uPoly*vPoly)+
      diskFrequencyBase P.pitch*(uPoly*pderiv 1 Z₁-vPoly*pderiv 0 Z₁) := by
    rw [hD,Pi.add_apply,map_add (diskFrequencyLinear (K:=F) 1),hDq,hR₂,
      show diskFrequencyLinear 1 (q.toroidal 2) = 0 from hφ₂,zero_add,
      map_add (diskFrequencyLinear (K:=F) 1),diskFrequencyLinear_mul,hp,zero_mul,add_zero,
      diskFrequencyLinear_angular,hz₁]
    change diskFrequencyLinear 1 (AddMonoidAlgebra.map (constantBaseFrequencyAngle s) z)+_ = _
    rw [diskFrequencyLinear_angle]
    change C s*diskFrequencyLinear 0 z+_ = _
    rw [hz₀]
  have hl₀ : VanishesBelow 1 (diskFrequencyLinear 1 (D 0)) := by
    rw [lD₀]
    exact (vanishesBelow_of_homogeneous ((isHomogeneous_X _ (0:Fin 2)).C_mul _)).add (hZ₁ord.mono (by decide))
  have hl₁ : VanishesBelow 1 (diskFrequencyLinear 1 (D 1)) := by
    rw [lD₁]
    exact vanishesBelow_of_homogeneous ((isHomogeneous_X _ (1:Fin 2)).C_mul _)
  let AZ := uPoly*pderiv 1 Z₁-vPoly*pderiv 0 Z₁
  have hAZ : AZ = C (-2*(s*k*x.eta^2/2+s*k*(x.eta⁻¹)^2/2))*uPoly*vPoly := angular_two_form _ _
  have haZ : AZ.IsHomogeneous 2 := by
    rw [hAZ]
    exact ((isHomogeneous_X _ (0:Fin 2)).C_mul _).mul (isHomogeneous_X _ (1:Fin 2))
  have hm : (C s*(C m*uPoly*vPoly) : DiskPolynomial F).IsHomogeneous 2 :=
    (((isHomogeneous_X _ (0:Fin 2)).C_mul _).mul (isHomogeneous_X _ (1:Fin 2))).C_mul _
  have hl₂ : VanishesBelow 2 (diskFrequencyLinear 1 (D 2)) := by
    rw [lD₂]
    exact (vanishesBelow_of_homogeneous hm).add ((vanishesBelow_of_homogeneous haZ).mul_left _)
  have hLin₂ : homogeneousComponent 2 (diskFrequencyLinear 1 (D 2)) = C s*(C m*uPoly*vPoly)+C x.w*AZ := by
    rw [lD₂,map_add,homogeneousComponent_eq_self hm,
      homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous haZ),hp₀,homogeneousComponent_eq_self haZ]
  have hOrd : qZ.VanishesBelow 1 := by
    have hq : q.VanishesBelow 1 := leadingPlanarEllipse_order _ _ _ _ _ _
    exact hq.add (hR.mono (by decide))
  have hAxis (i : Fin 3) : (diskFrequencyBase (D i)).coeff 0 =
      ((![0,0,C (1 : F)] : ShapeVector F) i).coeff 0 := by
    rw [coeff_diskFrequencyBase,show D = _ from rfl,qZ.fieldLine_coeff_axis hOrd 1 κ τ P.pitch i]
    fin_cases i
    · exact (frequencyBaseHom (K:=F)).map_zero
    · exact (frequencyBaseHom (K:=F)).map_zero
    · change frequencyBase ((C (1 : constantBaseFrequencies F) : DiskPolynomial _).coeff 0) = (C (1:F) : DiskPolynomial _).coeff 0
      simp only [coeff_C,if_true]
      exact (frequencyBaseHom (K:=F)).map_one
  have hOrd₀ : VanishesBelow 1 (diskFrequencyBase (D 0)) := by
    intro d hd
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    rw [hd0,hAxis]
    simp
  have hOrd₁ : VanishesBelow 1 (diskFrequencyBase (D 1)) := by
    intro d hd
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    rw [hd0,hAxis]
    simp
  have hAxis2 : (diskFrequencyBase (D 2)).coeff 0 = 1 := by rw [hAxis]; simp
  obtain ⟨base0,base1⟩ := principalEllipse_base_velocity x y s k t
  change homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ P.pitch 0)) = _ at base0
  change homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ P.pitch 1)) = _ at base1
  have hProjectBase (i : Fin 3) : homogeneousComponent 1 (diskFrequencyBase (D i)) =
      homogeneousComponent 1 (diskFrequencyBase (q.fieldLine 1 κ τ P.pitch i)) := by
    rw [hD,Pi.add_apply,diskFrequencyBase_add_typed,map_add]
    rw [(diskFrequencyBase_order (hR.fieldLineChange 1 κ τ P.pitch i)).homogeneousComponent_eq_zero (by decide),add_zero]
  have hLin₀ : homogeneousComponent 1 (diskFrequencyLinear 1 (D 0)) = C (-s*x.eta*k)*uPoly := by
    rw [lD₀,map_add,homogeneousComponent_eq_self ((isHomogeneous_X _ (0:Fin 2)).C_mul _),
      hZ₁ord.homogeneousComponent_eq_zero (by decide),add_zero]
  have hLin₁ : homogeneousComponent 1 (diskFrequencyLinear 1 (D 1)) = C (s*x.eta⁻¹*k)*vPoly := by
    rw [lD₁,homogeneousComponent_eq_self ((isHomogeneous_X _ (1:Fin 2)).C_mul _)]
  have hS : diskFrequencyLinear 1 P.metric = 0 := by
    have h := congrArg CircularTargets.metric (circularTargets_map x y (RingHom.id F) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at h
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id F)).metric = P.metric at h
    rw [← h]
    exact diskScalar_zero_of_map 1 _
  have hMetric := quadraticMetric_trace 1 D hOrd₀ hOrd₁ hl₀ hl₁ hl₂ hAxis2
  dsimp only [] at hMetric
  rw [hProjectBase 0,hProjectBase 1,base0,base1,hLin₀,hLin₁,hLin₂,hAZ] at hMetric
  have hproj : diskFrequencyLinear 1 (homogeneousComponent 2 (qZ.rawMetric 1 κ τ P.pitch P.metric)) =
      (C (s*m)*uPoly*vPoly+C (s*m)*uPoly*vPoly) := by
    have hM : diskFrequencyLinear 1 (homogeneousComponent 2 ((D ⬝ᵥ D)-P.metric)) =
        diskFrequencyLinear 1 (homogeneousComponent 2 (D ⬝ᵥ D)) := by
      rw [map_sub,map_sub (diskFrequencyLinear (K:=F) 1),diskFrequencyLinear_component P.metric,hS,map_zero,sub_zero]
    change diskFrequencyLinear 1 (homogeneousComponent 2 ((D ⬝ᵥ D)-P.metric)) = _
    rw [hM,hMetric]
    simp only [map_add,map_mul,map_sub,map_pow,map_neg,div_eq_mul_inv,map_ofNat]
    have hh : (C ((2:F)⁻¹)*2 : DiskPolynomial F) = 1 := by
      rw [← map_ofNat C 2,← map_mul,inv_mul_cancel₀ h2,map_one]
    linear_combination -C x.w*C s*C k*(C x.eta^2+C x.eta⁻¹^2)*uPoly*vPoly*(hh+hh)
  let f := constantBaseFrequencyOfScalar (1/2:F)*κInv
  have hf : frequencyLinear 1 f = 0 := by
    simp [f,κInv,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input]
  have hf₀ : frequencyBase f = 1/2 := by
    change frequencyBaseHom f = _
    rw [show f = constantBaseFrequencyOfScalar (1/2:F)*κInv from rfl,(frequencyBaseHom (K:=F)).map_mul]
    change frequencyBase (constantBaseFrequencyOfScalar (1/2:F))*frequencyBase κInv = _
    simp [κInv,frequencyBase_ofScalar,frequencyBase_input]
  change diskFrequencyLinear 1 (homogeneousComponent 2 (qZ.rawMetric 1 κ τ P.pitch P.metric)*C f) = _
  rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hf,hf₀,map_zero,mul_zero,zero_add,hproj]
  have hh : (C (1/2:F)*2 : DiskPolynomial F) = 1 := by rw [← map_ofNat C 2,← map_mul,div_mul_cancel₀ _ h2,map_one]
  linear_combination C (s*m)*uPoly*vPoly*hh

private theorem circularPrimitive_v (a : F) :
    primitiveVWith (fun j : ℕ => (((j : F)+1)⁻¹)) (C a*vPoly) = C (a/2)*vPoly^2 := by
  classical
  rw [vPoly,C_mul_X_eq_monomial,primitiveVWith,support_monomial,C_mul_X_pow_eq_monomial]
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha,Finset.sum_singleton,coeff_monomial,if_pos rfl,Finsupp.single_eq_same]
    rw [← Finsupp.single_add]
    norm_num [div_eq_mul_inv]

set_option maxHeartbeats 600000 in
/-- The exponent-one part of the binormal quadratic correction is a pure
`v²` term. It is the longitudinally independent retained Jacobian solve. -/
theorem circularFrequencyQuadraticBinormal_trace_one (x : CircularParameters F) (y : CircularCompletion F)
    (s k t : F) (hs : s ≠ 0) (ha : x.eta ≠ 0) (h2 : (2:F) ≠ 0) :
    diskFrequencyLinear 1 (circularFrequencyQuadraticBinormal x y s k t) =
      C (-(x.eta⁻¹)^2*(s*(t-2*x.eta^2*x.w*k))/2)*vPoly^2 := by
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let q := principalEllipse x s k t
  let z := circularFrequencyQuadraticTangent x y s k t
  let u := circularFrequencyQuadraticNormal x y s k t
  let D : DiskPolynomial (constantBaseFrequencies F) → DiskPolynomial (constantBaseFrequencies F) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let rz := singleShapeTerm D 2 z
  let ru := singleShapeTerm D 0 u
  let qX := q+ru
  let qZX := (q+rz)+ru
  let m := s*(t-2*x.eta^2*x.w*k)
  let X := C m*uPoly*vPoly
  let b := x.eta⁻¹
  let c := κ*constantBaseFrequencyOfScalar b
  have hκ : frequencyLinear 1 κ = 0 := by simp [κ,frequencyLinear_input]
  have hc : frequencyLinear 1 c = 0 := by simp [c,frequencyLinear_mul,hκ,frequencyLinear_ofScalar]
  have hc₀ : frequencyBase c = b := by
    change frequencyBaseHom c = _
    rw [show c = κ*constantBaseFrequencyOfScalar b from rfl,(frequencyBaseHom (K:=F)).map_mul]
    change frequencyBase κ*frequencyBase (constantBaseFrequencyOfScalar b) = _
    simp [κ,frequencyBase_input,frequencyBase_ofScalar]
  have hXord : VanishesBelow 2 X :=
    vanishesBelow_of_homogeneous (((isHomogeneous_X _ (0:Fin 2)).C_mul _).mul (isHomogeneous_X _ (1:Fin 2)))
  obtain ⟨hShape,_,_,_⟩ := principalEllipse_trace x s k t 1 (by decide)
  have hu : diskFrequencyLinear 1 u = X := circularFrequencyQuadraticNormal_trace_one x y s k t hs ha h2
  have hZdeg := circularFrequencyQuadraticTangent_degree x y s k t
  have hUdeg := circularFrequencyQuadraticNormal_degree x y s k t
  have hrz : rz.VanishesBelow 2 := circularFrequency_single_order s 2 z hZdeg
  have hru : ru.VanishesBelow 2 := circularFrequency_single_order s 0 u hUdeg
  have hOrd : qX.VanishesBelow 1 := (leadingPlanarEllipse_order _ _ _ _ _ _).add (hru.mono (by decide))
  have hNorm : diskFrequencyLinear 1 (qX.shape 0) = X := by
    change diskFrequencyLinear 1 (q.shape 0+u) = _
    rw [map_add (diskFrequencyLinear (K:=F) 1),show diskFrequencyLinear 1 (q.shape 0) = 0 from hShape 0,zero_add,hu]
  have hBin : diskFrequencyLinear 1 (qX.shape 1) = 0 := by
    change diskFrequencyLinear 1 (q.shape 1+ru.shape 1) = _
    rw [show ru.shape 1 = 0 from rfl,add_zero]
    exact hShape 1
  have hTan : qX.shape 2 = 0 := by
    change q.shape 2+ru.shape 2 = _
    rw [show ru.shape 2 = 0 from rfl,add_zero]
    rfl
  have hφ₂ : VanishesBelow 2 (diskFrequencyLinear 1 (qX.toroidalTangent 1 κ τ 2)) := by
    have h : qX.toroidal 2 = 0 := by
      change q.toroidal 2+ru.toroidal 2 = _
      rw [show ru.toroidal 2 = 0 from rfl,add_zero]
      rfl
    unfold DiskJetData.toroidalTangent DiskJetData.toroidalChange
    rw [Pi.add_apply]
    change VanishesBelow 2 (diskFrequencyLinear 1 (C 1+(qX.toroidal 2-C (1*κ)*qX.shape 0)))
    have hOne : frequencyLinear 1 (1:constantBaseFrequencies F) = 0 := LinearDegreeLE.one 0 1 (by decide)
    rw [h,one_mul,zero_sub,map_add (diskFrequencyLinear (K:=F) 1),diskFrequencyLinear_scalar,hOne,map_zero,zero_add,
      map_neg (diskFrequencyLinear (K:=F) 1),diskFrequencyLinear_mul,diskFrequencyLinear_scalar,hκ,map_zero,zero_mul,
      add_zero,hNorm]
    rw [← neg_mul]
    exact hXord.mul_left _
  have hBasePartial (j : Fin 2) : (diskFrequencyBase (qX.partial j 1)).coeff 0 =
      (pderiv j (C b*vPoly)).coeff 0 := by
    rw [coeff_diskFrequencyBase,show qX = q+ru from rfl,DiskJetData.partial_axis_add hru,← coeff_diskFrequencyBase]
    change (diskFrequencyBase (pderiv j (q.shape 1))).coeff 0 = _
    rw [diskFrequencyBase_pderiv,show diskFrequencyBase (q.shape 1) = C b*vPoly from (principalEllipse_base x s k t).2.1]
  have hBaseU : (diskFrequencyBase (qX.partial 0 1)).coeff 0 = 0 := by rw [hBasePartial]; simp [vPoly,pderiv_X]
  have hBaseV : (diskFrequencyBase (qX.partial 1 1)).coeff 0 = b := by rw [hBasePartial]; simp [vPoly,pderiv_X]
  have hTangentAxis (i : Fin 3) : (qX.toroidalTangent 1 κ τ i).coeff 0 =
      ((![0,0,C 1] : ShapeVector (constantBaseFrequencies F)) i).coeff 0 := by
    have h0 := hOrd.toroidalChange 1 κ τ i 0 (by simp)
    unfold DiskJetData.toroidalTangent
    rw [Pi.add_apply,MvPolynomial.coeff_add,h0,add_zero]
  have hBaseΦ₁ : (diskFrequencyBase (qX.toroidalTangent 1 κ τ 1)).coeff 0 = 0 := by
    rw [coeff_diskFrequencyBase,hTangentAxis]
    exact (frequencyBaseHom (K:=F)).map_zero
  have hBaseΦ₂ : (diskFrequencyBase (qX.toroidalTangent 1 κ τ 2)).coeff 0 = 1 := by
    rw [coeff_diskFrequencyBase,hTangentAxis]
    change frequencyBase ((C (1 : constantBaseFrequencies F) : DiskPolynomial _).coeff 0) = 1
    rw [coeff_C,if_pos rfl]
    exact (frequencyBaseHom (K:=F)).map_one
  have hj := diskFrequencyLinear_jacobian_normal_planar 1 qX 1 κ τ P.jacobian X hXord hNorm hBin hTan
    hφ₂ hBaseU b hBaseV hBaseΦ₁ hBaseΦ₂
  have hEq : homogeneousComponent 1 (qZX.rawJacobian 1 κ τ P.jacobian) =
      homogeneousComponent 1 (qX.rawJacobian 1 κ τ P.jacobian) := by
    have h : qZX = qX+rz := by
      apply congrArg₂ DiskJetData.mk <;> exact add_right_comm _ _ _
    rw [h]
    exact rawJacobian_ignore_longitudinal hOrd hrz rfl rfl 1 κ τ P.jacobian
  have hJP : diskFrequencyLinear 1 P.jacobian = 0 := by
    have h := congrArg CircularTargets.jacobian (circularTargets_map x y (RingHom.id F) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at h
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id F)).jacobian = P.jacobian at h
    rw [← h]
    exact diskScalar_zero_of_map 1 _
  have hder : pderiv 0 X = C m*vPoly := by simp [X,uPoly,vPoly,pderiv_X,mul_comm]
  rw [← hEq,hJP,map_zero,sub_zero,hder,homogeneousComponent_eq_self ((isHomogeneous_X _ (1:Fin 2)).C_mul _)] at hj
  let p := -homogeneousComponent 1 (qZX.rawJacobian 1 κ τ P.jacobian)*C c
  have hp : diskFrequencyLinear 1 p = C (-b^2*m)*vPoly := by
    change diskFrequencyLinear 1 (-homogeneousComponent 1 (qZX.rawJacobian 1 κ τ P.jacobian)*C c) = _
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hc,hc₀,map_zero,mul_zero,zero_add,
      map_neg (diskFrequencyLinear (K:=F) 1),hj]
    simp only [map_mul,map_pow,map_neg]
    ring
  change diskFrequencyLinear 1 (primitiveVWith (constantBaseFrequencyOfScalar ∘ fun j : ℕ => (((j:F)+1)⁻¹)) p+
    monomial (Finsupp.single 0 2) 0) = _
  rw [monomial_zero, add_zero, diskFrequencyLinear_primitive, hp, circularPrimitive_v]

end Circular

end

end GarrenBoozer.Generic
