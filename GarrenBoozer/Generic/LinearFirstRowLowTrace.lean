import GarrenBoozer.Generic.LinearTopEntries

/-! Lower traces needed for the first row's exact coefficient. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem frequencyLinear_angle_coeff (s : K) (e : ℤ) (a : constantBaseFrequencies K) :
    frequencyLinear e (constantBaseFrequencyAngle s a) = s*frequencyLinear (e-1) a :=
  congrArg TrivSqZeroExt.snd (frequencyTrace_angle s a e)

private theorem diskFrequencyLinear_line (e : ℤ) (a b : constantBaseFrequencies K) :
    diskFrequencyLinear e (C a*uPoly+C b*vPoly) =
      C (frequencyLinear e a)*uPoly+C (frequencyLinear e b)*vPoly := by
  rw [(diskFrequencyLinear (K:=K) e).map_add,diskFrequencyLinear_mul,diskFrequencyLinear_mul,diskFrequencyLinear_scalar,
    diskFrequencyLinear_scalar,diskFrequencyLinear_X,diskFrequencyLinear_X,diskFrequencyBase_X,diskFrequencyBase_X,
    mul_zero,mul_zero,zero_add,zero_add]

theorem diskFrequency_trace_below (e : ℤ) (he : e < -1) (a : constantBaseFrequencies K) :
    frequencyLinear e a = 0 := by
  by_contra hn
  exact (not_le_of_gt he) (a.1.2.2 _ (Finsupp.mem_support_iff.mpr hn))

theorem diskFrequencyLinear_negative_radial_contraction (e : ℤ)
    (A B : DiskPolynomial (constantBaseFrequencies K)) (a b : DiskPolynomial K) (h : K)
    (hA : diskFrequencyLinear e A = a) (hB : diskFrequencyLinear e B = b) :
    diskFrequencyLinear e (-(uPoly*A+vPoly*B)*C (constantBaseFrequencyOfScalar h)) =
      -(uPoly*a+vPoly*b)*C h := by
  have hf : diskFrequencyLinear e (C (constantBaseFrequencyOfScalar h)) = 0 :=
    diskFrequencyLinear_const _ _
  have hf₀ : diskFrequencyBase (C (constantBaseFrequencyOfScalar h)) = C h := by
    rw [diskFrequencyBase_C,frequencyBase_ofScalar]
  rw [diskFrequencyLinear_mul,hf,hf₀,mul_zero,zero_add,map_neg,map_add,
    diskFrequencyLinear_mul,diskFrequencyLinear_mul,diskFrequencyBase_X,diskFrequencyBase_X,
    diskFrequencyLinear_X,diskFrequencyLinear_X,zero_mul,zero_mul,add_zero,add_zero,hA,hB]

set_option maxHeartbeats 700000 in
/-- The residue of the leading covariants is diagonal. -/
private theorem principalEllipse_covariant_residue
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    let σ := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s
    let R := x.w*(x.eta⁻¹)^2*σ
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let q := principalEllipse x s k t
    diskFrequencyLinear (-1) (homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)) = C R*uPoly ∧
    diskFrequencyLinear (-1) (homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)) = C (-R)*vPoly := by
  intro σ R P κ τ q
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let ζ := baseFrequencyInput 0 σ (-1) (by decide)
  let a := constantBaseFrequencyOfScalar x.eta*κInv
  let c := κ*constantBaseFrequencyOfScalar x.eta⁻¹
  let b := ζ*c
  let w := constantBaseFrequencyOfScalar x.w
  let D := constantBaseFrequencyAngle s
  let E := diskFrequencyLinear (K:=K) (-1)
  have hmul (a b : constantBaseFrequencies K) : frequencyBase (a*b) = frequencyBase a*frequencyBase b :=
    (frequencyBaseHom (K:=K)).map_mul a b
  have hadd (a b : constantBaseFrequencies K) : frequencyBase (a+b) = frequencyBase a+frequencyBase b :=
    (frequencyBaseHom (K:=K)).map_add a b
  have hsub (a b : constantBaseFrequencies K) : frequencyBase (a-b) = frequencyBase a-frequencyBase b :=
    (frequencyBaseHom (K:=K)).toAddMonoidHom.map_sub a b
  have hneg (a : constantBaseFrequencies K) : frequencyBase (-a) = -frequencyBase a :=
    (frequencyBaseHom (K:=K)).toAddMonoidHom.map_neg a
  have hD (a : constantBaseFrequencies K) : frequencyBase (D a) = 0 :=
    congrArg TrivSqZeroExt.fst (frequencyTrace_angle s a (-1))
  have hFD (a : constantBaseFrequencies K) : frequencyLinear (-1) (D a) = 0 := by
    change frequencyLinear (-1) (constantBaseFrequencyAngle s a) = 0
    rw [frequencyLinear_angle_coeff,diskFrequency_trace_below _ (by decide),mul_zero]
  have haa : frequencyBase a = x.eta := by simp [a,κInv,hmul,frequencyBase_input,frequencyBase_ofScalar]
  have hbb : frequencyBase b = 0 := by simp [b,ζ,hmul,frequencyBase_input]
  have hcc : frequencyBase c = x.eta⁻¹ := by simp [c,κ,hmul,frequencyBase_input,frequencyBase_ofScalar]
  have hww : frequencyBase w = x.w := frequencyBase_ofScalar _
  have htt : frequencyBase τ = 0 := frequencyBase_input _ _ _ _
  have hA : frequencyLinear (-1) a = 0 := by
    simp [a,κInv,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input]
  have hB : frequencyLinear (-1) b = σ*x.eta⁻¹ := by
    change frequencyLinear (-1) (ζ*c) = _
    rw [frequencyLinear_mul,show frequencyBase ζ = 0 from frequencyBase_input _ _ _ _,hcc,zero_mul,zero_add]
    rw [show frequencyLinear (-1) ζ = σ from by simp [ζ,frequencyLinear_input],mul_comm]
  have hC : frequencyLinear (-1) c = 0 := by
    simp [c,κ,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input]
  have hW : frequencyLinear (-1) w = 0 := frequencyLinear_ofScalar _ _
  have hT : frequencyLinear (-1) τ = 0 := by simp [τ,frequencyLinear_input]
  have hp : P.pitch.coeff 0 = w := by
    let c0 : DiskPolynomial (constantBaseFrequencies K) →+* constantBaseFrequencies K := constantCoeff
    change c0 (C w+C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2)) = _
    have hu : c0 uPoly = 0 := constantCoeff_X _ 0
    have hv : c0 vPoly = 0 := constantCoeff_X _ 1
    rw [c0.map_add,c0.map_mul,c0.map_add,map_pow c0,map_pow c0,hu,hv,zero_pow (by decide),
      zero_add,mul_zero,add_zero]
    exact constantCoeff_C (Fin 2) _
  have hU₀ : homogeneousComponent 1 (0 : DiskPolynomial (constantBaseFrequencies K)) =
      C 0*(C 0*uPoly-C 0*vPoly) := by simp
  have hV₀ : homogeneousComponent 1 (0 : DiskPolynomial (constantBaseFrequencies K)) =
      C 0*(C 0*vPoly+C 0*uPoly) := by simp
  have hUA := leadingPlanarEllipse_covariantU a b c (D a) (D b) (D c) w 1 κ τ 0 0 0 P.pitch 0 hp hU₀
  have hVC := leadingPlanarEllipse_covariantV a b c (D a) (D b) (D c) w 1 κ τ 0 0 0 P.pitch 0 hp hV₀
  have hStrip (rhs : DiskPolynomial (constantBaseFrequencies K)) (i : Fin 2) (hr : E rhs = 0) :
      E (homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch rhs i)) =
        E (homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch 0 i)) := by
    rw [show E = diskFrequencyLinear (-1) from rfl,diskFrequencyLinear_component,diskFrequencyLinear_component,
      DiskJetData.rawCovariant,DiskJetData.rawCovariant,map_sub (diskFrequencyLinear (K:=K) (-1)),hr,sub_zero,sub_zero]
  have hRU : E P.covariantU = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantU] using
      diskScalar_zero_of_map (-1) (circularTargets x y (RingHom.id K)).covariantU
  have hRV : E P.covariantV = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_covariantV] using
      diskScalar_zero_of_map (-1) (circularTargets x y (RingHom.id K)).covariantV
  let C₀ : constantBaseFrequencies K →+* DiskPolynomial (constantBaseFrequencies K) := C
  have hmC (u v : constantBaseFrequencies K) : (C (u*v) : DiskPolynomial _) = C u*C v := C₀.map_mul u v
  have haC (u v : constantBaseFrequencies K) : (C (u+v) : DiskPolynomial _) = C u+C v := C₀.map_add u v
  have hsC (u v : constantBaseFrequencies K) : (C (u-v) : DiskPolynomial _) = C u-C v := C₀.toAddMonoidHom.map_sub u v
  have hnC (u : constantBaseFrequencies K) : (C (-u) : DiskPolynomial _) = -C u := C₀.toAddMonoidHom.map_neg u
  have hzC : (C (0 : constantBaseFrequencies K) : DiskPolynomial _) = 0 := C₀.map_zero
  have hoC : (C (1 : constantBaseFrequencies K) : DiskPolynomial _) = 1 := C₀.map_one
  have hUA' : linearCovariantU a b c (D a) (D b) (D c) w 1 τ 0 0 0 =
      C (a*(D a-τ*b)+b*(D b+τ*a+w*c))*uPoly+C (a*(-τ*c-w*a)+b*(D c-w*b))*vPoly := by
    simp only [linearCovariantU,leadingNormal,leadingBinormal,one_mul,hmC,haC,hsC,hnC,
      hzC,hoC,zero_mul,mul_zero,sub_zero]
    ring
  have hVC' : linearCovariantV a b c (D b) (D c) w 1 τ 0 0 0 =
      C (c*(D b+τ*a+w*c))*uPoly+C (c*(D c-w*b))*vPoly := by
    simp only [linearCovariantV,leadingBinormal,one_mul,hmC,haC,hsC,hzC,zero_mul,sub_zero]
    ring
  change homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch 0 0) = _ at hUA
  change homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch 0 1) = _ at hVC
  have hLA : E (homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)) = C R*uPoly := by
    rw [hStrip _ _ hRU,hUA,hUA']
    change diskFrequencyLinear (-1) (C _*uPoly+C _*vPoly) = _
    rw [diskFrequencyLinear_line]
    simp only [frequencyLinear_mul,frequencyLinear_add,frequencyLinear_sub,frequencyLinear_neg,hmul,hadd,hsub,hneg,
      hD,hFD,haa,hbb,hcc,hww,htt,hA,hB,hC,hW,hT,zero_mul,mul_zero,zero_add,add_zero,sub_zero,map_zero,neg_zero]
    simp only [R,map_mul,map_pow]
    ring
  have hLC : E (homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)) = C (-R)*vPoly := by
    rw [hStrip _ _ hRV,hVC,hVC']
    change diskFrequencyLinear (-1) (C _*uPoly+C _*vPoly) = _
    rw [diskFrequencyLinear_line]
    simp only [frequencyLinear_mul,frequencyLinear_add,frequencyLinear_sub,hmul,hadd,hsub,hD,hFD,
      haa,hbb,hcc,hww,htt,hA,hB,hC,hW,hT,zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub,map_zero]
    simp only [R,map_mul,map_pow,map_neg]
    ring
  exact ⟨hLA,hLC⟩

/-- The sole residue of the quadratic longitudinal solve is produced by
the leading tilt. No angular velocities enter this residue. -/
theorem circularFrequencyQuadraticTangent_residue
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    let σ := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)/s
    let J := x.w*(x.eta⁻¹)^2*σ/2
    diskFrequencyLinear (-1) (circularFrequencyQuadraticTangent x y s k t) =
      C (-J)*uPoly^2+C J*vPoly^2 := by
  intro σ J
  let R := x.w*(x.eta⁻¹)^2*σ
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κ := baseFrequencyInput 1 k 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let q := principalEllipse x s k t
  let A := homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)
  let B := homogeneousComponent 1 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)
  obtain ⟨hA,hB⟩ := principalEllipse_covariant_residue x y s k t
  have he : circularFrequencyQuadraticTangent x y s k t =
      -(uPoly*A+vPoly*B)*C (constantBaseFrequencyOfScalar (1/2:K)) := by
    change -(uPoly*A+vPoly*B)*C (constantBaseFrequencyOfScalar ((1+1:K)⁻¹)) = _
    rw [show ((1+1:K)⁻¹) = (1/2:K) by norm_num [one_div]]
  rw [he,diskFrequencyLinear_negative_radial_contraction (-1) A B
    (C R*uPoly) (C (-R)*vPoly) (1/2:K) hA hB]
  change -(uPoly*(C R*uPoly)+vPoly*(C (-R)*vPoly))*C (1/2:K) = C (-(R/2))*uPoly^2+C (R/2)*vPoly^2
  simp only [div_eq_mul_inv,one_mul,map_mul,map_neg]
  ring

set_option maxHeartbeats 520000 in
theorem principalEllipse_velocity_trace_zero
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) :
    let q := principalEllipse x s k t
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let S := -(2*x.w*(1-x.eta^4)*k+2*x.eta^2*t)
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    diskFrequencyLinear 0 (homogeneousComponent 1 (q.fieldLine 1 κ τ P.pitch 0)) =
      C (-t*b+w*a*k)*vPoly ∧
    diskFrequencyLinear 0 (homogeneousComponent 1 (q.fieldLine 1 κ τ P.pitch 1)) =
      C (S*b+t*a+w*b*k)*uPoly := by
  intro q P κ τ S a b w
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let σ := baseFrequencyInput 0 (S/s) (-1) (by decide)
  let a₁ := constantBaseFrequencyOfScalar a*κInv
  let c₁ := κ*constantBaseFrequencyOfScalar b
  let b₁ := σ*c₁
  let w₁ := constantBaseFrequencyOfScalar w
  let D := constantBaseFrequencyAngle s
  have hmul (a b : constantBaseFrequencies K) : frequencyBase (a*b) = frequencyBase a*frequencyBase b :=
    (frequencyBaseHom (K:=K)).map_mul a b
  have hadd (a b : constantBaseFrequencies K) : frequencyBase (a+b) = frequencyBase a+frequencyBase b :=
    (frequencyBaseHom (K:=K)).map_add a b
  have hsub (a b : constantBaseFrequencies K) : frequencyBase (a-b) = frequencyBase a-frequencyBase b :=
    (frequencyBaseHom (K:=K)).toAddMonoidHom.map_sub a b
  have hneg (a : constantBaseFrequencies K) : frequencyBase (-a) = -frequencyBase a :=
    (frequencyBaseHom (K:=K)).toAddMonoidHom.map_neg a
  have hD (a : constantBaseFrequencies K) : frequencyBase (D a) = 0 :=
    congrArg TrivSqZeroExt.fst (frequencyTrace_angle s a 0)
  have hAa : frequencyBase a₁ = a := by simp [a₁,κInv,hmul,frequencyBase_input,frequencyBase_ofScalar]
  have hBb : frequencyBase b₁ = 0 := by simp [b₁,σ,hmul,frequencyBase_input]
  have hCc : frequencyBase c₁ = b := by simp [c₁,κ,hmul,frequencyBase_input,frequencyBase_ofScalar]
  have hWw : frequencyBase w₁ = w := frequencyBase_ofScalar _
  have hTt : frequencyBase τ = 0 := frequencyBase_input _ _ _ _
  have hA : frequencyLinear 0 a₁ = -a*k := by
    simp [a₁,κInv,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input,frequencyBase_ofScalar]
  have hB : frequencyLinear 0 b₁ = 0 := by
    simp [b₁,σ,frequencyLinear_mul,frequencyLinear_input,frequencyBase_input]
  have hC : frequencyLinear 0 c₁ = b*k := by
    simp [c₁,κ,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input,frequencyBase_ofScalar]
  have hW : frequencyLinear 0 w₁ = 0 := frequencyLinear_ofScalar _ _
  have hT : frequencyLinear 0 τ = t := by simp [τ,frequencyLinear_input]
  have hDa : frequencyLinear 0 (D a₁) = 0 := by
    change frequencyLinear 0 (constantBaseFrequencyAngle s a₁) = 0
    rw [frequencyLinear_angle_coeff]
    simp [a₁,κInv,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input]
  have hDc : frequencyLinear 0 (D c₁) = 0 := by
    change frequencyLinear 0 (constantBaseFrequencyAngle s c₁) = 0
    rw [frequencyLinear_angle_coeff]
    simp [c₁,κ,frequencyLinear_mul,frequencyLinear_ofScalar,frequencyLinear_input]
  have hDb : frequencyLinear 0 (D b₁) = S*b := by
    change frequencyLinear 0 (constantBaseFrequencyAngle s b₁) = _
    rw [frequencyLinear_angle_coeff]
    simp only [b₁,σ,frequencyLinear_mul,frequencyBase_input,zero_mul,zero_add,hCc]
    norm_num only [Int.reduceNeg,sub_zero,zero_sub]
    rw [frequencyLinear_input,ite_eq_left rfl]
    field_simp [hs]
  have hp : P.pitch.coeff 0 = w₁ := by
    let c0 : DiskPolynomial (constantBaseFrequencies K) →+* constantBaseFrequencies K := constantCoeff
    change c0 (C w₁+C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2)) = _
    have hu : c0 uPoly = 0 := constantCoeff_X _ 0
    have hv : c0 vPoly = 0 := constantCoeff_X _ 1
    rw [c0.map_add,c0.map_mul,c0.map_add,map_pow c0,map_pow c0,hu,hv,zero_pow (by decide),
      zero_add,mul_zero,add_zero]
    exact constantCoeff_C (Fin 2) _
  obtain ⟨hU,hV⟩ := leadingPlanarEllipse_fieldLine a₁ b₁ c₁ (D a₁) (D b₁) (D c₁) w₁ 1 κ τ P.pitch hp
  let C₀ : constantBaseFrequencies K →+* DiskPolynomial (constantBaseFrequencies K) := C
  have hmC (u v : constantBaseFrequencies K) : (C (u*v) : DiskPolynomial _) = C u*C v := C₀.map_mul u v
  have haC (u v : constantBaseFrequencies K) : (C (u+v) : DiskPolynomial _) = C u+C v := C₀.map_add u v
  have hsC (u v : constantBaseFrequencies K) : (C (u-v) : DiskPolynomial _) = C u-C v := C₀.toAddMonoidHom.map_sub u v
  have hnC (u : constantBaseFrequencies K) : (C (-u) : DiskPolynomial _) = -C u := C₀.toAddMonoidHom.map_neg u
  have hU' : leadingNormal a₁ b₁ c₁ (D a₁) w₁ 1 τ =
      C (D a₁-τ*b₁)*uPoly+C (-τ*c₁-w₁*a₁)*vPoly := by
    simp only [leadingNormal,one_mul,hmC,hsC,hnC,map_one,neg_one_mul]
  have hV' : leadingBinormal a₁ b₁ c₁ (D b₁) (D c₁) w₁ 1 τ =
      C (D b₁+τ*a₁+w₁*c₁)*uPoly+C (D c₁-w₁*b₁)*vPoly := by
    simp only [leadingBinormal,one_mul,hmC,haC,hsC]
  change homogeneousComponent 1 (q.fieldLine 1 κ τ P.pitch 0) = _ at hU
  change homogeneousComponent 1 (q.fieldLine 1 κ τ P.pitch 1) = _ at hV
  rw [hU,hV,hU',hV',diskFrequencyLinear_line,diskFrequencyLinear_line]
  simp only [frequencyLinear_mul,frequencyLinear_add,frequencyLinear_sub,frequencyLinear_neg,hmul,hadd,hsub,hneg,
    hD,hAa,hBb,hCc,hWw,hTt,hA,hB,hC,hW,hT,hDa,hDb,hDc,zero_mul,mul_zero,zero_add,add_zero,sub_zero,map_zero]
  constructor <;> simp only [map_add,map_sub,map_mul,map_neg,map_zero,zero_mul,mul_zero] <;> ring

theorem diskFrequencyLinear_metric_two (e : ℤ) (D : ShapeVector (constantBaseFrequencies K))
    (hD₀ : VanishesBelow 1 (diskFrequencyBase (D 0)))
    (hD₁ : VanishesBelow 1 (diskFrequencyBase (D 1)))
    (hL₀ : VanishesBelow 1 (diskFrequencyLinear e (D 0)))
    (hL₁ : VanishesBelow 1 (diskFrequencyLinear e (D 1)))
    (hL₂ : VanishesBelow 2 (diskFrequencyLinear e (D 2))) (hD₂ : (diskFrequencyBase (D 2)).coeff 0 = 1) :
    let W := homogeneousComponent 1 (diskFrequencyBase (D 0))*homogeneousComponent 1 (diskFrequencyLinear e (D 0))+
      homogeneousComponent 1 (diskFrequencyBase (D 1))*homogeneousComponent 1 (diskFrequencyLinear e (D 1))+
      homogeneousComponent 2 (diskFrequencyLinear e (D 2))
    diskFrequencyLinear e (homogeneousComponent 2 (D ⬝ᵥ D)) = W+W := by
  intro W
  rw [diskFrequencyLinear_component]
  have he : diskFrequencyLinear e (D ⬝ᵥ D) =
      ∑ i, (diskFrequencyBase (D i)*diskFrequencyLinear e (D i)+
        diskFrequencyBase (D i)*diskFrequencyLinear e (D i)) := by
    simp only [dotProduct,map_sum (diskFrequencyLinear (K:=K) e),diskFrequencyLinear_mul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (diskFrequencyBase (D i)*diskFrequencyLinear e (D i)+·)
      (mul_comm _ _))
  rw [he,Fin.sum_univ_three]
  simp only [map_add,homogeneousComponent_mul_at_orders hD₀ hL₀,homogeneousComponent_mul_at_orders hD₁ hL₁,
    homogeneousComponent_mul_of_order hL₂,hD₂,map_one,one_mul,W]
  ring

set_option maxHeartbeats 1400000 in
theorem circularFrequencyQuadraticNormal_curvature_trace_zero
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K)
    (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let a := x.eta
    let b := a⁻¹
    let w := x.w
    diskFrequencyLinear 0 (C κ*circularFrequencyQuadraticNormal x y s k t) =
      C (-(w^2)*a^2*k+w*t)*uPoly^2+C (w^2*(2*a^2-b^2)*k-w*t)*vPoly^2 := by
  intro κ a b w
  let P := circularTargets x y constantBaseFrequencyOfScalar
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let τ := baseFrequencyInput 0 t 0 (by decide)
  let q := principalEllipse x s k t
  let z := circularFrequencyQuadraticTangent x y s k t
  let θ : DiskPolynomial (constantBaseFrequencies K) → DiskPolynomial (constantBaseFrequencies K) :=
    AddMonoidAlgebra.map (constantBaseFrequencyAngle s)
  let r := singleShapeTerm θ 2 z
  let qZ := q+r
  let D := qZ.fieldLine 1 κ τ P.pitch
  let S := -(2*w*(1-a^4)*k+2*a^2*t)
  let J := w*b^2*(S/s)/2
  let M := t-2*a^2*w*k
  let E := diskFrequencyLinear (K:=K) 0
  let B := diskFrequencyBase (K:=K)
  have hZ₀ : diskFrequencyLinear 0 z = C M*uPoly*vPoly :=
    circularFrequencyQuadraticTangent_trace_zero x y s k t hs ha (by norm_num)
  have hZr : diskFrequencyLinear (-1) z = C (-J)*uPoly^2+C J*vPoly^2 :=
    circularFrequencyQuadraticTangent_residue x y s k t
  have hQShape : q.shape 0 = C (constantBaseFrequencyOfScalar a*κInv)*uPoly := rfl
  have hQz : q.shape 2 = 0 := rfl
  have hQtz : q.toroidal 2 = 0 := rfl
  have hr : r.VanishesBelow 2 :=
    circularFrequency_single_order s 2 z (circularFrequencyQuadraticTangent_degree x y s k t)
  have hq : q.VanishesBelow 1 := leadingPlanarEllipse_order _ _ _ _ _ _
  have hqz : qZ.VanishesBelow 1 := hq.add (hr.mono (by decide))
  have hCoeffBase (i : Fin 3) : (B (D i)).coeff 0 = (![0,0,1] : Fin 3 → K) i := by
    change (diskFrequencyBase (qZ.fieldLine 1 κ τ P.pitch i)).coeff 0 = _
    rw [coeff_diskFrequencyBase,qZ.fieldLine_coeff_axis hqz 1 κ τ P.pitch]
    fin_cases i
    · exact (frequencyBaseHom (K:=K)).map_zero
    · exact (frequencyBaseHom (K:=K)).map_zero
    · change frequencyBase ((C 1 : DiskPolynomial (constantBaseFrequencies K)).coeff 0) = 1
      rw [coeff_C,ite_eq_left rfl]
      exact (frequencyBaseHom (K:=K)).map_one
  have hB0 : VanishesBelow 1 (B (D 0)) := by
    intro d hd
    rw [(Finsupp.degree_eq_zero_iff d).mp (by omega)]
    exact hCoeffBase 0
  have hB1 : VanishesBelow 1 (B (D 1)) := by
    intro d hd
    rw [(Finsupp.degree_eq_zero_iff d).mp (by omega)]
    exact hCoeffBase 1
  have hL (i : Fin 3) : VanishesBelow 1 (E (D i)) := by
    intro d hd
    rw [(Finsupp.degree_eq_zero_iff d).mp (by omega)]
    change (diskFrequencyLinear 0 (qZ.fieldLine 1 κ τ P.pitch i)).coeff 0 = 0
    rw [coeff_diskFrequencyLinear,qZ.fieldLine_coeff_axis hqz 1 κ τ P.pitch]
    fin_cases i
    · exact LinearDegreeLE.zero (-1) 0 (by decide)
    · exact LinearDegreeLE.zero (-1) 0 (by decide)
    · change frequencyLinear 0 ((C 1 : DiskPolynomial (constantBaseFrequencies K)).coeff 0) = 0
      rw [coeff_C,ite_eq_left rfl]
      exact LinearDegreeLE.one (-1) 0 (by decide)
  have hBproj (i : Fin 3) : homogeneousComponent 1 (B (D i)) =
      homogeneousComponent 1 (B (q.fieldLine 1 κ τ P.pitch i)) := by
    change homogeneousComponent 1 (B (qZ.fieldLine 1 κ τ P.pitch i)) = _
    rw [show qZ = q+r from rfl,DiskJetData.fieldLine_add,Pi.add_apply,B.map_add,map_add,
      (diskFrequencyBase_order (hr.fieldLineChange 1 κ τ P.pitch i)).homogeneousComponent_eq_zero (by decide),add_zero]
  have hLproj (i : Fin 3) : homogeneousComponent 1 (E (D i)) =
      homogeneousComponent 1 (E (q.fieldLine 1 κ τ P.pitch i)) := by
    change homogeneousComponent 1 (E (qZ.fieldLine 1 κ τ P.pitch i)) = _
    rw [show qZ = q+r from rfl,DiskJetData.fieldLine_add,Pi.add_apply,E.map_add,map_add,
      (diskFrequencyLinear_order (hr.fieldLineChange 1 κ τ P.pitch i) 0).homogeneousComponent_eq_zero (by decide),add_zero]
  obtain ⟨hB₀,hB₁⟩ := principalEllipse_base_velocity x y s k t
  obtain ⟨hL₀,hL₁⟩ := principalEllipse_velocity_trace_zero x y s k t hs
  replace hB₀ : homogeneousComponent 1 (B (D 0)) = C (-w*a)*vPoly := (hBproj 0).trans hB₀
  replace hB₁ : homogeneousComponent 1 (B (D 1)) = C (w*b)*uPoly := (hBproj 1).trans hB₁
  replace hL₀ : homogeneousComponent 1 (E (D 0)) = C (-t*b+w*a*k)*vPoly :=
    (hLproj 0).trans ((diskFrequencyLinear_component _ _ _).symm.trans hL₀)
  replace hL₁ : homogeneousComponent 1 (E (D 1)) = C (S*b+t*a+w*b*k)*uPoly :=
    (hLproj 1).trans ((diskFrequencyLinear_component _ _ _).symm.trans hL₁)
  have hF₂ : D 2 = C 1-C (κ*(constantBaseFrequencyOfScalar a*κInv))*uPoly+θ z+
      P.pitch*(uPoly*pderiv 1 z-vPoly*pderiv 0 z) := by
    change qZ.fieldLine 1 κ τ P.pitch 2 = _
    unfold DiskJetData.fieldLine DiskJetData.fieldLineChange DiskJetData.toroidalChange DiskJetData.partial
    rw [Pi.add_apply]
    change C 1+((q.toroidal 2+r.toroidal 2)-C (1*κ)*(q.shape 0+r.shape 0)+
      P.pitch*(uPoly*pderiv 1 (q.shape 2+r.shape 2)-vPoly*pderiv 0 (q.shape 2+r.shape 2))) = _
    rw [hQtz,hQz,hQShape,show r.shape 0 = 0 from rfl,show r.shape 2 = z from rfl,show r.toroidal 2 = θ z from rfl]
    simp only [one_mul,add_zero,zero_add,map_mul]
    ring
  have hκ₀ : frequencyBase κ = 1 := frequencyBase_input 1 k 0 (by decide)
  have hκ₁ : frequencyLinear 0 κ = k := by simp [κ,frequencyLinear_input]
  have hInv₀ : frequencyBase κInv = 1 := frequencyBase_input 1 (-k) 0 (by decide)
  have hInv₁ : frequencyLinear 0 κInv = -k := by simp [κInv,frequencyLinear_input]
  have hmul (a b : constantBaseFrequencies K) : frequencyBase (a*b) = frequencyBase a*frequencyBase b :=
    (frequencyBaseHom (K:=K)).map_mul a b
  have hProduct : frequencyLinear 0 (κ*(constantBaseFrequencyOfScalar a*κInv)) = 0 := by
    rw [frequencyLinear_mul,frequencyLinear_mul,hmul,hκ₀,hκ₁,hInv₀,hInv₁,frequencyLinear_ofScalar,frequencyBase_ofScalar]
    ring
  have hp : E P.pitch = 0 := by
    simpa only [E,P,RingHom.comp_id,circularTargets_map_pitch] using
      diskScalar_zero_of_map 0 (circularTargets x y (RingHom.id K)).pitch
  have hOne : E (C 1) = 0 := by
    change diskFrequencyLinear 0 (C 1) = 0
    rw [diskFrequencyLinear_scalar,LinearDegreeLE.one (-1) 0 (by decide),map_zero]
  have hP₀ : (B P.pitch).coeff 0 = w := by
    rw [coeff_diskFrequencyBase]
    have h : P.pitch.coeff 0 = constantBaseFrequencyOfScalar w := by
      let c0 : DiskPolynomial (constantBaseFrequencies K) →+* constantBaseFrequencies K := constantCoeff
      change c0 (C (constantBaseFrequencyOfScalar w)+C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2)) = _
      have hu : c0 uPoly = 0 := constantCoeff_X _ 0
      have hv : c0 vPoly = 0 := constantCoeff_X _ 1
      rw [c0.map_add,c0.map_mul,c0.map_add,map_pow c0,map_pow c0,hu,hv,zero_pow (by decide),
        zero_add,mul_zero,add_zero]
      exact constantCoeff_C (Fin 2) _
    rw [h,frequencyBase_ofScalar]
  let Z : DiskPolynomial K := C (-J)*uPoly^2+C J*vPoly^2
  let R : DiskPolynomial K := C M*uPoly^2-C M*vPoly^2
  have hRot : frequencyDiskRotation (C M*uPoly*vPoly) = R := by
    simp only [R,frequencyDiskRotation,uPoly,vPoly,pderiv_X,pderiv_C,pderiv_mul,map_add,
      Pi.single_apply,ite_true,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one]
    ring
  have hD₂ : E (D 2) = C s*Z+B P.pitch*R := by
    rw [hF₂,E.map_add,E.map_add,E.map_sub,hOne,zero_sub]
    change -diskFrequencyLinear 0 (C (κ*(constantBaseFrequencyOfScalar a*κInv))*uPoly)+
      diskFrequencyLinear 0 (θ z)+diskFrequencyLinear 0 (P.pitch*(uPoly*pderiv 1 z-vPoly*pderiv 0 z)) = _
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_X,diskFrequencyLinear_scalar,hProduct,map_zero,mul_zero,zero_mul,
      add_zero,neg_zero,zero_add,diskFrequencyLinear_angle,show (0:ℤ)-1 = -1 by decide,hZr,
      diskFrequencyLinear_mul,show diskFrequencyLinear 0 P.pitch = 0 from hp,zero_mul,add_zero,
      diskFrequencyLinear_angular,hZ₀,show uPoly*pderiv 1 (C M*uPoly*vPoly)-vPoly*pderiv 0 (C M*uPoly*vPoly) = R from hRot]
  have hu := isHomogeneous_X (R:=K) (0:Fin 2)
  have hv := isHomogeneous_X (R:=K) (1:Fin 2)
  have hZh : (C s*Z).IsHomogeneous 2 := (((hu.pow 2).C_mul _).add ((hv.pow 2).C_mul _)).C_mul _
  have hRh : R.IsHomogeneous 2 := ((hu.pow 2).C_mul _).sub ((hv.pow 2).C_mul _)
  have hL2 : VanishesBelow 2 (E (D 2)) := by
    rw [hD₂]
    exact (vanishesBelow_of_homogeneous hZh).add ((vanishesBelow_of_homogeneous hRh).mul_left _)
  have hL₂ : homogeneousComponent 2 (E (D 2)) = C s*Z+C w*R := by
    rw [hD₂,map_add,homogeneousComponent_eq_self hZh,homogeneousComponent_mul_of_order (vanishesBelow_of_homogeneous hRh),
      hP₀,homogeneousComponent_eq_self hRh]
  have hProj := diskFrequencyLinear_metric_two 0 D hB0 hB1 (hL 0) (hL 1) hL2 (hCoeffBase 2)
  let W : DiskPolynomial K := C (-w*a)*vPoly*(C (-t*b+w*a*k)*vPoly)+
    C (w*b)*uPoly*(C (S*b+t*a+w*b*k)*uPoly)+(C s*Z+C w*R)
  change E (homogeneousComponent 2 (D ⬝ᵥ D)) = _ at hProj
  rw [hB₀,hB₁,hL₀,hL₁,hL₂] at hProj
  have hMetric : diskFrequencyLinear 0 (homogeneousComponent 2 (qZ.rawMetric 1 κ τ P.pitch P.metric)) = W+W := by
    have hm₀ := congrArg CircularTargets.metric (circularTargets_map x y (RingHom.id K) constantBaseFrequencyOfScalar)
    rw [RingHom.comp_id] at hm₀
    change MvPolynomial.map constantBaseFrequencyOfScalar (circularTargets x y (RingHom.id K)).metric = P.metric at hm₀
    have hm : E P.metric = 0 := by rw [← hm₀]; exact diskScalar_zero_of_map _ _
    change E (homogeneousComponent 2 (D ⬝ᵥ D-P.metric)) = _
    rw [map_sub,E.map_sub,show E (homogeneousComponent 2 P.metric) = 0 by
      change diskFrequencyLinear 0 (homogeneousComponent 2 P.metric) = _
      rw [diskFrequencyLinear_component,show diskFrequencyLinear 0 P.metric = 0 from hm,map_zero],sub_zero]
    exact hProj
  let f := κ*(constantBaseFrequencyOfScalar (1/2:K)*κInv)
  have hf : frequencyLinear 0 f = 0 := by
    change frequencyLinear 0 (κ*(constantBaseFrequencyOfScalar (1/2:K)*κInv)) = _
    rw [frequencyLinear_mul,frequencyLinear_mul,hmul,hκ₀,hκ₁,hInv₀,hInv₁,frequencyLinear_ofScalar,frequencyBase_ofScalar]
    ring
  have hf₀ : frequencyBase f = 1/2 := by
    change frequencyBase (κ*(constantBaseFrequencyOfScalar (1/2:K)*κInv)) = _
    rw [hmul,hmul,hκ₀,hInv₀,frequencyBase_ofScalar,one_mul,mul_one]
  let G := homogeneousComponent 2 (qZ.rawMetric 1 κ τ P.pitch P.metric)
  have hPoly : C κ*circularFrequencyQuadraticNormal x y s k t = G*C f := by
    change C κ*(G*C (constantBaseFrequencyOfScalar (1/2:K)*κInv)) = _
    simp only [f,map_mul]
    ring
  rw [hPoly,diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hf,hf₀,map_zero,mul_zero,zero_add,
    show diskFrequencyLinear 0 G = W+W from hMetric]
  have hHalf : (C (1/2:K) : DiskPolynomial K)*(1+1) = 1 := by
    rw [show (1+1:DiskPolynomial K) = 2 by ring,← map_ofNat C 2,← map_mul,div_mul_cancel₀ _ (by norm_num),map_one]
  have hW : (C (1/2:K) : DiskPolynomial K)*(W+W) = W := by linear_combination W*hHalf
  rw [mul_comm (W+W),hW]
  have hU : (w*b)*(S*b+t*a+w*b*k)-s*J+w*M = -(w^2)*a^2*k+w*t := by
    dsimp [a,b,w,S,J,M]
    field_simp [ha,hs]
    ring
  have hV : (-w*a)*(-t*b+w*a*k)+s*J-w*M = w^2*(2*a^2-b^2)*k-w*t := by
    dsimp [a,b,w,S,J,M]
    field_simp [ha,hs]
    ring
  have HU := congrArg (C (σ:=Fin 2)) hU
  have HV := congrArg (C (σ:=Fin 2)) hV
  simp only [W,Z,R,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] at HU HV ⊢
  linear_combination (uPoly : DiskPolynomial K)^2*HU+vPoly^2*HV

end

end GarrenBoozer.Generic
