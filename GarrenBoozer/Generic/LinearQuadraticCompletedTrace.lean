import GarrenBoozer.Generic.LinearQuadraticCovariantScalars

/-! Exponent-one changes of the separate quadratic covariants under the
retained free binormal quadratic. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 700000 in
theorem circularFrequencyQuadraticCompleted_covariant_trace_one_shift
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let P := circularTargets x y constantBaseFrequencyOfScalar
    let κ := baseFrequencyInput 1 k 0 (by decide)
    let τ := baseFrequencyInput 0 t 0 (by decide)
    let q := circularFrequencyQuadraticCompleted x y s k t
    let h := circularFrequencyQuadraticFree x y s k t
    let b := x.eta⁻¹
    let w := x.w
    diskFrequencyLinear 1 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantU 0)) =
      circularFrequencyQuadraticCovariantTraceOne x y s k t 0+
      C (2*w*b*frequencyLinear 1 h)*uPoly^2+C (2*s*b*k*frequencyBase h)*uPoly*vPoly ∧
    diskFrequencyLinear 1 (homogeneousComponent 2 (q.rawCovariant 1 κ τ P.pitch P.covariantV 1)) =
      circularFrequencyQuadraticCovariantTraceOne x y s k t 1+
      C (b*s*frequencyLinear 0 h)*uPoly^2-C (2*w*b*frequencyLinear 1 h)*uPoly*vPoly := by
  intro P κ τ q h b w
  let a := x.eta
  let κInv := baseFrequencyInput 1 (-k) 0 (by decide)
  let ζ := baseFrequencyInput 0 (-(2*w*(1-a^4)*k+2*a^2*t)/s) (-1) (by decide)
  let a₁ := constantBaseFrequencyOfScalar a*κInv
  let c₁ := κ*constantBaseFrequencyOfScalar b
  let b₁ := ζ*c₁
  let w₁ := constantBaseFrequencyOfScalar w
  let D := constantBaseFrequencyAngle s
  let θ := AddMonoidAlgebra.map D (M := Fin 2 →₀ ℕ)
  let q₁ := principalEllipse x s k t
  let q₂ := circularFrequencyQuadraticParticular x y s k t
  let rz := singleShapeTerm θ 2 (circularFrequencyQuadraticTangent x y s k t)
  let rx := singleShapeTerm θ 0 (circularFrequencyQuadraticNormal x y s k t)
  let ry := singleShapeTerm θ 1 (circularFrequencyQuadraticBinormal x y s k t)
  let r := (rz+rx)+ry
  let E := diskFrequencyLinear (K:=K) 1
  let B := diskFrequencyBase (K:=K)
  have hQr : q₂ = q₁+r := by
    change ((q₁+rz)+rx)+ry = q₁+((rz+rx)+ry)
    simp only [DiskJetData.add_assoc]
  have hR : r.VanishesBelow 2 :=
    ((circularFrequency_single_order s 2 _ (circularFrequencyQuadraticTangent_degree x y s k t)).add
      (circularFrequency_single_order s 0 _ (circularFrequencyQuadraticNormal_degree x y s k t))).add
      (circularFrequency_single_order s 1 _ (circularFrequencyQuadraticBinormal_degree x y s k t))
  have hU₀ : (q₂.partial 0 0).coeff 0 = a₁ := by
    rw [hQr,DiskJetData.partial_axis_add hR]
    change (pderiv 0 (C a₁*uPoly)).coeff 0 = _
    simp [uPoly,pderiv_X]
  have hU₁ : (q₂.partial 0 1).coeff 0 = b₁ := by
    rw [hQr,DiskJetData.partial_axis_add hR]
    change (pderiv 0 (C b₁*uPoly+C c₁*vPoly)).coeff 0 = _
    simp [uPoly,vPoly,pderiv_X]
  have hV₀ : (q₂.partial 1 0).coeff 0 = 0 := by
    rw [hQr,DiskJetData.partial_axis_add hR]
    change (pderiv 1 (C a₁*uPoly)).coeff 0 = _
    simp [uPoly,pderiv_X]
  have hV₁ : (q₂.partial 1 1).coeff 0 = c₁ := by
    rw [hQr,DiskJetData.partial_axis_add hR]
    change (pderiv 1 (C b₁*uPoly+C c₁*vPoly)).coeff 0 = _
    simp [uPoly,vPoly,pderiv_X]
  have hPitch : P.pitch.coeff 0 = w₁ := by
    let c₀ : DiskPolynomial (constantBaseFrequencies K) →+* constantBaseFrequencies K := constantCoeff
    change c₀ (C w₁+C (constantBaseFrequencyOfScalar y.shear)*(uPoly^2+vPoly^2)) = _
    have hu : c₀ uPoly = 0 := constantCoeff_X _ 0
    have hv : c₀ vPoly = 0 := constantCoeff_X _ 1
    rw [c₀.map_add,c₀.map_mul,c₀.map_add,map_pow c₀,map_pow c₀,hu,hv,zero_pow (by decide),zero_add,mul_zero,add_zero]
    exact constantCoeff_C (Fin 2) _
  let p := D b₁+τ*a₁+w₁*c₁
  let e := D c₁-w₁*b₁
  have hD : homogeneousComponent 1 (q₂.fieldLine 1 κ τ P.pitch 1) = C p*uPoly+C e*vPoly := by
    rw [hQr,DiskJetData.fieldLine_add,Pi.add_apply,map_add,
      (hR.fieldLineChange 1 κ τ P.pitch 1).homogeneousComponent_eq_zero (by decide),add_zero]
    have hh := (leadingPlanarEllipse_fieldLine a₁ b₁ c₁ (D a₁) (D b₁) (D c₁) w₁ 1 κ τ P.pitch hPitch).2
    rw [show q₁ = leadingPlanarEllipse a₁ b₁ c₁ (D a₁) (D b₁) (D c₁) from rfl]
    simpa only [leadingBinormal,one_mul,p,e] using hh
  obtain ⟨hAU,hCV⟩ := rawCovariants_freeBinormal q₂ 0 a₁ b₁ c₁ (D c₁) w₁ h (D h) p 1 κ τ
    P.pitch P.covariantU P.covariantV hPitch hU₀ hU₁ hV₀ hV₁ hD
  have hm (u v : constantBaseFrequencies K) : frequencyBase (u*v) = frequencyBase u*frequencyBase v :=
    (frequencyBaseHom (K:=K)).map_mul u v
  have hadd (u v : constantBaseFrequencies K) : frequencyBase (u+v) = frequencyBase u+frequencyBase v :=
    (frequencyBaseHom (K:=K)).map_add u v
  have hsub (u v : constantBaseFrequencies K) : frequencyBase (u-v) = frequencyBase u-frequencyBase v :=
    (frequencyBaseHom (K:=K)).toAddMonoidHom.map_sub u v
  have hD₀ (u : constantBaseFrequencies K) : frequencyBase (D u) = 0 :=
    congrArg TrivSqZeroExt.fst (frequencyTrace_angle s u 1)
  have hD₁ (u : constantBaseFrequencies K) : frequencyLinear 1 (D u) = s*frequencyLinear 0 u :=
    congrArg TrivSqZeroExt.snd (frequencyTrace_angle s u 1)
  have hτ₀ : frequencyBase τ = 0 := frequencyBase_input _ _ _ _
  have hτ₁ : frequencyLinear 1 τ = 0 := by simp [τ,frequencyLinear_input]
  have hB₀ : frequencyBase b₁ = 0 := by simp [b₁,ζ,hm,frequencyBase_input]
  have hB₁ : frequencyLinear 1 b₁ = 0 := by
    simp [b₁,ζ,c₁,κ,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar,frequencyBase_input]
  have hBz : frequencyLinear 0 b₁ = 0 := by
    simp [b₁,ζ,frequencyLinear_mul,frequencyLinear_input,frequencyBase_input]
  have hC₀ : frequencyBase c₁ = b := by simp [c₁,κ,hm,frequencyBase_input,frequencyBase_ofScalar]
  have hC₁ : frequencyLinear 1 c₁ = 0 := by simp [c₁,κ,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar]
  have hCz : frequencyLinear 0 c₁ = b*k := by simp [c₁,κ,frequencyLinear_mul,frequencyLinear_input,frequencyLinear_ofScalar,frequencyBase_ofScalar]
  have hW₀ : frequencyBase w₁ = w := frequencyBase_ofScalar _
  have hW₁ : frequencyLinear 1 w₁ = 0 := frequencyLinear_ofScalar _ _
  have hp₀ : frequencyBase p = w*b := by
    simp only [p,hadd,hm,hD₀,hτ₀,hC₀,hW₀,zero_mul,zero_add]
  have hp₁ : frequencyLinear 1 p = 0 := by
    simp only [p,frequencyLinear_add,frequencyLinear_mul,hD₁,hBz,hτ₀,hτ₁,hC₁,hW₁,mul_zero,zero_mul,zero_add]
  have he₀ : frequencyBase e = 0 := by simp only [e,hsub,hm,hD₀,hB₀,mul_zero,sub_zero]
  have he₁ : frequencyLinear 1 e = s*b*k := by
    simp only [e,frequencyLinear_sub,hD₁,hCz,frequencyLinear_mul,hB₁,hW₁,mul_zero,add_zero,sub_zero]
    ring
  have h2₀ : frequencyBase (2:constantBaseFrequencies K) = 2 := map_ofNat (frequencyBaseHom (K:=K)) 2
  have h2₁ : frequencyLinear 1 (2:constantBaseFrequencies K) = 0 := LinearDegreeLE.nat 0 2 1 (by decide)
  have hMonU (r : constantBaseFrequencies K) : E (C r*uPoly^2) = C (frequencyLinear 1 r)*uPoly^2 := by
    have hB : B (uPoly^2) = uPoly^2 := by
      change diskFrequencyBase ((MvPolynomial.X 0)^2 : DiskPolynomial (constantBaseFrequencies K)) = _
      rw [map_pow,diskFrequencyBase_X] <;> rfl
    have hP : E (uPoly^2) = 0 := by
      change diskFrequencyLinear 1 (uPoly^2) = 0
      simp only [pow_two,diskFrequencyLinear_mul,uPoly,diskFrequencyLinear_X,zero_mul,mul_zero,add_zero]
    change diskFrequencyLinear 1 (C r*uPoly^2) = _
    rw [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,show diskFrequencyLinear 1 (uPoly^2) = 0 from hP,
      show diskFrequencyBase (uPoly^2) = uPoly^2 from hB,mul_zero,zero_add]
  have hMonUV (r : constantBaseFrequencies K) : E (C r*uPoly*vPoly) = C (frequencyLinear 1 r)*uPoly*vPoly := by
    change diskFrequencyLinear 1 (C r*uPoly*vPoly) = _
    simp only [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,uPoly,vPoly,
      diskFrequencyLinear_X,diskFrequencyBase_X,zero_mul,mul_zero,zero_add,add_zero]
  have hZeroProd (r : constantBaseFrequencies K) (hr₀ : frequencyBase r = 0) (hr₁ : frequencyLinear 1 r = 0)
      (W : DiskPolynomial (constantBaseFrequencies K)) : E (C r*W) = 0 := by
    change diskFrequencyLinear 1 (C r*W) = _
    simp only [diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,hr₀,hr₁,map_zero,zero_mul,zero_add]
  let T : DiskPolynomial (constantBaseFrequencies K) := C (D h)*uPoly^2-C (2*w₁*h)*uPoly*vPoly
  have hFreeA : (freeBinormalShift 0 b₁ c₁ (D c₁) w₁ h (D h) p).1 =
      C b₁*T+C ((2*h)*p)*uPoly^2+C ((2*h)*e)*uPoly*vPoly := by
    simp only [freeBinormalShift,Nat.zero_add,Nat.cast_ofNat,pow_one]
    change C b₁*T+C ((2:constantBaseFrequencies K)*h)*uPoly*(C p*uPoly+C e*vPoly) = _
    simp only [map_mul,pow_two]
    ring
  have hFreeC : (freeBinormalShift 0 b₁ c₁ (D c₁) w₁ h (D h) p).2 =
      C (c₁*D h)*uPoly^2-C (c₁*(2*w₁*h))*uPoly*vPoly := by
    simp only [freeBinormalShift,Nat.zero_add,Nat.cast_ofNat,pow_one]
    change C c₁*T = _
    simp only [T,map_mul]
    ring
  have hUshift : E ((freeBinormalShift 0 b₁ c₁ (D c₁) w₁ h (D h) p).1-
      C a₁*C (1*τ)*(C h*uPoly^2)) =
      C (2*w*b*frequencyLinear 1 h)*uPoly^2+C (2*s*b*k*frequencyBase h)*uPoly*vPoly := by
    have hτPoly : C a₁*C (1*τ)*(C h*uPoly^2) = C τ*(C a₁*(C h*uPoly^2)) := by rw [one_mul,mul_comm (C a₁),mul_assoc]
    have hUscalar : frequencyLinear 1 ((2*h)*p) = 2*w*b*frequencyLinear 1 h := by
      simp only [frequencyLinear_mul,h2₀,h2₁,hp₀,hp₁,mul_zero,zero_add,add_zero]
      ring
    have hUVscalar : frequencyLinear 1 ((2*h)*e) = 2*s*b*k*frequencyBase h := by
      simp only [frequencyLinear_mul,hm,h2₀,h2₁,he₀,he₁,mul_zero,zero_mul,zero_add,add_zero]
      ring
    rw [hFreeA,hτPoly,E.map_sub,E.map_add,E.map_add,hZeroProd b₁ hB₀ hB₁,
      hZeroProd τ hτ₀ hτ₁,zero_add,sub_zero,hMonU,hMonUV,hUscalar,hUVscalar]
  have hVshift : E ((freeBinormalShift 0 b₁ c₁ (D c₁) w₁ h (D h) p).2) =
      C (b*s*frequencyLinear 0 h)*uPoly^2-C (2*w*b*frequencyLinear 1 h)*uPoly*vPoly := by
    have hUscalar : frequencyLinear 1 (c₁*D h) = b*s*frequencyLinear 0 h := by
      rw [frequencyLinear_mul,hC₀,hC₁,hD₁,mul_zero,add_zero,mul_assoc]
    have hUVscalar : frequencyLinear 1 (c₁*(2*w₁*h)) = 2*w*b*frequencyLinear 1 h := by
      simp only [frequencyLinear_mul,hm,hC₀,hC₁,h2₀,h2₁,hW₀,hW₁,zero_mul,mul_zero,add_zero,zero_add]
      ring
    rw [hFreeC,E.map_sub,hMonU,hMonUV,hUscalar,hUVscalar]
  have hA := circularFrequencyQuadraticRawCovariant_trace_one x y s k t hs ha 0
  have hC := circularFrequencyQuadraticRawCovariant_trace_one x y s k t hs ha 1
  have hA' : E (homogeneousComponent 2 (q₂.rawCovariant 1 κ τ P.pitch P.covariantU 0)) = _ := hA
  have hC' : E (homogeneousComponent 2 (q₂.rawCovariant 1 κ τ P.pitch P.covariantV 1)) = _ := hC
  constructor
  · change E (homogeneousComponent 2 ((q₂+freeBinormalData 0 h (D h)).rawCovariant 1 κ τ P.pitch P.covariantU 0)) = _
    rw [hAU,E.map_sub,E.map_add,hA']
    rw [E.map_sub] at hUshift
    rw [add_sub_assoc,hUshift]
    ring
  · change E (homogeneousComponent 2 ((q₂+freeBinormalData 0 h (D h)).rawCovariant 1 κ τ P.pitch P.covariantV 1)) = _
    rw [hCV,E.map_add,hC',hVshift]
    ring

theorem circularFrequencyQuadraticCompleted_trace_two
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) (hs : s ≠ 0) (ha : x.eta ≠ 0) :
    let q := circularFrequencyQuadraticCompleted x y s k t
    let a := x.eta
    let b := a⁻¹
    let M := s*(t-2*a^2*x.w*k)
    let N := -b^2*M/2
    let h₁ := frequencyLinear 1 (circularFrequencyQuadraticFree x y s k t)
    (∀ i : Fin 3, diskFrequencyLinear 2 (q.shape i) =
      ![C (s^2*k*a^2/2)*uPoly^2-C (s^2*k*b^2/2)*vPoly^2,C (-s^2*k)*uPoly*vPoly,0] i) ∧
    diskFrequencyLinear 2 (q.toroidal 0) = C (s*M)*uPoly*vPoly ∧
    diskFrequencyLinear 2 (q.toroidal 1) = C (s*N)*vPoly^2+C (s*h₁)*uPoly^2 ∧
    diskFrequencyLinear 2 (q.toroidal 2) = C (s^2*k*a^2/2)*uPoly^2-C (s^2*k*b^2/2)*vPoly^2 := by
  intro q a b M N h₁
  let q₁ := principalEllipse x s k t
  let Z := circularFrequencyQuadraticTangent x y s k t
  let X := circularFrequencyQuadraticNormal x y s k t
  let Y := circularFrequencyQuadraticBinormal x y s k t
  let h := circularFrequencyQuadraticFree x y s k t
  let D := constantBaseFrequencyAngle s
  let θ := AddMonoidAlgebra.map D (M := Fin 2 →₀ ℕ)
  let rz := singleShapeTerm θ 2 Z
  let rx := singleShapeTerm θ 0 X
  let ry := singleShapeTerm θ 1 Y
  let rf := freeBinormalData 0 h (D h)
  let E := diskFrequencyLinear (K:=K) 2
  have h2 : (2:K) ≠ 0 := by norm_num
  obtain ⟨hShape,hTorU,hTorV,hTorZ⟩ := principalEllipse_trace x s k t 2 (by decide)
  have hTor (i : Fin 3) : E (q₁.toroidal i) = 0 := by
    have hne : (2:ℤ) ≠ 1 := by decide
    fin_cases i
    · change diskFrequencyLinear 2 (q₁.toroidal 0) = 0
      simpa only [hne,ite_false,map_zero,zero_mul] using hTorU
    · change diskFrequencyLinear 2 (q₁.toroidal 1) = 0
      simpa only [hne,ite_false,map_zero,zero_mul] using hTorV
    · exact hTorZ
  have hFree : frequencyLinear 2 h = 0 := circularFrequencyQuadraticFree_degree x y s k t hs ha h2 2 (by decide)
  have hMon (r : constantBaseFrequencies K) : E (C r*uPoly^2) = C (frequencyLinear 2 r)*uPoly^2 := by
    change diskFrequencyLinear 2 (C r*uPoly^2) = _
    simp only [pow_two,diskFrequencyLinear_mul,diskFrequencyLinear_scalar,diskFrequencyBase_C,uPoly,diskFrequencyLinear_X,
      diskFrequencyBase_X,zero_mul,mul_zero,zero_add,add_zero]
    rw [map_mul,diskFrequencyBase_X]
  have hRf (i : Fin 3) : E (rf.shape i) = 0 := by
    fin_cases i
    · exact E.map_zero
    · change E (C h*uPoly^2) = _
      rw [hMon,hFree,map_zero,zero_mul]
    · exact E.map_zero
  have hS : q.shape = q₁.shape+rz.shape+rx.shape+ry.shape+rf.shape := rfl
  have hT : q.toroidal = q₁.toroidal+rz.toroidal+rx.toroidal+ry.toroidal+rf.toroidal := rfl
  have hZ₁ : diskFrequencyLinear 1 Z = C (s*k*a^2/2)*uPoly^2-C (s*k*b^2/2)*vPoly^2 := by
    simpa only [Z,a,b,ite_true] using circularFrequencyQuadraticTangent_trace x y s k t 1 (by decide)
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · change E (q.shape i) = _
    rw [hS,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,E.map_add,
      hRf,show E (q₁.shape i) = 0 from hShape i,zero_add,add_zero]
    fin_cases i
    · change E 0+diskFrequencyLinear 2 X+E 0 = _
      rw [E.map_zero,zero_add,add_zero]
      change diskFrequencyLinear 2 X = C (s^2*k*a^2/2)*uPoly^2-C (s^2*k*b^2/2)*vPoly^2
      simpa only [X,a,b,ite_true] using circularFrequencyQuadraticNormal_trace x y s k t 2 (by decide)
    · change E 0+E 0+diskFrequencyLinear 2 Y = _
      rw [E.map_zero,zero_add,zero_add]
      change diskFrequencyLinear 2 Y = C (-s^2*k)*uPoly*vPoly
      simpa only [Y,ite_true] using circularFrequencyQuadraticBinormal_trace x y s k t 2 (by decide) ha h2
    · change diskFrequencyLinear 2 Z+E 0+E 0 = _
      rw [E.map_zero,add_zero,add_zero]
      change diskFrequencyLinear 2 Z = 0
      simpa only [Z,show (2:ℤ) ≠ 1 by decide,ite_false,map_zero,zero_mul,sub_zero] using
        circularFrequencyQuadraticTangent_trace x y s k t 2 (by decide)
  · change E (q.toroidal 0) = _
    rw [hT,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,E.map_add,hTor,zero_add]
    change E 0+diskFrequencyLinear 2 (θ X)+E 0+E 0 = _
    rw [E.map_zero,zero_add,add_zero,add_zero,diskFrequencyLinear_angle,
      show (2:ℤ)-1=1 by decide,circularFrequencyQuadraticNormal_trace_one x y s k t hs ha h2]
    rw [show C (s*M) = (C s:DiskPolynomial K)*C M from map_mul C s M]
    ring
  · change E (q.toroidal 1) = _
    rw [hT,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,E.map_add,hTor,zero_add]
    change E 0+E 0+diskFrequencyLinear 2 (θ Y)+E (C (D h)*uPoly^2) = _
    rw [E.map_zero,zero_add,zero_add,diskFrequencyLinear_angle,show (2:ℤ)-1=1 by decide,
      circularFrequencyQuadraticBinormal_trace_one x y s k t hs ha h2,hMon,frequencyLinear_angle_trace,
      show (2:ℤ)-1=1 by decide,show C (s*N) = (C s:DiskPolynomial K)*C N from map_mul C s N]
    ring
  · change E (q.toroidal 2) = _
    rw [hT,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,E.map_add,E.map_add,E.map_add,E.map_add,hTor,zero_add]
    change diskFrequencyLinear 2 (θ Z)+E 0+E 0+E 0 = _
    rw [E.map_zero,add_zero,add_zero,add_zero,diskFrequencyLinear_angle,show (2:ℤ)-1=1 by decide,hZ₁]
    simp only [div_eq_mul_inv,map_mul,map_sub,map_pow,map_ofNat]
    ring

theorem circularFrequencyQuadraticCompleted_base_shape_two
    (x : CircularParameters K) (y : CircularCompletion K) (s k t : K) :
    let q := circularFrequencyQuadraticCompleted x y s k t
    let X := circularFrequencyQuadraticNormal x y s k t
    let Y := circularFrequencyQuadraticBinormal x y s k t
    let h := circularFrequencyQuadraticFree x y s k t
    homogeneousComponent 2 (diskFrequencyBase (q.shape 0)) = diskFrequencyBase X ∧
    homogeneousComponent 2 (diskFrequencyBase (q.shape 1)) = diskFrequencyBase Y+C (frequencyBase h)*uPoly^2 := by
  intro q X Y h
  let q₁ := principalEllipse x s k t
  let L := diskFrequencyBase (K:=K)
  have hS₀ : q.shape 0 = q₁.shape 0+X := by
    change q₁.shape 0+0+X+0+0 = _
    simp
  have hS₁ : q.shape 1 = q₁.shape 1+Y+C h*uPoly^2 := by
    change q₁.shape 1+0+0+Y+C h*uPoly^(0+2) = _
    simp
  have hX : (L X).IsHomogeneous 2 := (circularFrequencyQuadraticNormal_degree x y s k t).map (frequencyBaseHom (K:=K))
  have hY : (L Y).IsHomogeneous 2 := (circularFrequencyQuadraticBinormal_degree x y s k t).map (frequencyBaseHom (K:=K))
  obtain ⟨hU,hV,_⟩ := principalEllipse_base x s k t
  have hu := isHomogeneous_X (R:=K) (0:Fin 2)
  have hv := isHomogeneous_X (R:=K) (1:Fin 2)
  have hStop {p : DiskPolynomial K} (hp : p.IsHomogeneous 1) : homogeneousComponent 2 p = 0 :=
    homogeneousComponent_eq_zero 2 _ (hp.totalDegree_le.trans_lt (by decide))
  constructor
  · change homogeneousComponent 2 (L (q.shape 0)) = L X
    rw [hS₀,L.map_add,show L (q₁.shape 0) = C x.eta*uPoly from hU,map_add,hStop (hu.C_mul x.eta),
      homogeneousComponent_eq_self hX,zero_add]
  · change homogeneousComponent 2 (L (q.shape 1)) = L Y+C (frequencyBase h)*uPoly^2
    rw [hS₁,L.map_add,L.map_add,show L (q₁.shape 1) = C x.eta⁻¹*vPoly from hV,map_add,map_add,
      hStop (hv.C_mul x.eta⁻¹),homogeneousComponent_eq_self hY,zero_add,L.map_mul,map_pow L,
      show L uPoly = uPoly from diskFrequencyBase_X 0,show L (C h) = C (frequencyBase h) from diskFrequencyBase_C h,
      homogeneousComponent_eq_self ((hu.pow 2).C_mul (frequencyBase h))]

end

end GarrenBoozer.Generic
