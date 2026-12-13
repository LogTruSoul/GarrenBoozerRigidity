import GarrenBoozer.Generic.LinearMinorSupport

/-! The transverse curl in a form involving only derivatives of field-line
velocity and shape. Commutation of the two formal derivatives eliminates
all second shape derivatives. -/

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial Matrix

noncomputable section

variable {K : Type*} [CommRing K]

theorem transverseCurl_velocityPairing (D X : ShapeVector K) :
    transverseCurl (D ⬝ᵥ (fun i => pderiv 0 (X i)))
      (D ⬝ᵥ (fun i => pderiv 1 (X i))) =
    ∑ i, (pderiv 0 (D i) * pderiv 1 (X i) - pderiv 1 (D i) * pderiv 0 (X i)) := by
  simp only [transverseCurl, dotProduct, map_sum, pderiv_mul, ← Finset.sum_sub_distrib,
    pderiv_comm (0 : Fin 2) 1]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem diskCurl_homogeneous_velocityPairing (q : DiskJetData K) (n : ℕ)
    (L κ τ : K) (pitch rhsU rhsV : DiskPolynomial K) :
    let D := q.fieldLine L κ τ pitch
    q.curlRow (n + 1) L κ τ pitch rhsU rhsV =
      homogeneousComponent n ((∑ i, (pderiv 0 (D i) * pderiv 1 (q.shape i) -
        pderiv 1 (D i) * pderiv 0 (q.shape i))) - transverseCurl rhsU rhsV) := by
  intro D
  rw [DiskJetData.curlRow, transverseCurl, ← homogeneousComponent_pderiv, ← homogeneousComponent_pderiv, ← map_sub]
  congr 1
  change pderiv 0 ((D ⬝ᵥ (fun i => pderiv 1 (q.shape i))) - rhsV) -
    pderiv 1 ((D ⬝ᵥ (fun i => pderiv 0 (q.shape i))) - rhsU) = _
  rw [← transverseCurl_velocityPairing]
  simp only [transverseCurl, map_sub]
  ring

private theorem homogeneousComponent_one_mul (p q : DiskPolynomial K) :
    homogeneousComponent 1 (p*q) = C (p.coeff 0)*homogeneousComponent 1 q+
      C (q.coeff 0)*homogeneousComponent 1 p := by
  have hq : VanishesBelow 1 (q-C (q.coeff 0)) := by
    intro d hd
    obtain rfl := (Finsupp.degree_eq_zero_iff d).mp (by omega : d.degree = 0)
    simp
  have hC : homogeneousComponent 1 (C (q.coeff 0) : DiskPolynomial K) = 0 :=
    homogeneousComponent_eq_zero 1 _ (by rw [totalDegree_C]; decide)
  have h := homogeneousComponent_mul_of_order (p := p) hq
  rw [mul_sub,map_sub,map_sub,hC,sub_zero,mul_comm p (C (q.coeff 0)),homogeneousComponent_C_mul] at h
  linear_combination h

/-- The quadratic component of a product only uses the constant, linear,
and quadratic components of the factors. -/
theorem homogeneousComponent_two_mul (p q : DiskPolynomial K) :
    homogeneousComponent 2 (p*q) = C (p.coeff 0)*homogeneousComponent 2 q+
      homogeneousComponent 1 p*homogeneousComponent 1 q+C (q.coeff 0)*homogeneousComponent 2 p := by
  let p₁ := p-C (p.coeff 0)
  let q₁ := q-C (q.coeff 0)
  have h₁ (r : DiskPolynomial K) : VanishesBelow 1 (r-C (r.coeff 0)) := by
    intro d hd
    obtain rfl := (Finsupp.degree_eq_zero_iff d).mp (by omega : d.degree = 0)
    simp
  have hp₂ : VanishesBelow 2 (p₁-homogeneousComponent 1 p) := by
    intro d hd
    by_cases hd₀ : d.degree = 0
    · obtain rfl := (Finsupp.degree_eq_zero_iff d).mp hd₀
      simp [p₁,coeff_homogeneousComponent]
    · have hd₁ : d.degree = 1 := by omega
      have hne : d ≠ 0 := fun h => hd₀ (h ▸ by simp)
      simp [p₁,coeff_homogeneousComponent,hd₁,Ne.symm hne]
  have hDrop (r : K) (n : ℕ) (hn : 0 < n) : homogeneousComponent n (C r : DiskPolynomial K) = 0 :=
    homogeneousComponent_eq_zero n _ (by rwa [totalDegree_C])
  have hMul : homogeneousComponent 2 (p₁*q₁) = homogeneousComponent 1 p*homogeneousComponent 1 q := by
    have hOrd : VanishesBelow 3 ((p₁-homogeneousComponent 1 p)*q₁) := hp₂.mul (h₁ q)
    have he : p₁*q₁ = (p₁-homogeneousComponent 1 p)*q₁+homogeneousComponent 1 p*q₁ := by ring
    rw [he,map_add,hOrd.homogeneousComponent_eq_zero (by decide : 2 < 3),zero_add]
    rw [mul_comm,homogeneousComponent_mul_of_homogeneous (n:=1) (homogeneousComponent_isHomogeneous 1 p)]
    rw [show q₁ = q-C (q.coeff 0) from rfl,map_sub,hDrop _ 1 (by decide),sub_zero,mul_comm]
  change homogeneousComponent 2 ((p-C (p.coeff 0))*(q-C (q.coeff 0))) = _ at hMul
  rw [mul_sub,sub_mul,sub_mul,map_sub,map_sub,map_sub,homogeneousComponent_C_mul,
    mul_comm p (C (q.coeff 0)),homogeneousComponent_C_mul,← map_mul C,hDrop _ 2 (by decide),sub_zero] at hMul
  linear_combination hMul

theorem homogeneousComponent_mul_of_orders {p q : DiskPolynomial K} {m n : ℕ}
    (hp : VanishesBelow m p) (hq : VanishesBelow n q) :
    homogeneousComponent (m+n) (p*q) = homogeneousComponent m p*homogeneousComponent n q := by
  have hSplit {j : ℕ} {r : DiskPolynomial K} (hr : VanishesBelow j r) :
      VanishesBelow (j+1) (r-homogeneousComponent j r) := by
    intro d hd
    by_cases he : d.degree=j
    · simp only [coeff_sub,coeff_homogeneousComponent,ite_eq_left he,sub_self]
    · simp only [coeff_sub,coeff_homogeneousComponent,ite_eq_right he,sub_zero]
      exact hr d (by omega)
  have he : p*q = homogeneousComponent m p*homogeneousComponent n q+
      (p-homogeneousComponent m p)*q+homogeneousComponent m p*(q-homogeneousComponent n q) := by ring
  have hL : VanishesBelow (m+n+1) ((p-homogeneousComponent m p)*q) := by
    simpa only [Nat.add_right_comm] using (hSplit hp).mul hq
  have hR : VanishesBelow (m+n+1) (homogeneousComponent m p*(q-homogeneousComponent n q)) := by
    simpa only [Nat.add_assoc] using (vanishesBelow_of_homogeneous (homogeneousComponent_isHomogeneous m p)).mul (hSplit hq)
  rw [he,map_add,map_add,hL.homogeneousComponent_eq_zero (by omega),hR.homogeneousComponent_eq_zero (by omega),
    add_zero,add_zero,homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous m p).mul (homogeneousComponent_isHomogeneous n q))]

/-- The linear coefficient of the transverse curl is obtained from only
the linear and quadratic parts of the velocity and shape. -/
theorem transverseCurl_velocityPairing_one (D X : ShapeVector K) :
    homogeneousComponent 1
      (transverseCurl (D ⬝ᵥ (fun i => pderiv 0 (X i))) (D ⬝ᵥ (fun i => pderiv 1 (X i)))) =
    ∑ i, (C ((pderiv 0 (D i)).coeff 0) * pderiv 1 (homogeneousComponent 2 (X i)) +
      C ((pderiv 1 (X i)).coeff 0) * pderiv 0 (homogeneousComponent 2 (D i)) -
      (C ((pderiv 1 (D i)).coeff 0) * pderiv 0 (homogeneousComponent 2 (X i)) +
      C ((pderiv 0 (X i)).coeff 0) * pderiv 1 (homogeneousComponent 2 (D i)))) := by
  simp only [transverseCurl_velocityPairing,map_sum,map_sub,homogeneousComponent_one_mul,
    homogeneousComponent_pderiv,Nat.reduceAdd]

/-- In the normal step, the linear Jacobian can be read off without
expanding any term of transverse degree two. -/
theorem planarQuadratic_rawJacobian_one (a b c a' b' c' κ τ : K)
    (θ : DiskPolynomial K → DiskPolynomial K) (X rhs : DiskPolynomial K)
    (hX : X.IsHomogeneous 2) :
    let q := leadingPlanarEllipse a b c a' b' c'+singleShapeTerm θ 0 X
    homogeneousComponent 1 (q.rawJacobian 1 κ τ rhs) =
      C c*pderiv 0 X-C b*pderiv 1 X-C (a*c*κ*a)*uPoly-homogeneousComponent 1 rhs := by
  intro q
  let U := q.partial 0
  let V := q.partial 1
  let Φ := q.toroidalTangent 1 κ τ
  have hX₀ : q.shape 0 = C a*uPoly+X := by
    change C a*uPoly+(Pi.single 0 X : ShapeVector K) 0 = _
    rw [Pi.single_eq_same]
  have hX₁ : q.shape 1 = C b*uPoly+C c*vPoly := by
    change (C b*uPoly+C c*vPoly)+(Pi.single 0 X : ShapeVector K) 1 = _
    rw [Pi.single_eq_of_ne (by decide : (1:Fin 3) ≠ 0),add_zero]
  have hX₂ : q.shape 2 = 0 := by
    change (0 : DiskPolynomial K)+(Pi.single 0 X : ShapeVector K) 2 = _
    rw [Pi.single_eq_of_ne (by decide : (2:Fin 3) ≠ 0),zero_add]
  have hTor₂ : q.toroidal 2 = 0 := by
    change (0 : DiskPolynomial K)+(Pi.single 0 (θ X) : ShapeVector K) 2 = _
    rw [Pi.single_eq_of_ne (by decide : (2:Fin 3) ≠ 0),zero_add]
  have hU₀ : U 0 = C a+pderiv 0 X := by
    change pderiv 0 (q.shape 0) = _
    simp [hX₀,uPoly,pderiv_X]
  have hV₀ : V 0 = pderiv 1 X := by
    change pderiv 1 (q.shape 0) = _
    simp [hX₀,uPoly,pderiv_X]
  have hU₁ : U 1 = C b := by
    change pderiv 0 (q.shape 1) = _
    simp [hX₁,uPoly,vPoly,pderiv_X]
  have hV₁ : V 1 = C c := by
    change pderiv 1 (q.shape 1) = _
    simp [hX₁,uPoly,vPoly,pderiv_X]
  have hU₂ : U 2 = 0 := by
    change pderiv 0 (q.shape 2) = _
    simp [hX₂]
  have hV₂ : V 2 = 0 := by
    change pderiv 1 (q.shape 2) = _
    simp [hX₂]
  have hΦ : Φ 2 = 1-C κ*(C a*uPoly+X) := by
    change C 1+(q.toroidal 2-C (1*κ)*q.shape 0) = _
    simp [hTor₂,hX₀,sub_eq_add_neg]
  have h0 : (U ⨯₃ V) 0 = U 1*V 2-U 2*V 1 := rfl
  have h1 : (U ⨯₃ V) 1 = U 2*V 0-U 0*V 2 := rfl
  have h2 : (U ⨯₃ V) 2 = U 0*V 1-U 1*V 0 := rfl
  simp only [hU₀,hU₁,hU₂,hV₀,hV₁,hV₂,mul_zero,zero_mul,sub_zero] at h0 h1 h2
  change homogeneousComponent 1 ((U ⨯₃ V) ⬝ᵥ Φ-rhs) = _
  simp only [dotProduct,Fin.sum_univ_three,h0,h1,h2,hΦ,zero_mul,zero_add]
  have hu : (C a*uPoly : DiskPolynomial K).IsHomogeneous 1 :=
    (isHomogeneous_X (R:=K) (0:Fin 2)).C_mul a
  have hx0 := vanishesBelow_of_homogeneous hX
  have hp (i : Fin 2) : (pderiv i X).IsHomogeneous 1 := by
    have he : homogeneousComponent 1 (pderiv i X) = pderiv i X := by
      rw [homogeneousComponent_pderiv,homogeneousComponent_eq_self hX]
    rw [← he]
    exact homogeneousComponent_isHomogeneous _ _
  have hdu := hp 0
  have hdv := hp 1
  have H : ∀ d : K, homogeneousComponent 1 (C d : DiskPolynomial K) = 0 := fun d =>
    homogeneousComponent_eq_zero 1 _ (by rw [totalDegree_C]; decide)
  have hLinA : homogeneousComponent 1 (C a*uPoly+X) = C a*uPoly :=
    by rw [map_add,homogeneousComponent_eq_self hu,hx0.homogeneousComponent_eq_zero (by decide),add_zero]
  have hConstA : (C a*uPoly+X).coeff 0 = 0 :=
    ((vanishesBelow_of_homogeneous hu).add (hx0.mono (by decide))) 0 (by simp)
  have hConstU := (vanishesBelow_of_homogeneous hdu) 0 (by simp : Finsupp.degree (0 : Fin 2 →₀ ℕ) < 1)
  have hConstV := (vanishesBelow_of_homogeneous hdv) 0 (by simp : Finsupp.degree (0 : Fin 2 →₀ ℕ) < 1)
  have hFront : (C a+pderiv 0 X).coeff 0 = a := by
    let c₀ : DiskPolynomial K →+* K := constantCoeff
    change c₀ (C a+pderiv 0 X) = _
    rw [c₀.map_add,show c₀ (C a) = a from constantCoeff_C _ _,show c₀ (pderiv 0 X) = 0 from hConstU,add_zero]
  have hCoeff (p q : DiskPolynomial K) : (p*q).coeff 0 = p.coeff 0*q.coeff 0 :=
    (constantCoeff (σ:=Fin 2) (R:=K)).map_mul p q
  have hRight (p : DiskPolynomial K) (d : K) :
      homogeneousComponent 1 (p*C d) = C d*homogeneousComponent 1 p := by
    rw [mul_comm,homogeneousComponent_C_mul]
  have hOne : homogeneousComponent 1 (1 : DiskPolynomial K) = 0 := by
    rw [← map_one C,H]
  rw [map_sub,homogeneousComponent_one_mul]
  simp only [coeff_sub,hCoeff,
    hFront,coeff_C,ite_true,hConstA,hConstV,coeff_one,mul_zero,sub_zero,
    map_sub,map_add,homogeneousComponent_C_mul,hRight,
    homogeneousComponent_eq_self hdu,homogeneousComponent_eq_self hdv,hLinA,H,hOne,one_mul,map_one]
  simp only [map_mul]
  ring

theorem pderiv_axis_homogeneous_one (P : DiskPolynomial K) (i : Fin 2) :
    (pderiv i P).coeff 0 = (pderiv i (homogeneousComponent 1 P)).coeff 0 := by
  rw [coeff_pderiv,coeff_pderiv,coeff_homogeneousComponent]
  simp

/-- Reconstruction of a homogeneous transverse polynomial from its
finite coefficient array. -/
theorem homogeneousDisk_reconstruct {p : DiskPolynomial K} {n : ℕ} (hp : p.IsHomogeneous n) :
    p = ∑ i ∈ Finset.range (n+1), C (transverseCoefficient p i (n-i))*uPoly^i*vPoly^(n-i) := by
  classical
  let d (i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i+Finsupp.single 1 (n-i)
  have hMon (i : ℕ) : C (transverseCoefficient p i (n-i))*uPoly^i*vPoly^(n-i) =
      monomial (d i) (p.coeff (d i)) := by
    rw [uPoly,vPoly,C_mul_X_pow_eq_monomial,X,monomial_pow,monomial_mul_monomial,one_pow,mul_one,Finsupp.smul_single]
    simp [d,transverseCoefficient]
  have hDeg (i : ℕ) (hi : i ∈ Finset.range (n+1)) : (d i).degree = n := by
    have hi' := Finset.mem_range.mp hi
    simp [d,Finsupp.degree_eq_sum,Fin.sum_univ_two]
    omega
  have hInj : Function.Injective d := by
    intro i j he
    have h := congrArg (fun e : Fin 2 →₀ ℕ => e 0) he
    simpa [d,Finsupp.add_apply] using h
  simp only [hMon]
  ext e
  change p.coeff e = (∑ i ∈ Finset.range (n+1), monomial (d i) (p.coeff (d i))).coeff e
  rw [coeff_sum]
  by_cases he : e.degree = n
  · have ht : e 0+e 1 = n := by simpa only [Finsupp.degree_eq_sum,Fin.sum_univ_two] using he
    have hmem : e 0 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have heq : d (e 0) = e := by
      ext i
      fin_cases i
      · simp [d,Finsupp.add_apply]
      · simp [d,Finsupp.add_apply]
        omega
    rw [Finset.sum_eq_single_of_mem (e 0) hmem]
    · rw [coeff_monomial,heq,ite_eq_left rfl]
    · intro i hi hine
      have hne : d i ≠ e := fun h => hine (hInj (h.trans heq.symm))
      rw [coeff_monomial,ite_eq_right hne]
  · have hzero : p.coeff e = 0 := by
      by_contra hf
      apply he
      rw [Finsupp.degree_eq_weight_one,← Pi.one_def]
      exact hp hf
    rw [hzero,eq_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : d i ≠ e := fun h => he (h ▸ hDeg i hi)
    rw [coeff_monomial,ite_eq_right hne]

section Frequency

variable {F : Type*} [Field F]

theorem diskFrequencyLinear_homogeneous_derivative_product (e : ℤ)
    (P Q : DiskPolynomial (constantBaseFrequencies F)) (i j : Fin 2) :
    let L := diskFrequencyLinear e
    let B := diskFrequencyBase (K:=F)
    let U := homogeneousComponent (R:=F) 2
    L (homogeneousComponent 1 (pderiv i P*pderiv j Q)) =
      C ((pderiv i (B P)).coeff 0)*pderiv j (U (L Q)) +
      C ((pderiv j (L Q)).coeff 0)*pderiv i (U (B P)) +
      C ((pderiv i (L P)).coeff 0)*pderiv j (U (B Q)) +
      C ((pderiv j (B Q)).coeff 0)*pderiv i (U (L P)) := by
  intro L B U
  change diskFrequencyLinear e (homogeneousComponent 1 (pderiv i P*pderiv j Q)) = _
  rw [diskFrequencyLinear_component,diskFrequencyLinear_mul,
    diskFrequencyLinear_pderiv,diskFrequencyLinear_pderiv,diskFrequencyBase_pderiv,diskFrequencyBase_pderiv]
  simp only [map_add,homogeneousComponent_one_mul,homogeneousComponent_pderiv,Nat.reduceAdd, L,B,U]
  exact (add_assoc _ _ _).symm

/-- A quadratic covariant coefficient with fixed axis velocity and a
homogeneous degree-two shape variation. -/
theorem diskFrequencyLinear_covariant_product_two (e : ℤ)
    (P Q : DiskPolynomial (constantBaseFrequencies F)) (j : Fin 2)
    (hP : (diskFrequencyLinear e P).coeff 0 = 0)
    (hQ : (diskFrequencyLinear e Q).IsHomogeneous 2) :
    let L := diskFrequencyLinear e
    let B := diskFrequencyBase (K:=F)
    L (homogeneousComponent 2 (P*pderiv j Q)) =
      homogeneousComponent 1 (B P)*pderiv j (L Q)+
      homogeneousComponent 1 (L P)*pderiv j (homogeneousComponent 2 (B Q))+
      C ((pderiv j (B Q)).coeff 0)*homogeneousComponent 2 (L P) := by
  intro L B
  have hQord := vanishesBelow_of_homogeneous hQ
  have hQaxis : (pderiv j (L Q)).coeff 0 = 0 := (hQord.pderiv j) 0 (by simp)
  have hQhigh : homogeneousComponent 3 (L Q) = 0 :=
    homogeneousComponent_eq_zero 3 _ (hQ.totalDegree_le.trans_lt (by decide))
  have hQself : homogeneousComponent 2 (L Q) = L Q := homogeneousComponent_eq_self hQ
  have hPzero : (L P).coeff 0 = 0 := hP
  change diskFrequencyLinear e (homogeneousComponent 2 (P*pderiv j Q)) = _
  rw [diskFrequencyLinear_component,diskFrequencyLinear_mul,diskFrequencyLinear_pderiv,diskFrequencyBase_pderiv]
  change homogeneousComponent 2 (B P*pderiv j (L Q)+L P*pderiv j (B Q)) = _
  simp only [map_add,homogeneousComponent_two_mul,homogeneousComponent_pderiv,Nat.reduceAdd,
    hQself,hQaxis,hQhigh,hPzero,map_zero,mul_zero,zero_mul,zero_add,add_zero]
  exact (add_assoc _ _ _).symm

/-- In the cubic curl, a frequency whose shape variation begins at degree
three requires only the quadratic and cubic parts of the velocity. -/
theorem diskFrequencyLinear_curl_product_two (e : ℤ)
    (P Q : DiskPolynomial (constantBaseFrequencies F)) (i j : Fin 2)
    (hP : VanishesBelow 2 (diskFrequencyLinear e P))
    (hQ : (diskFrequencyLinear e Q).IsHomogeneous 3) :
    let L := diskFrequencyLinear e
    let B := diskFrequencyBase (K:=F)
    L (homogeneousComponent 2 (pderiv i P*pderiv j Q)) =
      C ((pderiv i (B P)).coeff 0)*pderiv j (L Q)+
      pderiv i (homogeneousComponent 2 (L P))*pderiv j (homogeneousComponent 2 (B Q))+
      C ((pderiv j (B Q)).coeff 0)*pderiv i (homogeneousComponent 3 (L P)) := by
  intro L B
  have hQord := vanishesBelow_of_homogeneous hQ
  have hQaxis : (pderiv j (L Q)).coeff 0 = 0 := (hQord.pderiv j) 0 (by simp)
  have hPaxis : (pderiv i (L P)).coeff 0 = 0 := (hP.pderiv i) 0 (by simp)
  have hQlow : homogeneousComponent 2 (L Q) = 0 := hQord.homogeneousComponent_eq_zero (by decide)
  have hQself : homogeneousComponent 3 (L Q) = L Q := homogeneousComponent_eq_self hQ
  change diskFrequencyLinear e (homogeneousComponent 2 (pderiv i P*pderiv j Q)) = _
  rw [diskFrequencyLinear_component,diskFrequencyLinear_mul,diskFrequencyLinear_pderiv,diskFrequencyLinear_pderiv,
    diskFrequencyBase_pderiv,diskFrequencyBase_pderiv]
  change homogeneousComponent 2 (pderiv i (B P)*pderiv j (L Q)+pderiv i (L P)*pderiv j (B Q)) = _
  simp only [map_add,homogeneousComponent_two_mul,homogeneousComponent_pderiv,Nat.reduceAdd,
    hQself,hQaxis,hQlow,hPaxis,map_zero,mul_zero,zero_mul,zero_add,add_zero]
  exact (add_assoc _ _ _).symm

theorem diskFrequencyLinear_metric_three (e : ℤ) (D : ShapeVector (constantBaseFrequencies F))
    (hBU : VanishesBelow 1 (diskFrequencyBase (D 0))) (hBV : VanishesBelow 1 (diskFrequencyBase (D 1)))
    (hEU : VanishesBelow 2 (diskFrequencyLinear e (D 0))) (hEV : VanishesBelow 2 (diskFrequencyLinear e (D 1)))
    (hEZ : VanishesBelow 3 (diskFrequencyLinear e (D 2))) (hBZ : (diskFrequencyBase (D 2)).coeff 0 = 1) :
    let E := diskFrequencyLinear e
    let B := diskFrequencyBase (K:=F)
    E (homogeneousComponent 3 (D ⬝ᵥ D)) =
      2*(homogeneousComponent 1 (B (D 0))*homogeneousComponent 2 (E (D 0))+
        homogeneousComponent 1 (B (D 1))*homogeneousComponent 2 (E (D 1))+
        homogeneousComponent 3 (E (D 2))) := by
  intro E B
  have he : E (D ⬝ᵥ D) = 2*(B (D 0)*E (D 0)+B (D 1)*E (D 1)+B (D 2)*E (D 2)) := by
    change diskFrequencyLinear e (D ⬝ᵥ D) = _
    simp only [dotProduct,Fin.sum_univ_three,map_add,diskFrequencyLinear_mul,E,B]
    ring
  have hU := homogeneousComponent_mul_of_orders hBU hEU
  have hV := homogeneousComponent_mul_of_orders hBV hEV
  have hZ := homogeneousComponent_mul_of_order (p:=B (D 2)) hEZ
  change homogeneousComponent 3 (B (D 0)*E (D 0)) = _ at hU
  change homogeneousComponent 3 (B (D 1)*E (D 1)) = _ at hV
  change E (homogeneousComponent 3 (D ⬝ᵥ D)) = _
  rw [show E = diskFrequencyLinear (K:=F) e from rfl,diskFrequencyLinear_component,he]
  rw [← map_ofNat C 2,homogeneousComponent_C_mul,map_add,map_add,hU,hV,hZ,hBZ,map_one,one_mul,map_ofNat]

end Frequency

section Quadratic

variable {F : Type*} [Field F] [CharZero F]

/-- The curvature-weighted quadratic offsets remove all undetermined
background coefficients from the exponent-one raw transverse curl. -/
theorem quadraticCurlTraceOne_recombination (a w s k t : F) (ha : a ≠ 0) :
    let b := a⁻¹
    let XwU := -w^2*a^2*k+w*t
    let XwV := w^2*(2*a^2-b^2)*k-w*t
    let YwUV := -2*b^2*XwU
    let M := s*(t-2*a^2*w*k)
    let N := -b^2*M/2
    let ZV := s*k*b^2/2
    s*(b*YwUV-2*a*XwV)+3*w*a*M+4*w*b*N+4*a*ZV =
      s*(-2*(5*a^4*w^2-4*w^2-1)/a*k+w*(5*a^4-4)/a^3*t) := by
  dsimp
  field_simp [ha]
  ring

end Quadratic

end

end GarrenBoozer.Generic
