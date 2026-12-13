import GarrenBoozer.Generic.CircularEvaluator
import GarrenBoozer.NearAxis.BoozerTargetNaturality
import GarrenBoozer.NearAxis.PressureStrengthJet
import GarrenBoozer.NearAxis.ClosedCovariantRows

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

private theorem radial_linear_jet {K : Type*} [CommRing K] {q : DiskPolynomial K}
    (hq : VanishesBelow 2 q) (c d : K) : JetEq 1 (C c + C d*q) (C c) := by
  intro i hi
  simp [(hq.mul_left (C d)) i (by omega : i.degree < 2)]

private theorem circular_combined_flux_jet (x : CircularParameters ℝ)
    (y : CircularCompletion ℝ) (G₂ G₄ : ℝ) (hG : G₂+x.w*x.currentTwo = -x.pressureTwo) :
    let q : DiskPolynomial ℝ := uPoly^2+vPoly^2
    let i := C x.currentTwo+C x.currentFour*q
    let g := 1+C G₂*q+C G₄*q^2
    let t := C x.w+C y.shear*q
    JetEq 3 (g+(truncate 2 (t*i))*q) (1-C x.pressureTwo*q) := by
  intro q i g t
  have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ (0 : Fin 2)
  have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ (1 : Fin 2)
  have hq : VanishesBelow 2 q := vanishesBelow_of_homogeneous (by
    change (uPoly^2+vPoly^2 : DiskPolynomial ℝ).IsHomogeneous 2
    simpa only [pow_two] using (hu.mul hu).add (hv.mul hv))
  have hti := (radial_linear_jet hq x.w y.shear).mul
    (radial_linear_jet hq x.currentTwo x.currentFour)
  let P := truncate 2 (t*i)
  have hΔ : VanishesBelow 2 (P-C (x.w*x.currentTwo)) := by
    intro j hj
    change ((truncate 2 (t*i)).coeff j)-(C (x.w*x.currentTwo)).coeff j = 0
    rw [coeff_truncate,ite_eq_left (by omega : j.degree ≤ 2)]
    have h := hti j (by omega)
    rw [← map_mul] at h
    exact sub_eq_zero.mpr h
  have hV : VanishesBelow 4 (g+P*q-(1-C x.pressureTwo*q)) := by
    have he : g+P*q-(1-C x.pressureTwo*q) =
        C G₄*(q*q)+(P-C (x.w*x.currentTwo))*q := by
      dsimp only [g]
      rw [show C x.pressureTwo = -(C (G₂+x.w*x.currentTwo) : DiskPolynomial ℝ) by
        rw [hG,map_neg,neg_neg],map_add]
      ring
    rw [he]
    exact ((hq.mul hq).mul_left _).add (hΔ.mul hq)
  intro j hj
  have h := hV j (by omega)
  rwa [coeff_sub,sub_eq_zero] at h

/-- The normalized physical geometric targets agree through cubic
order with the actual circular recurrence. The quartic part of the
flux combination does not enter these rows. -/
theorem circularTargets_match_normalized_physical (x : CircularParameters ℝ)
    (y : CircularCompletion ℝ) (G₂ G₄ : ℝ) (hG : G₂+x.w*x.currentTwo = -x.pressureTwo) :
    let L := C x.eta*uPoly
    let Q := C (y.mean+x.cosineTwo)*uPoly^2+C (2*x.sineTwo)*uPoly*vPoly+
      C (y.mean-x.cosineTwo)*vPoly^2
    let H := C y.cubicU*uPoly^3+C x.cubicUUV*uPoly^2*vPoly+
      C x.cubicUVV*uPoly*vPoly^2+C x.cubicVVV*vPoly^3
    let b := 1+(L+Q+H)
    let β := pressureBetaParticular x.eta x.cosineTwo x.sineTwo x.pressureTwo x.w 0 0
    let R := boozerTargetsFromRadialCoefficients 1 x.w y.shear x.currentTwo x.currentFour 1 G₂ G₄ 1 β b
    let P := circularTargets x y (RingHom.id ℝ)
    JetEq 3 (R 0) P.jacobian ∧ JetEq 3 (R 1) P.metric ∧
      JetEq 3 (R 2) P.covariantU ∧ JetEq 3 (R 3) P.covariantV := by
  intro L Q H b β R P
  have hu : (uPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ (0 : Fin 2)
  have hv : (vPoly : DiskPolynomial ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ (1 : Fin 2)
  have hu₂ : (uPoly^2 : DiskPolynomial ℝ).IsHomogeneous 2 := by simpa only [pow_two] using hu.mul hu
  have hv₂ : (vPoly^2 : DiskPolynomial ℝ).IsHomogeneous 2 := by simpa only [pow_two] using hv.mul hv
  have hu₃ : (uPoly^3 : DiskPolynomial ℝ).IsHomogeneous 3 := by
    simpa only [pow_succ] using hu₂.mul hu
  have hv₃ : (vPoly^3 : DiskPolynomial ℝ).IsHomogeneous 3 := by
    simpa only [pow_succ] using hv₂.mul hv
  have hL : VanishesBelow 1 L := vanishesBelow_of_homogeneous (hu.C_mul x.eta)
  have hQ : VanishesBelow 2 Q := vanishesBelow_of_homogeneous
    (((hu₂.C_mul (y.mean+x.cosineTwo)).add ((hu.C_mul (2*x.sineTwo)).mul hv)).add
      (hv₂.C_mul (y.mean-x.cosineTwo)))
  have hH : VanishesBelow 3 H := vanishesBelow_of_homogeneous
    ((((hu₃.C_mul y.cubicU).add ((hu₂.C_mul x.cubicUUV).mul hv)).add
      ((hu.C_mul x.cubicUVV).mul hv₂)).add (hv₃.C_mul x.cubicVVV))
  let squareInverse := 1-2*L+3*L^2-2*Q-4*L^3+6*L*Q-2*H
  have hInv : JetEq 3 (transverseInverse 3 (b*b)) squareInverse := by
    rw [← pow_two]
    exact cubic_inverse_square_jet L Q H hL hQ hH
  have hb : b.coeff 0 = 1 := by
    change (constantCoeff : DiskPolynomial ℝ →+* ℝ) (1+(L+Q+H)) = 1
    have hL₀ : constantCoeff L = 0 := hL 0 (by simp)
    have hQ₀ : constantCoeff Q = 0 := hQ 0 (by simp)
    have hH₀ : constantCoeff H = 0 := hH 0 (by simp)
    rw [map_add,map_add,map_add,map_one,hL₀,hQ₀,hH₀]
    simp
  have hbb : (b*b).coeff 0 = 1 := by
    change constantCoeff (b*b) = 1
    rw [map_mul,show constantCoeff b = 1 from hb,one_mul]
  have hbInv : transverseInverseWith 3 b 1 = transverseInverse 3 b := by
    simpa only [hb,inv_one] using transverseInverseWith_eq 3 b
  have hbbInv : transverseInverseWith 3 (b*b) 1 = transverseInverse 3 (b*b) := by
    simpa only [hbb,inv_one,one_mul] using transverseInverseWith_eq 3 (b*b)
  have hInv₂ : JetEq 3 (transverseInverse 3 b*transverseInverse 3 b) squareInverse :=
    fun i hi => ((transverseInverse_square 3 b (hb.symm ▸ one_ne_zero)) i hi).symm.trans (hInv i hi)
  let r : DiskPolynomial ℝ := uPoly^2+vPoly^2
  let ic := C x.currentTwo+C x.currentFour*r
  let g := 1+C G₂*r+C G₄*r^2
  let φ := C x.w+C y.shear*r
  let actualH := g+(truncate 2 (φ*ic))*r
  let modelH := 1-C x.pressureTwo*r
  have hFlux : JetEq 3 actualH modelH := circular_combined_flux_jet x y G₂ G₄ hG
  have hJac : JetEq 3 (actualH*transverseInverse 3 (b*b)) (modelH*squareInverse) := hFlux.mul hInv
  have hMetric : JetEq 3 ((actualH*transverseInverse 3 b)*(actualH*transverseInverse 3 b))
      (modelH*(modelH*squareInverse)) := by
    have he₁ : (actualH*transverseInverse 3 b)*(actualH*transverseInverse 3 b) =
        (actualH*actualH)*(transverseInverse 3 b*transverseInverse 3 b) := by ac_rfl
    rw [he₁]
    simpa only [mul_assoc] using (hFlux.mul hFlux).mul hInv₂
  let A := β*X 0-ic*X 1
  let V := β*X 1+ic*X 0
  have hA := hJac.mul (show JetEq 3 A A from fun _ _ => rfl)
  have hC := hJac.mul (show JetEq 3 V V from fun _ _ => rfl)
  let T := actualH*transverseInverse 3 (b*b)
  let S := actualH*transverseInverse 3 b
  have hR : R = ![T,S*S,T*A,T*V] := by
    dsimp only [R,boozerTargetsFromRadialCoefficients]
    simp only [hbInv,hbbInv,map_one,one_mul,T,S,A,V,actualH,g,ic,φ,r]
  have hP : P = ⟨φ,modelH*(modelH*squareInverse),modelH*squareInverse,
      (modelH*squareInverse)*A,(modelH*squareInverse)*V⟩ := by
    dsimp only [P,circularTargets]
    simp only [RingHom.id_apply,MvPolynomial.map_id]
    rfl
  rw [hR,hP]
  exact ⟨hJac,hMetric,hA,hC⟩

end

end GarrenBoozer.Generic
