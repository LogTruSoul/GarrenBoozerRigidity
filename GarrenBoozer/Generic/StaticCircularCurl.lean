import GarrenBoozer.NearAxis.FreeBinormal
import GarrenBoozer.NearAxis.ClosureCoefficients
import GarrenBoozer.NearAxis.LeadingRiccati

namespace GarrenBoozer.Generic

open NearAxis MvPolynomial

noncomputable section

variable {K : Type*} [CommRing K]

/-- The leading circular shape data that enter both static curl shifts. -/
structure StaticCircularFirstOrder (q : DiskJetData K) (a b w : K)
    (pitch : DiskPolynomial K) : Prop where
  normalU : (q.partial 0 0).coeff 0 = a
  binormalU : (q.partial 0 1).coeff 0 = 0
  normalV : (q.partial 1 0).coeff 0 = 0
  binormalV : (q.partial 1 1).coeff 0 = b
  fieldBinormal : homogeneousComponent 1 (q.fieldLine 1 1 0 pitch 1) = C (w*b)*uPoly

theorem StaticCircularFirstOrder.ellipse (a b w : K) (pitch : DiskPolynomial K)
    (hPitch : pitch.coeff 0 = w) :
    StaticCircularFirstOrder (leadingPlanarEllipse a 0 b 0 0 0) a b w pitch := by
  constructor
  · simp [leadingPlanarEllipse,DiskJetData.partial,uPoly,pderiv_X]
  · simp [leadingPlanarEllipse,DiskJetData.partial,uPoly,vPoly,pderiv_X]
  · simp [leadingPlanarEllipse,DiskJetData.partial,uPoly,pderiv_X]
  · simp [leadingPlanarEllipse,DiskJetData.partial,uPoly,vPoly,pderiv_X]
  · have he : (leadingPlanarEllipse a 0 b 0 0 0).fieldLine 1 1 0 pitch 1 =
        pitch*(C b*uPoly) := by
      simp [leadingPlanarEllipse,DiskJetData.fieldLine,DiskJetData.fieldLineChange,
        DiskJetData.toroidalChange,DiskJetData.partial,uPoly,vPoly,pderiv_X,mul_comm]
    have hu : (C b*uPoly).IsHomogeneous 1 :=
      (isHomogeneous_X (R := K) (0 : Fin 2)).C_mul _
    rw [he,homogeneousComponent_mul_of_homogeneous (n := 0) hu,homogeneousComponent_zero,hPitch,
      ← mul_assoc,← map_mul]

theorem StaticCircularFirstOrder.add_higher_iff (q r : DiskJetData K) (a b w : K)
    (pitch : DiskPolynomial K) (hr : r.VanishesBelow 2) :
    StaticCircularFirstOrder (q+r) a b w pitch ↔ StaticCircularFirstOrder q a b w pitch := by
  have hd : homogeneousComponent 1 ((q+r).fieldLine 1 1 0 pitch 1) =
      homogeneousComponent 1 (q.fieldLine 1 1 0 pitch 1) := by
    rw [DiskJetData.fieldLine_add, Pi.add_apply, map_add,
      (hr.fieldLineChange 1 1 0 pitch 1).homogeneousComponent_eq_zero (by decide),add_zero]
  constructor
  · intro h
    exact ⟨DiskJetData.partial_axis_add hr 0 0 ▸ h.normalU,
      DiskJetData.partial_axis_add hr 0 1 ▸ h.binormalU,
      DiskJetData.partial_axis_add hr 1 0 ▸ h.normalV,
      DiskJetData.partial_axis_add hr 1 1 ▸ h.binormalV,hd ▸ h.fieldBinormal⟩
  · intro h
    exact ⟨(DiskJetData.partial_axis_add hr 0 0).trans h.normalU,
      (DiskJetData.partial_axis_add hr 0 1).trans h.binormalU,
      (DiskJetData.partial_axis_add hr 1 0).trans h.normalV,
      (DiskJetData.partial_axis_add hr 1 1).trans h.binormalV,hd.trans h.fieldBinormal⟩

/-- At the static circular reference, the free binormal term changes
only one monomial in the retained curl of each transverse order. -/
theorem staticCircularCurl_of_zero (q : DiskJetData K) (j : ℕ)
    (a b w h : K) (pitch A V : DiskPolynomial K)
    (hPitch : pitch.coeff 0 = w)
    (hFirst : StaticCircularFirstOrder q a b w pitch)
    (hCurl : (q+freeBinormalData j h 0).curlRow (j+2) 1 1 0 pitch A V = 0) :
    q.curlRow (j+2) 1 1 0 pitch A V =
      C (((j+2 : ℕ) : K)*((j+1 : ℕ) : K)*b*w*h)*uPoly^j*vPoly := by
  have hD' : homogeneousComponent 1 (q.fieldLine 1 1 0 pitch 1) =
      C (w*b)*uPoly + C (0 - w*0)*vPoly := by simpa using hFirst.fieldBinormal
  have he := rawCurl_freeBinormal q j a 0 b 0 w h 0 (w*b) 1 1 0 pitch A V
    hPitch hFirst.normalU hFirst.binormalU hFirst.normalV hFirst.binormalV hD'
  change (q+freeBinormalData j h 0).curlRow (j+2) 1 1 0 pitch A V =
    q.curlRow (j+2) 1 1 0 pitch A V +
      transverseCurl (freeBinormalShift j 0 b 0 w h 0 (w*b)).1
        (freeBinormalShift j 0 b 0 w h 0 (w*b)).2 at he
  rw [hCurl,transverseCurl_freeBinormalShift] at he
  simp only [mul_zero,zero_mul,sub_zero,zero_add,map_zero] at he
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg,zero_add] using he.symm)

/-- The degree-two static curl gives the exact free-binormal equation
and the independent linear monomial equation. -/
theorem staticCircularCurl_two_coefficients (q : DiskJetData K) (b w h : K)
    (pitch A V : DiskPolynomial K)
    (hCurl : q.curlRow 2 1 1 0 pitch A V = C (2*b*w*h)*vPoly) :
    transverseCoefficient (q.curlRow 2 1 1 0 pitch A V) 0 1 = 2*b*w*h ∧
      transverseCoefficient (q.curlRow 2 1 1 0 pitch A V) 1 0 = 0 := by
  rw [hCurl,show (vPoly : DiskPolynomial K) = X 1 from rfl,C_mul_X_eq_monomial]
  simp [transverseCoefficient,coeff_monomial,Finsupp.single_apply,
    Finsupp.ext_iff,Fin.forall_fin_two]

/-- The cubic static curl fixes its free binormal coefficient and
leaves both diagonal monomial compatibility equations. -/
theorem staticCircularCurl_three_coefficients (q : DiskJetData K) (b w h : K)
    (pitch A V : DiskPolynomial K)
    (hCurl : q.curlRow 3 1 1 0 pitch A V = C (6*b*w*h)*uPoly*vPoly) :
    transverseCoefficient (q.curlRow 3 1 1 0 pitch A V) 1 1 = 6*b*w*h ∧
      transverseCoefficient (q.curlRow 3 1 1 0 pitch A V) 2 0 = 0 ∧
      transverseCoefficient (q.curlRow 3 1 1 0 pitch A V) 0 2 = 0 := by
  rw [hCurl,C_mul_X_eq_monomial]
  simp [transverseCoefficient,vPoly,X,monomial_mul_monomial,coeff_monomial,Finsupp.single_apply,
    Finsupp.ext_iff,Fin.forall_fin_two]

end

end GarrenBoozer.Generic
