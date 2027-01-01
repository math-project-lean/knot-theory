import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeBoundaryProjection
import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeMetricPullback
import KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryDifferential

/-! The full native metric on the actual half collar, including time zero
and the branch axis. The half-collar tangent is transported by its actual
smooth inclusion. Its derivative is proved injective from the already
constructed cap immersion and intrinsic collar; it is not identified with
an ordinary real-line derivative by assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeHalfMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryNormal SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization SourceSphereBoundaryDifferential
open SourceActualSphereBoundaryExtension SourceActualCapCoveredCollar SourceActualCapNativeFullMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capCollarParameter_derivative_bijective (q : CapCollarSource x d)
    (hq : q.2.val < capCollarWidth x d) :
    Bijective (mfderiv CapCollarModel boundaryModel (capCollarParameter x d) q) := by
  let e := (capIntrinsicCollar x d).toOpenPartialHomeomorph
  have he : e.MDifferentiable CapCollarModel boundaryModel :=
    ⟨(capIntrinsicCollar x d).contMDiffOn_toFun.mdifferentiableOn (by simp),
      (capIntrinsicCollar x d).contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  exact he.mfderiv_bijective hq

def capBoundaryAxisAmbient (q : Circle × ℝ) : E4 :=
  capBoundaryTube x d ((q.1,0),q.2)

theorem capBoundaryAxisAmbient_smooth :
    ContMDiff SphereBoundaryTimeModel 𝓘(ℝ,E4) ∞ (capBoundaryAxisAmbient x d) :=
  (capBoundaryTube_global_smooth x d).comp
    ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)

theorem collarTimeInclusion_derivative_injective (q : CapCollarSource x d)
    (hq : q.2.val < capCollarWidth x d) :
    Injective (mfderiv CapCollarModel SphereBoundaryTimeModel (collarTimeInclusion x d) q) := by
  have he : capBoundaryAxisAmbient x d ∘ collarTimeInclusion x d =
      (sourceCap x d).map ∘ capCollarParameter x d :=
    funext (fun r => (capCollarParameter_value x d r).symm)
  have hj := (collarTimeInclusion_smooth x d q).mdifferentiableAt (by simp)
  have hf := (capBoundaryAxisAmbient_smooth x d (collarTimeInclusion x d q)).mdifferentiableAt (by simp)
  have hp := (capCollarParameter_smooth x d q).mdifferentiableAt (by simp)
  have hF := (sourceCap x d).map.contMDiff.mdifferentiableAt (by simp)
    (x := capCollarParameter x d q)
  have hc : Injective (mfderiv CapCollarModel 𝓘(ℝ,E4)
      (capBoundaryAxisAmbient x d ∘ collarTimeInclusion x d) q) := by
    rw [he,mfderiv_comp q hF hp]
    exact ((capImmersion x d).mfderiv_injective (by simp) _).comp
      (capCollarParameter_derivative_bijective x d q hq).1
  rw [mfderiv_comp q hf hj] at hc
  exact Injective.of_comp hc

def capNativeHalfReadout (q : CollarNormalSource x d) : NativeFullCollarSource :=
  ((q.1.1,q.2),q.1.2.val)

theorem capNativeHalfReadout_smooth :
    ContMDiff CollarNormalModel CoveredCollarModel ∞ (capNativeHalfReadout x d) :=
  ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
    (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_fst))

def nativeFullCollarReorder (q : NativeFullCollarSource) : (Circle × ℝ) × NormalE2 :=
  ((q.1.1,q.2),q.1.2)

theorem nativeFullCollarReorder_smooth :
    ContMDiff CoveredCollarModel (SphereBoundaryTimeModel.prod 𝓘(ℝ,NormalE2)) ∞
      nativeFullCollarReorder :=
  ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
    (contMDiff_snd.comp contMDiff_fst)

theorem capNativeHalfReadout_derivative_injective (q : CollarNormalSource x d)
    (hq : q.1.2.val < capCollarWidth x d) :
    Injective (mfderiv CollarNormalModel CoveredCollarModel (capNativeHalfReadout x d) q) := by
  have he : nativeFullCollarReorder ∘ capNativeHalfReadout x d =
      Prod.map (collarTimeInclusion x d) (id : NormalE2 → NormalE2) := rfl
  have hj := (capNativeHalfReadout_smooth x d q).mdifferentiableAt (by simp)
  have hf := (nativeFullCollarReorder_smooth (capNativeHalfReadout x d q)).mdifferentiableAt (by simp)
  have ht := (collarTimeInclusion_smooth x d q.1).mdifferentiableAt (by simp)
  have hc : Injective (mfderiv CollarNormalModel
      (SphereBoundaryTimeModel.prod 𝓘(ℝ,NormalE2))
      (nativeFullCollarReorder ∘ capNativeHalfReadout x d) q) := by
    rw [he,mfderiv_prodMap ht mdifferentiableAt_id,mfderiv_id]
    intro u v huv
    change (mfderiv CapCollarModel SphereBoundaryTimeModel (collarTimeInclusion x d) q.1 u.1,u.2) =
      (mfderiv CapCollarModel SphereBoundaryTimeModel (collarTimeInclusion x d) q.1 v.1,v.2) at huv
    rcases Prod.mk.inj huv with ⟨hfirst,hsecond⟩
    exact Prod.ext ((collarTimeInclusion_derivative_injective x d q.1 hq) hfirst) hsecond
  rw [mfderiv_comp q hf hj] at hc
  exact Injective.of_comp hc

def capNativeHalfTensor (q : CollarNormalSource x d) :
    TangentSpace CollarNormalModel q →L[ℝ] TangentSpace CollarNormalModel q →L[ℝ] ℝ := by
  let D := mfderiv CollarNormalModel CoveredCollarModel (capNativeHalfReadout x d) q
  let g := nativeFullCollarTensor d.representative (capNativeHalfReadout x d q)
  exact (D.precomp ℝ).comp (g.comp D)

theorem capNativeHalfTensor_apply (q : CollarNormalSource x d)
    (u v : TangentSpace CollarNormalModel q) :
    capNativeHalfTensor x d q u v =
      nativeFullCollarTensor d.representative (capNativeHalfReadout x d q)
        (mfderiv CollarNormalModel CoveredCollarModel (capNativeHalfReadout x d) q u)
        (mfderiv CollarNormalModel CoveredCollarModel (capNativeHalfReadout x d) q v) := rfl

theorem capNativeHalfTensor_symmetric (q : CollarNormalSource x d)
    (u v : TangentSpace CollarNormalModel q) :
    capNativeHalfTensor x d q u v = capNativeHalfTensor x d q v u :=
  nativeFullCollarTensor_symmetric _ _ _ _

theorem capNativeHalfTensor_positive (q : CollarNormalSource x d)
    (hq : q.1.2.val < capCollarWidth x d)
    (u : TangentSpace CollarNormalModel q) (hu : u ≠ 0) :
    0 < capNativeHalfTensor x d q u u := by
  apply nativeFullCollarTensor_positive
  intro h
  apply hu
  exact (capNativeHalfReadout_derivative_injective x d q hq)
    (h.trans (map_zero _).symm)

theorem capNativeHalfTensor_quadratic_smooth :
    ContMDiff CollarNormalModel.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle CollarNormalModel (CollarNormalSource x d) =>
        capNativeHalfTensor x d z.proj z.2 z.2) := by
  have h := (nativeFullCollarTensor_quadratic_smooth d.representative).comp
    ((capNativeHalfReadout_smooth x d).contMDiff_tangentMap (m := ∞) (by simp))
  exact h

#print axioms collarTimeInclusion_derivative_injective
#print axioms capNativeHalfTensor_positive
#print axioms capNativeHalfTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeHalfMetric
