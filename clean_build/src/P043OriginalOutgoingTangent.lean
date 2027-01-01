import P043OriginalOutgoingCylinderTensor
import P037OriginalProductTangent

/-! The literal outgoing end derivative is invertible at every regular
point with physical clock greater than one. The proof uses the original
GG41 product metric and its positive boundary tensor. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingTangent
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
open Geometry.GG41ProductMeasure Geometry.GG41Original Geometry.GG41Product
open P037OriginalFlat P037OriginalProduct P037MetricGluing P037ActualNative
open P043OriginalOutgoingCylinderTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ

theorem parameter_derivative (p : active x d n) :
    (mfderiv J J (parameter x d n) p : VT→L[ℝ]VT)=ContinuousLinearMap.id ℝ VT := by
  let U := outgoingRegularBoundaryOpen x d n
  let incl : U×Completion.PositiveTime→Y×ℝ := fun q=>(q.1.val,q.2.val)
  have hs : ContMDiff J J ∞ incl :=
    contMDiff_subtype_val.prodMap contMDiff_subtype_val
  have hi : mfderiv J J incl (parameter x d n p)=ContinuousLinearMap.id ℝ VT := by
    have hprod := mfderiv_prodMap (p:=parameter x d n p)
      ((contMDiff_subtype_val (I:=𝓘(ℝ,BoundaryCoord)) (n:=∞) (U:=U)
        (parameter x d n p).1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)) (n:=∞) (U:=⟨Ioi 0,isOpen_Ioi⟩)
        (parameter x d n p).2).mdifferentiableAt (by simp))
    rw [GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity] at hprod
    exact hprod.trans (by rfl)
  have he : (incl ∘ parameter x d n)=ᶠ[𝓝 p] (Subtype.val : active x d n→Y×ℝ) :=
    Filter.Eventually.of_forall (fun _=>rfl)
  have hd := he.mfderiv_eq (I:=J) (I':=J)
  rw [mfderiv_comp p ((hs (parameter x d n p)).mdifferentiableAt (by simp))
      ((parameter_smooth x d n p).mdifferentiableAt (by simp)),hi,
      GC01.openSubtype_mfderiv_identity] at hd
  exact hd

variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

include hn in
theorem point_derivative (p : active x d n) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (mfderiv J (𝓡 4) (point x d n S) p : VT→L[ℝ]Model 4)=
      mfderiv J (𝓡 4) (outgoingSourcePoint x d n S) (parameter x d n p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have he : point x d n S=outgoingSourcePoint x d n S ∘ parameter x d n :=
    funext (point_eq_source x d n S)
  rw [he,mfderiv_comp p
    ((outgoingSourcePoint_smooth x d n hn S (parameter x d n p)).mdifferentiableAt (by simp))
    ((parameter_smooth x d n p).mdifferentiableAt (by simp)),parameter_derivative]
  rfl

include hS in
theorem metric (p : active x d n) (ht : 1<p.val.2) (v w : VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    S.metricData.metric.tensor (point x d n S p)
      (mfderiv J (𝓡 4) (point x d n S) p v)
      (mfderiv J (𝓡 4) (point x d n S) p w)=
      realProductForm (outgoingBoundaryMetric x d n hn B.g p.val.1) v w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [point_derivative x d n S hn,point_eq_source]
  exact outgoingSourcePoint_metric x d n hn S hS anchor B (parameter x d n p) ht v w

def equivalence (p : active x d n) (ht : 1<p.val.2) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    VT≃L[ℝ]Model 4 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let L : Model 4→L[ℝ]Model 4 := (mfderiv J (𝓡 4) (point x d n S) p).comp
    originalProductCoordinates.toContinuousLinearMap
  have hL : Bijective L := actualMetricPullback_bijective_of_positive S.metricData.metric
    (point x d n S p) L.toLinearMap (fun v hv=>by
      change 0<S.metricData.metric.tensor (point x d n S p)
        (mfderiv J (𝓡 4) (point x d n S) p (originalProductCoordinates v))
        (mfderiv J (𝓡 4) (point x d n S) p (originalProductCoordinates v))
      rw [metric x d n S hS hn anchor B p ht]
      exact realProductForm_positive _
        (originalBoundaryMetric_positive x d n hn B.g B.cap_positive
          ((outgoingBoundaryHomeomorph x d n hn).symm p.val.1))
        _ (fun h=>hv (originalProductCoordinates.injective (h.trans (map_zero _).symm))))
  exact originalProductCoordinates.symm.trans
    (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv

theorem equivalence_read (p : active x d n) (ht : 1<p.val.2) (v : VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    equivalence x d n S hS hn anchor B p ht v=mfderiv J (𝓡 4) (point x d n S) p v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change mfderiv J (𝓡 4) (point x d n S) p
    (originalProductCoordinates (originalProductCoordinates.symm v))=_
  rw [ContinuousLinearEquiv.apply_symm_apply]

#print axioms equivalence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingTangent
