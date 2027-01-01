import P037OutgoingOriginalCapReadback

/-! The old normalized outgoing cap tensor and the actual auxiliary cap
are compared through their genuine native inverse charts. Every statement
includes the ramification divisor; no derivative of the coarse branched
projection appears. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingOriginalCap
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceInteriorEuclideanCharts SourceActualCapInteriorModel SourceActualCapInteriorMembership
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OpenPartial P037OutgoingAtlas GG39bNativeCapScalar
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) := capFilledIsManifold x d n (NeZero.pos n)

theorem raw_cap_inverse_derivative (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (actual966ChartAt x d n S hn q).domain) :
    mfderiv 𝓘(ℝ,E4) K (capChart x d n hn (capIndex x d n q)).symm z =
      mfderiv 𝓘(ℝ,E4) K (actual962Chart x d n hn q) z := by
  let f := capChart x d n hn (capIndex x d n q)
  let j := actual962Chart x d n hn q
  have ht := raw_mem_cap_target x d n hn S q z hz
  have heq : ((Subtype.val : U → CapFilledCarrier x d n) ∘ f.symm)=ᶠ[𝓝 z] j := by
    filter_upwards [(actual966ChartAt x d n S hn q).domain_open.mem_nhds hz] with w hw
    exact raw_cap_inverse_value x d n hn S q w hw
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ,E4)) (I' := K)
  have hc := mfderiv_comp z
    (((contMDiff_subtype_val (I := K) («U» := U) (n := ∞)) (f.symm z)).mdifferentiableAt (by simp))
    (f.symm.mdifferentiableAt (by simp) ht)
  rw [GC01.openSubtype_mfderiv_identity] at hc
  change mfderiv 𝓘(ℝ,E4) K ((Subtype.val : U → CapFilledCarrier x d n) ∘ f.symm) z =
    mfderiv 𝓘(ℝ,E4) K f.symm z at hc
  exact hc.symm.trans hd

/-- Literal old1030 metric equals the unchanged own-cap raw coordinate tensor,
in both genuine tangent slots, including the divisor. -/
theorem raw_metric_all_slots (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (actual966ChartAt x d n S hn q).domain) (v w : E4) :
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor
      (.inl (capIndex x d n q)) z v w =
    GG08Reentry1030.outgoing1030Tensor x d n hn B.g q z v w := by
  change B.g ((capChart x d n hn (capIndex x d n q)).symm z).val
    (mfderiv 𝓘(ℝ,E4) K (capChart x d n hn (capIndex x d n q)).symm z v)
    (mfderiv 𝓘(ℝ,E4) K (capChart x d n hn (capIndex x d n q)).symm z w) =
    B.g (actual962Chart x d n hn q z)
      (mfderiv 𝓘(ℝ,E4) K (actual962Chart x d n hn q) z v)
      (mfderiv 𝓘(ℝ,E4) K (actual962Chart x d n hn q) z w)
  rw [raw_cap_inverse_value x d n hn S q z hz,
    raw_cap_inverse_derivative x d n hn S q z hz]
  rfl

def toRawCoordinates (q : actual962FullPiece x d n) : E4 ≃L[ℝ] E4 :=
  (outgoingGauge x d n S hn q).symm

theorem normalized_mem_cap_target (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain) :
    toRawCoordinates x d n hn S q z ∈ (capChart x d n hn (capIndex x d n q)).target :=
  raw_mem_cap_target x d n hn S q _ hz.1

/-- The exact normalized1031 tensor is transported by its original fixed950
native linear gauge, with no metric replacement and no regular-locus premise. -/
theorem normalized_metric_all_slots (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain) (v w : E4) :
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor
      (.inl (capIndex x d n q)) (toRawCoordinates x d n hn S q z)
      (toRawCoordinates x d n hn S q v) (toRawCoordinates x d n hn S q w) =
    GG08Reentry1031.outgoing1031Tensor x d n S hn B.g q z v w := by
  exact raw_metric_all_slots x d n hn S anchor B hS q _ hz.1 _ _

/-- The old normalized positive orientation agrees with the actual outgoing
physical minus-GC01 calibration after its true950 gauge determinant. -/
theorem normalized_calibration (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain) :
    0 < P037OutgoingCalibration.capSign x d n (capIndex x d n q)
      (toRawCoordinates x d n hn S q z) *
      (toRawCoordinates x d n hn S q).toLinearMap.det * (1:ℝ) := by
  have H := outgoing809_normalized_positive x d n S hn q z hz
  change 0 < axis953Sign (actual950OutgoingWeight x d n hn q
    (outgoing809SignData x d n S hn q).center) *
    actual950OutgoingWeight x d n hn q (toRawCoordinates x d n hn S q z) at H
  rw [actual_weight] at H
  change 0 < _ * (retained950NativeGauge (actual950OutgoingWeight x d n hn q
    (outgoing809SignData x d n S hn q).center)).symm.toLinearMap.det * 1
  rw [native950_gauge_symm_det,mul_one,mul_comm]
  exact H

#print axioms raw_cap_inverse_derivative
#print axioms normalized_metric_all_slots
#print axioms normalized_calibration
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingOriginalCap
