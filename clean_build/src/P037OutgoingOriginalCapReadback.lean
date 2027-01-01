import P037OutgoingOriginalCapCoordinates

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
local instance : ChartedSpace E4 (capInteriorOpen x d n hn) :=
  capInteriorEuclideanChartedSpace x d n hn

theorem raw_target_cap_source (q : actual962FullPiece x d n) (r : U)
    (h : r.val ∈ (actual962Chart x d n hn q).target) :
    r ∈ (capChart x d n hn (capIndex x d n q)).source := by
  have hr : r.val ∈ capInteriorOpen x d n hn := by
    apply capInteriorOpen_of_norm_lt_one x d n hn
    have hball : (capBranchedProjection x d n r.val).val ∈ Metric.ball (0:E4) 1 := r.property
    simpa only [Metric.mem_ball,dist_zero_right] using hball
  let v : capInteriorOpen x d n hn := ⟨r.val,hr⟩
  let e := Repair809.outgoing870InteriorPartial x d n hn (actual962Interior x d n hn q)
  have hv : v ∈ e.source := by
    change v ∈ univ ∧ v ∈ univ
    trivial
  have hi : e.symm r.val=v := e.left_inv hv
  change r.val ∈ e.target ∧ e.symm r.val ∈
    (Repair809.outgoing870ChartPartial x d n hn (actual962Interior x d n hn q)).source at h
  have hm := h.2
  rw [hi] at hm
  change v ∈ (extChartAt 𝓘(ℝ,E4) (actual962Interior x d n hn q)).source at hm
  rw [extChartAt_source] at hm
  rw [capChart,restrictDomain_source]
  change r.val ∈ (euclideanChart K q.val).source
  change v ∈ (euclideanChart K (actual962Interior x d n hn q)).source at hm
  rw [euclideanChart_source] at hm ⊢
  exact ⟨hm.1.2,hm.2⟩

def rawPoint (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (actual966ChartAt x d n S hn q).domain) : U :=
  ⟨actual962Chart x d n hn q z,(actual950_family_domain x d n S hn q z hz).2⟩

theorem raw_point_chart_source (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (actual966ChartAt x d n S hn q).domain) :
    rawPoint x d n hn S q z hz ∈ (capChart x d n hn (capIndex x d n q)).source :=
  raw_target_cap_source x d n hn q _
    ((actual962Chart x d n hn q).map_source (actual973_chart_source_subset x d n S hn q hz))

theorem raw_point_coordinate (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (actual966ChartAt x d n S hn q).domain) :
    capChart x d n hn (capIndex x d n q) (rawPoint x d n hn S q z hz) = z := by
  rw [←raw_inverse_coordinate]
  exact (actual962Chart x d n hn q).left_inv (actual973_chart_source_subset x d n S hn q hz)

theorem raw_mem_cap_target (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (actual966ChartAt x d n S hn q).domain) :
    z ∈ (capChart x d n hn (capIndex x d n q)).target := by
  have H := (capChart x d n hn (capIndex x d n q)).map_source
    (raw_point_chart_source x d n hn S q z hz)
  rwa [raw_point_coordinate] at H

theorem raw_cap_inverse_value (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (actual966ChartAt x d n S hn q).domain) :
    ((capChart x d n hn (capIndex x d n q)).symm z).val = actual962Chart x d n hn q z := by
  have H := (capChart x d n hn (capIndex x d n q)).left_inv
    (raw_point_chart_source x d n hn S q z hz)
  rw [raw_point_coordinate] at H
  exact congrArg Subtype.val H

#print axioms raw_cap_inverse_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingOriginalCap
