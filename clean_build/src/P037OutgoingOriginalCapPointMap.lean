import P037OutgoingOriginalCapMetric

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

/-- The literal original full-native cap point, now included into its own
auxiliary cap. The subtype proof is supplied by the accepted raw chart. -/
def normalizedPoint (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain) : U :=
  rawPoint x d n hn S q (toRawCoordinates x d n hn S q z) hz.1

theorem normalizedPoint_coordinate (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain) :
    capChart x d n hn (capIndex x d n q) (normalizedPoint x d n hn S q z hz) =
      toRawCoordinates x d n hn S q z :=
  raw_point_coordinate x d n hn S q _ hz.1

/-- Original source point, with the exact accepted original outgoing
inclusion and the original branched projection value. -/
theorem normalizedPoint_original_projection (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain) :
    (outgoing809NormalizedChart x d n S hn q).projection z =
      Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
        ⟨(capBranchedProjection x d n (normalizedPoint x d n hn S q z hz).val).val,
          (normalizedPoint x d n hn S q z hz).property⟩ := by
  change (actual966ChartAt x d n S hn q).projection (toRawCoordinates x d n hn S q z)=_
  rw [actual950_family_projection]
  change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
    (actual962PiecePoint x d n q (actual962Chart x d n hn q
      (toRawCoordinates x d n hn S q z))) = _
  apply congrArg _
  exact Subtype.ext (actual962_piece_point_val x d n q
    (actual950_family_domain x d n S hn q _ hz.1).2)

/-- Actual own-cap receiver point, in the raw native atlas used by the
stored physical Hodge readout. This is the genuine gluing inclusion. -/
theorem normalizedPoint_own_projection (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain) :
    (P037OutgoingAtlas.nativeAtlas x d n hn S anchor B hS).projection
      (.inl (capIndex x d n q)) (toRawCoordinates x d n hn S q z) =
      leftInclusion (outgoingActualNativeOverlap x d n hn) (normalizedPoint x d n hn S q z hz) := by
  change leftInclusion (outgoingActualNativeOverlap x d n hn)
    ((capChart x d n hn (capIndex x d n q)).symm (toRawCoordinates x d n hn S q z)) = _
  apply congrArg _
  apply Subtype.ext
  exact raw_cap_inverse_value x d n hn S q _ hz.1

/-- A fixed normalized chart centered at the actual native cap point. -/
def normalizedCenter (q : actual962FullPiece x d n) : E4 :=
  outgoingGauge x d n S hn q ((actual962Chart x d n hn q).symm q.val)

theorem normalizedCenter_mem (q : actual962FullPiece x d n) :
    normalizedCenter x d n hn S q ∈ (outgoing809NormalizedChart x d n S hn q).domain :=
  outgoing_normalized_center_mem x d n S hn q

theorem normalizedCenter_toRaw (q : actual962FullPiece x d n) :
    toRawCoordinates x d n hn S q (normalizedCenter x d n hn S q) =
      (actual962Chart x d n hn q).symm q.val :=
  (outgoingGauge x d n S hn q).symm_apply_apply _

theorem normalizedPoint_at_center (q : actual962FullPiece x d n) :
    normalizedPoint x d n hn S q (normalizedCenter x d n hn S q)
      (normalizedCenter_mem x d n hn S q) = capIndex x d n q := by
  apply Subtype.ext
  change actual962Chart x d n hn q
    (toRawCoordinates x d n hn S q (normalizedCenter x d n hn S q)) = q.val
  rw [normalizedCenter_toRaw]
  exact (actual962Chart x d n hn q).right_inv (actual962_center_target x d n hn q)

theorem normalizedCenter_own_projection (q : actual962FullPiece x d n) :
    (P037OutgoingAtlas.nativeAtlas x d n hn S anchor B hS).projection
      (.inl (capIndex x d n q)) (toRawCoordinates x d n hn S q (normalizedCenter x d n hn S q)) =
      leftInclusion (outgoingActualNativeOverlap x d n hn) (capIndex x d n q) := by
  rw [normalizedPoint_own_projection x d n hn S anchor B hS q _
    (normalizedCenter_mem x d n hn S q),normalizedPoint_at_center]

theorem normalizedCenter_original_projection (q : actual962FullPiece x d n) :
    (outgoing809NormalizedChart x d n S hn q).projection (normalizedCenter x d n hn S q) =
      outgoingProjection x d n S q := by
  change (actual966ChartAt x d n S hn q).projection
    (toRawCoordinates x d n hn S q (normalizedCenter x d n hn S q)) = _
  rw [normalizedCenter_toRaw]
  exact outgoing_raw_center_projection x d n S hn q q (actual962_center_target x d n hn q)

#print axioms normalizedPoint_original_projection
#print axioms normalizedPoint_own_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingOriginalCap
