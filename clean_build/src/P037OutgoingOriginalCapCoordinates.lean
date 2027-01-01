import GG39bNativeOutgoingScalarTransfer
import P037OutgoingCalibration
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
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
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) := capFilledIsManifold x d n (NeZero.pos n)
local instance : ChartedSpace E4 (capInteriorOpen x d n hn) :=
  capInteriorEuclideanChartedSpace x d n hn

def capIndex (q : actual962FullPiece x d n) : U := q

theorem actual_weight (q : actual962FullPiece x d n) (z : E4) :
    actual950OutgoingWeight x d n hn q z =
      P037OutgoingCalibration.capSign x d n (capIndex x d n q) z := rfl

theorem raw_inverse_coordinate (q : actual962FullPiece x d n) (r : U) :
    (actual962Chart x d n hn q).symm r.val =
      capChart x d n hn (capIndex x d n q) r := by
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
  change Repair809.outgoing870ChartPartial x d n hn (actual962Interior x d n hn q)
    (e.symm r.val) = _
  rw [hi]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingOriginalCap
