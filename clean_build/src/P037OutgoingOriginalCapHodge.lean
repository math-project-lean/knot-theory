import P037OutgoingOriginalCapMetric
import P037CalibratedFieldTransport
import P037BandFieldBase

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

open P037Hodge P037Matching P037BandFields P030GG42Retained
universe v
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact full tensor Hodge covariance from the old positive normalized cap
to its actual own-cap raw chart. The coefficient map is the identity because
the original-source initial frame is applied before this native coordinate step. -/
theorem normalized_hodge_pullback (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain)
    (b : Module.Basis (Fin 4) ℝ E4) (A : E4 [⋀^Fin 2]→L[ℝ] V) :
    calibratedHodge b (GG08Reentry1031.outgoing1031Tensor x d n S hn B.g q z) 1
      (alternatingPullbackEquiv 2 (toRawCoordinates x d n hn S q) (LinearIsometryEquiv.refl ℝ V) A) =
    alternatingPullbackEquiv 2 (toRawCoordinates x d n hn S q) (LinearIsometryEquiv.refl ℝ V)
      (calibratedHodge b ((P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor
        (.inl (capIndex x d n q)) (toRawCoordinates x d n hn S q z))
        (P037OutgoingCalibration.capSign x d n (capIndex x d n q)
          (toRawCoordinates x d n hn S q z)) A) :=
  calibratedHodge_pullback b _ _ (toRawCoordinates x d n hn S q)
    (LinearIsometryEquiv.refl ℝ V) 1 _ (by norm_num)
    (P037OutgoingCalibration.capSign_square x d n _ _)
    (normalized_calibration x d n hn S q z hz)
    (normalized_metric_all_slots x d n hn S anchor B hS q z hz) A

/-- A genuine scalar, one-form, self-dual-two-form equivalence from the
actual old normalized1031 chart to the actual own-cap raw chart. -/
def normalizedOwnCapEquiv (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain)
    (b : Module.Basis (Fin 4) ℝ E4) :=
  (calibratedScalarOneSD b
    (GG08Reentry1031.outgoing1031Tensor x d n S hn B.g q z)
    ((P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor
      (.inl (capIndex x d n q)) (toRawCoordinates x d n hn S q z))
    (toRawCoordinates x d n hn S q) (LinearIsometryEquiv.refl ℝ V) 1
    (P037OutgoingCalibration.capSign x d n (capIndex x d n q)
      (toRawCoordinates x d n hn S q z)) (by norm_num)
    (P037OutgoingCalibration.capSign_square x d n _ _)
    (normalized_calibration x d n hn S q z hz)
    (normalized_metric_all_slots x d n hn S anchor B hS q z hz)).symm

#print axioms normalized_hodge_pullback
#print axioms normalizedOwnCapEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingOriginalCap
