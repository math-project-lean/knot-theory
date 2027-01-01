import Outgoing1002FullSign
import Native1002GaugeDet
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
open GG02 GG02.Outgoing809 GG02.Repair809 GG02.OriginalWeight809 GG02.Reentry983
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
/- Actual all-axis outgoing calibration, converted to raw native orientation on genuine sign components. -/
include S in
theorem actual950_outgoing_gauged_positive (hn:0<n) (q r:actual962FullPiece x d n)
 (k:Fin n) (U:TopologicalSpace.Opens E4)
 (sub:∀u∈U,u∈(actual950OutgoingOverlap x d n hn q r k).source ∧
  actual962Chart x d n hn q u∈actual962FullPiece x d n)
 (u:E4) (hu:u∈U) (a b:ℝ)
 (hs:0<axis953Sign a*actual950OutgoingWeight x d n hn q u)
 (ht:0<axis953Sign b*actual950OutgoingWeight x d n hn r (actual950OutgoingOverlap x d n hn q r k u)) :
 0<(fderiv ℝ (fun v=>retained950NativeGauge b
  (actual950OutgoingOverlap x d n hn q r k ((retained950NativeGauge a).symm v)))
  (retained950NativeGauge a u)).det :=by
 let P:=actual950OutgoingOverlap x d n hn q r k
 have dp:DifferentiableAt ℝ P u:=
  ((actual950_outgoing_overlap_smooth x d n hn q r k).1.contDiffAt
   (P.open_source.mem_nhds (sub u hu).1)).differentiableAt (by simp)
 exact native950_gauged_positive a b P u dp hs ht
  (actual950_outgoing_overlap_full_sign x d n S hn q r k U sub u hu)

theorem actual950_outgoing_gauged_projection (hn:0<n) (q r:actual962FullPiece x d n)
 (k:Fin n) (u:E4) (hu:u∈(actual950OutgoingOverlap x d n hn q r k).source)
 (hup:actual962Chart x d n hn q u∈actual962FullPiece x d n) (a b:ℝ):
 let P:=actual950OutgoingOverlap x d n hn q r k
 let T:=fun v=>retained950NativeGauge b (P ((retained950NativeGauge a).symm v))
 actual962SameX x d n S hn r ((retained950NativeGauge b).symm (T (retained950NativeGauge a u)))=
 actual962SameX x d n S hn q ((retained950NativeGauge a).symm (retained950NativeGauge a u)) :=by
 dsimp only
 simp only [ContinuousLinearEquiv.symm_apply_apply]
 exact actual950_outgoing_overlap_projection x d n S hn q r k u hu hup
#print axioms actual950_outgoing_gauged_positive
#print axioms actual950_outgoing_gauged_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
