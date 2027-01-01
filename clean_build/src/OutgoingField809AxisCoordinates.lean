import OutgoingField809Density
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OutgoingFields809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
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
open SourceActualCapCyclicCover



open SourceInteriorEuclideanCharts SourceCapHalfspaceModel SourceActualCapNormalCharts

/-- An actual inverse-chart source point reads back in the original half-space
 chart about the same centre. No arbitrary straightening is performed. -/
theorem actual966_axis_chart_coordinates (hn:0<n)(p:CapSurface x)
 (hm:(Sum.inr p:CapFilledCarrier x d n)∈actual962FullPiece x d n)
 (v:E4)(hv:v∈(actual962Chart x d n hn ⟨.inr p,hm⟩).source):
 let j:=actual962Chart x d n hn ⟨.inr p,hm⟩
 ∃a:CapFullChartDomain x d p,capFullChartMap x d n p a=j v ∧
   nativeCapModelCoordinates ((capContractibleModelMap x d p a.1).val,a.2.val)=v:=by
 intro j
 letI:=capFilledChartedSpace x d n hn
 letI:=capInteriorEuclideanChartedSpace x d n hn
 let q:=actual962Interior x d n hn ⟨.inr p,hm⟩
 let c:=outgoing870ChartPartial x d n hn q
 have hvt:v∈c.target:=by
   change v∈(outgoing870InverseChartPartial x d n hn q).source at hv
   rwa [outgoing870_inverse_chart_source] at hv
 let z:=c.symm v
 have zc:c z=v:=c.right_inv hvt
 have zj:z.val=j v:=rfl
 have zcs:z∈c.source:=c.map_target hvt
 have zz:(capFilledAxisChart x d n hn p) z.val=(capFilledAxisChart x d n hn p) (j v):=congrArg _ zj
 have hs:z.val∈(capFilledAxisChart x d n hn p).source:=by
   change z∈(extChartAt 𝓘(ℝ,E4) q).source at zcs
   rw [extChartAt_source] at zcs
   change z∈(euclideanChart (𝓡∂4) q).source at zcs
   rw [euclideanChart_source] at zcs
   exact zcs.1.2
 obtain ⟨a,ha⟩:=capFilledAxisChart_source x d n hn p ▸ hs
 refine ⟨a,ha.trans zj,?_⟩
 have cp:(𝓡∂4) ((capFilledAxisChart x d n hn p) z.val)=v:=zc
 rw [←ha,capFilledAxisChart_actual] at cp
 exact cp
#print axioms actual966_axis_chart_coordinates
#print nativeCapModelCoordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OutgoingFields809
