import Repair809OrdinarySource
import Repair809OriginalXregPiece
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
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



open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts SourceCapFilledChartedSpace

/-- As a two-sided smooth coordinate map, the original downstairs projection
is locally the original cap chart transition followed by the original ordinary ball inverse chart. -/
theorem actual966_regular_ambient_germ (hn:0<n)(q:capInteriorOpen x d n hn)(y:E4)
 (hy:y∈(outgoing870InverseChartPartial x d n hn q).source)(regular:outgoing870InverseChartPartial x d n hn q y∈range (capCoverInclusion x d n)):
 ∃H:PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞, y∈H.source ∧
  ∀t∈H.source,H t=(capBranchedProjection x d n (outgoing870InverseChartPartial x d n hn q t)).val:=by
 letI:=capFilledChartedSpace x d n hn
 letI:=capInteriorEuclideanChartedSpace x d n hn
 let r:=q
 let R:=outgoing870ChartPartial x d n hn r
 have yr:y∈R.target:=by
   change y∈(outgoing870InverseChartPartial x d n hn r).source at hy
   rwa [outgoing870_inverse_chart_source] at hy
 let s:=R.symm y
 obtain ⟨a,ha⟩:=regular
 have reg:s.val=Sum.inl a:=ha.symm
 let C:=outgoing870ChartPartial x d n hn s
 let B:=actualBallAmbientChart (capCoverBallProjection x d n a)
 let Bp:PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ :=
   { B.ambient with
     contMDiffOn_toFun:=contMDiffOn_iff_contDiffOn.mpr B.smooth
     contMDiffOn_invFun:=contMDiffOn_iff_contDiffOn.mpr B.smooth_symm }
 let H:=(R.symm.trans C).trans Bp.symm
 have rs (t:E4) (h:R.symm t∈C.source): R.symm t∈(chartAt E4 s).source:=by
   change R.symm t∈(extChartAt 𝓘(ℝ,E4) s).source at h
   rwa [extChartAt_source] at h
 have law (t:E4) (h:R.symm t∈C.source):
   C (R.symm t)=B.ambient (capBranchedProjection x d n (outgoing870InverseChartPartial x d n hn q t)).val ∧
   (capBranchedProjection x d n (outgoing870InverseChartPartial x d n hn q t)).val∈B.ambient.source:=
    ⟨outgoing914_regular_point_identity x d n hn s (R.symm t) a reg (rs t h),
     outgoing914_original_chart_source x d n hn s (R.symm t) a reg (rs t h)⟩
 have cs:s∈C.source:=by
   change s∈(extChartAt 𝓘(ℝ,E4) s).source
   rw [extChartAt_source];exact mem_chart_source _ _
 have ht:C s∈Bp.target:=by rw [(law y cs).1];exact B.ambient.map_source (law y cs).2
 refine ⟨H,⟨⟨yr,cs⟩,ht⟩,?_⟩
 intro t h
 change B.ambient.symm (C (R.symm t))=_
 rw [(law t h.1.2).1,B.ambient.left_inv (law t h.1.2).2]
#print axioms actual966_regular_ambient_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
