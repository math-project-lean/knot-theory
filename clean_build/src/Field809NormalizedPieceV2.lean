import Field809NormalizedOriginV2
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FieldTransport809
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
open GG06.Rescue809 GG25Canonical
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



open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306
open SourceActualIncomingBallNative001



open GG02.OriginalBeta809 GG02.OriginalFrame809 GG02.OriginalWeight809

open GG02.NormalizedFamily809 GG02.FullFamily809 GG02.Reentry983 GG02.Reentry984


def field809PieceImage :Actual949ChartIndex x d n S→Set (ActualTwoCapAttachment x d S.completion)
 | .inl _=>range (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion)
 | .inr (.inl _)=>range (Geometry.GP942.Rescue809.incomingInclusion x d S.completion)
 | .inr (.inr _)=>range (rightInclusion (actualTwoCapOverlap x d S.completion))

theorem field809_original_piece (hn:0<n) (i:Actual949ChartIndex x d n S) (z:E4)
 (hz:z∈(actual949ChartFamily x d n S hn i).domain):
 (actual949ChartFamily x d n S hn i).projection z∈field809PieceImage x d n S i:=by
 rcases i with q|q|q|q
 · exact GG02.OutgoingFields809.outgoing809_registered_piece x d n S hn q z
 · have hm:(incoming949Chart x d n S hn q).projection z∈
     (incoming949Chart x d n S hn q).projection '' (incoming949Chart x d n S hn q).domain:=⟨z,hz,rfl⟩
   rw [incoming949_chart_whole_piece x d n S hn q] at hm
   exact hm
 · change native949Extend (retained949Map x d n S q.1) q.2 z∈range (rightInclusion (actualTwoCapOverlap x d S.completion))
   rw [native949_extend_apply (retained949Map x d n S q.1) q.2 ⟨z,hz⟩]
   exact ⟨_,rfl⟩
 · letI:=S.completion.ambientCharts
   letI:=S.completion.ambientManifold
   letI:=S.completion.ambientT2
   obtain ⟨_,r,_,he⟩:=retained949_ordinary_parameter_readback x d n S q z hz
   exact ⟨r,he.symm⟩

theorem normalized809_piece (hn:0<n) (β:ℝ) (i:Normalized809Index x d n S) (z:E4)
 (hz:z∈(normalized809Family x d n S hn β i).domain):
 (normalized809Family x d n S hn β i).projection z∈field809PieceImage x d n S (normalized809Origin x d n S i):=by
 obtain ⟨hm,he⟩:=normalized809_coordinate_readback x d n S hn β i z hz
 rw [he]
 exact field809_original_piece x d n S hn _ _ hm

theorem normalized809_order_dvd (hn:0<n) (β:ℝ) (i:Normalized809Index x d n S):
 (normalized809Family x d n S hn β i).order ∣ n:=by
 have he:(normalized809Family x d n S hn β i).order=
  (actual949ChartFamily x d n S hn (normalized809Origin x d n S i)).order:=by
  rcases i with q|q|q|q <;> rfl
 rw [he]
 exact actual949_order_divides x d n S hn _
#print axioms normalized809_piece
#print axioms normalized809_order_dvd
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FieldTransport809
