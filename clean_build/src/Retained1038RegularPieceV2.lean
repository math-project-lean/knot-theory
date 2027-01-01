import Retained1036SameGXV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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


open SourceActualIncomingMetricRestriction001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingNativeCapGauge001
namespace GG08Reentry1038
open GG25Canonical Filter

open GG08Reentry1033

open Geometry.GG02.Reentry996 Geometry.GG02.Reentry984 Geometry.GG02.Reentry983
open Geometry.GG02.OriginalFrame809 Geometry.GG06.Rescue809

theorem retained1038_actual_regular_piece (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk)
 (bp:retained949Domain x d n S p) (z:E4)
 (hz:z∈(retained809NormalizedChart x d n S hn β p bp).domain)
 (reg:(retained809NormalizedChart x d n S hn β p bp).projection z∉actualTwoCapDivisor x d S.completion) :
 let r:=(retained950NativeGauge (retained984Weight x d n S p bp.val)).symm
 ∃b:retainedOriginalComplementOpen x d S.completion β,
 (retainedOriginalComplementInclusion x d S.completion β b).val=
   (retained809NormalizedChart x d n S hn β p bp).projection z ∧
 (actualRetainedOriginalPoint x d n S β b).val=
   uniformizingMap S.completion n (S.atlas.charts p).chart (r z) :=by
 intro r
 obtain ⟨hr,π,βmem,_⟩:=retained996_readback x d n S hn β p bp z hz
 let a:capAttachmentOriginalPiece x d S.completion:=
  ⟨uniformizingMap S.completion n (S.atlas.charts p).chart (r z),hr.2⟩
 have πa:(retained809NormalizedChart x d n S hn β p bp).projection z=
   rightInclusion (actualTwoCapOverlap x d S.completion) a:=π
 have no:a∈originalComplementOpen x d S.completion:=by
  change a.val∉range (Completion.surfaceMap d.disk)
  exact (not_congr (actualTwoCapDivisor_original_readback x d S.completion a)).mp (πa ▸ reg)
 have cut:a.val∈SourceTruncatedCollarGluing.cutOpen S.completion (1+β):=
  (actual950_retained_beta_readback x d S.completion β a).mp βmem
 let c:originalComplementOpen x d S.completion:=⟨a,no⟩
 have cb:c∈retainedOriginalComplementOpen x d S.completion β:=by
  change actualAttachedTime d.disk a.val<2+β
  change actualAttachedTime d.disk a.val<(1+β)+1 at cut
  linarith
 let b:retainedOriginalComplementOpen x d S.completion β:=⟨c,cb⟩
 exact ⟨b,πa.symm,rfl⟩
#print axioms retained1038_actual_regular_piece
end GG08Reentry1038
end KnotHolonomy.ContractRevision20261117.SourceForward0306
