import Incoming809Axis
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming809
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

/-- In an actual original incoming cap-complement point, the existing smooth local map
into Xreg is the inverse of two genuine open inclusions followed by the named piece map. -/
theorem incoming969_original_Xreg_piece (b:incomingComplementOpen):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 ∃P:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
   b.val.val∈P.source ∧ ∀z∈P.source,∃c:incomingComplementOpen,
    P z=incomingComplementInclusion x d S.completion c ∧ c.val.val=z:=by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 let R:=openInclusionPartialDiffeomorph (𝓡 4) (incomingCapBall) b.val
 let L:=openInclusionPartialDiffeomorph (𝓡 4) (incomingComplementOpen) b
 let C:=incomingPieceDiffeomorph x d S.completion b
 let P:=(R.symm.trans L.symm).trans C
 have rsrc (w:incomingCapBall):w∈R.source:=by exact mem_univ _
 have lsrc (w:incomingComplementOpen):w∈L.source:=by exact mem_univ _
 have hr:R.symm b.val.val=b.val:=R.left_inv (rsrc b.val)
 have hl:L.symm b.val=b:=L.left_inv (lsrc b)
 have t:b.val.val∈R.target:=R.map_source (rsrc b.val)
 have u:R.symm b.val.val∈L.target:=by rw [hr];exact L.map_source (lsrc b)
 have c:L.symm (R.symm b.val.val)∈C.source:=by rw [hr,hl];exact incomingPieceDiffeomorph_mem_source x d S.completion b b
 refine ⟨P,⟨⟨t,u⟩,c⟩,?_⟩
 intro z h
 let v:=R.symm z
 let k:=L.symm v
 have h₁:k.val=v:=L.right_inv h.1.2
 have h₂:v.val=z:=R.right_inv h.1.1
 exact ⟨k,incomingPieceDiffeomorph_apply x d S.completion b k,(congrArg Subtype.val h₁).trans h₂⟩
#print axioms incoming969_original_Xreg_piece
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming809
