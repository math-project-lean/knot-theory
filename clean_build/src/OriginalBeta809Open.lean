import OriginalBeta809Cover
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalBeta809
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
/-- Actual retained open restriction, on the unchanged original retained carrier. -/
def actual950RetainedBetaRegion (β:ℝ):TopologicalSpace.Opens (capAttachmentOriginalPiece x d G):=by
 let :=Geometry.GP942.Rescue809.actualAmbientTopology x d G
 exact ⟨Subtype.val ⁻¹' (SourceTruncatedCollarGluing.cutOpen G (1+β):Set _),
  (SourceTruncatedCollarGluing.cutOpen G (1+β)).isOpen.preimage continuous_subtype_val⟩

/-- Its literal same-X image is open because the original inclusion is an open embedding. -/
def actual950RetainedBetaImage (β:ℝ):TopologicalSpace.Opens (ActualTwoCapAttachment x d G):=
 ⟨rightInclusion (actualTwoCapOverlap x d G) '' (actual950RetainedBetaRegion x d G β:Set _),
  (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).isOpenMap _ (actual950RetainedBetaRegion x d G β).isOpen⟩

theorem actual950_retained_beta_readback (β:ℝ) (a:capAttachmentOriginalPiece x d G):
 rightInclusion (actualTwoCapOverlap x d G) a∈actual950RetainedBetaImage x d G β ↔
 a.val∈SourceTruncatedCollarGluing.cutOpen G (1+β) :=by
 constructor
 · rintro ⟨b,hb,eq⟩
   have e:b=a:=(rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).injective eq
   exact e ▸ hb
 · intro h
   exact ⟨a,h,rfl⟩

theorem actual950_beta_image_cover (β:ℝ) (hβ:0<β) (z:ActualTwoCapAttachment x d G):
 z∈actual950RetainedBetaImage x d G β ∨
 z∈range (Geometry.GP942.Rescue809.outgoingInclusion x d G) ∨ z∈range (Geometry.GP942.Rescue809.incomingInclusion x d G):=by
 rcases actual950_beta_safe_cover x d G β hβ z with ⟨r,hr,eq⟩|h|h
 · exact Or.inl ⟨r,hr,eq⟩
 · exact Or.inr (Or.inl h)
 · exact Or.inr (Or.inr h)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalBeta809
