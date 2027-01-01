import OriginalBeta809C0Gate
import OriginalFrame809FiniteIndex
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedC0Family809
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

open FullFamily809 NormalizedFamily809

theorem original809_beta_image_eq (β:ℝ):
 OriginalBeta809.actual950RetainedBetaImage x d S.completion β=G5R812.actual950RetainedBetaImage x d S.completion β:=rfl

theorem normalized809_same_C0_beta_finite (hS:S.GeometryConditions) (hn:0<n)
 (hInput:SourceEndpointContracts.Task0306.Input)
 (hAb:KnotHolonomy.FullContracts20261013.EndpointIndexContracts.AbelianBoundary S)
 (pos:PositiveNormalConvention S) (k:Circle) :
 letI := S.completion.ambientCharts
 letI := S.completion.ambientManifold
 letI := capFilledChartedSpace x d n hn
 letI := capFilledIsManifold x d n hn
 ∃ (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ) (β:ℝ),
   0<β ∧ β<capAttachmentWidth x d ∧
   (∀ (p:Completion.Surface d.disk) (a:axisPlane)
 (_src:a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (ret:uniformizingMap S.completion n (S.atlas.charts p).chart a.val∈capAttachmentOriginalPiece x d S.completion)
 (c:capAttachmentBall x d)
 (_inside:rightInclusion (actualTwoCapOverlap x d S.completion) ⟨_,ret⟩∈OriginalBeta809.actual950RetainedBetaImage x d S.completion β)
 (_same:Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c=
  rightInclusion (actualTwoCapOverlap x d S.completion) ⟨_,ret⟩),
 ∃b:UnitS3 × capAttachmentTimeOpen x d,
 c=capAttachmentCapPoint x d b ∧ b.2.val<β ∧
 (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b ∧
 Outgoing933SignedNativeWindow x d n S hn g β p a) ∧
   (∀ (p:Completion.Surface d.disk) (a:axisPlane)
 (_src:a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (ret:uniformizingMap S.completion n (S.atlas.charts p).chart a.val∈capAttachmentOriginalPiece x d S.completion)
 (c:incomingCapBall)
 (_inside:rightInclusion (actualTwoCapOverlap x d S.completion) ⟨_,ret⟩∈OriginalBeta809.actual950RetainedBetaImage x d S.completion β)
 (_same:Geometry.GP942.Rescue809.incomingInclusion x d S.completion c=
  rightInclusion (actualTwoCapOverlap x d S.completion) ⟨_,ret⟩),
 ∃b:UnitS3 × capAttachmentTimeOpen x d,
 c=incomingAttachmentCapPoint x d b ∧ b.2.val<β ∧
 (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b ∧
 Incoming933SignedNativeWindow x d n S hn β p a) ∧
 (∃N:ℕ,0<N ∧ ∃f:Fin N→Normalized809Index x d n S,
 ∀y:ActualTwoCapAttachment x d S.completion,
 ∃i:Fin N,∃v∈(NormalizedFamily809.normalized809Family x d n S hn β (f i)).domain,
 (NormalizedFamily809.normalized809Family x d n S hn β (f i)).projection v=y) :=by
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 obtain ⟨g,β,hβ,hw,out,inc⟩:=Original814.actual814_both_from_C0 x d n S hS hn hInput hAb pos k
 refine ⟨g,β,hβ,hw,?_,?_,?_⟩
 · simpa only [original809_beta_image_eq] using out
 · simpa only [original809_beta_image_eq] using inc
 · exact NormalizedFamily809.normalized809_finite_indexed_presentation x d n S hn β hβ
#print axioms normalized809_same_C0_beta_finite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedC0Family809
