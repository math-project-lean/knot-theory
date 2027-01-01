import GG06Beta809Spine
import Field809NormalizedXreg
import Field809NormalizedDenseV3
import Field809NormalizedPieceV2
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

open Registry809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FieldTransport809

/-- The actual finite base-chart spine on the original X. Transition arrows and
orientation laws are supplied separately by GG07. -/
abbrev GG06Data (hn:0<n) :=
 NativeBetaFinite809Presentation (normalized809Family x d n S hn) (capAttachmentWidth x d)

namespace GG06Data
variable {x d n S} {hn:0<n}

def chart (A:GG06Data x d n S hn) (i:Fin A.finite.size):
 Native949ChartData (ActualTwoCapAttachment x d S.completion):=
 normalized809Family x d n S hn A.beta (A.finite.index i)

def axis (A:GG06Data x d n S hn) (i:Fin A.finite.size):Set E4:=
 actual949NativeAxis x d n S (normalized809Origin x d n S (A.finite.index i))

def piece (A:GG06Data x d n S hn) (i:Fin A.finite.size):Set (ActualTwoCapAttachment x d S.completion):=
 field809PieceImage x d n S (normalized809Origin x d n S (A.finite.index i))

theorem covers (A:GG06Data x d n S hn) (y:ActualTwoCapAttachment x d S.completion):
 ∃i:Fin A.finite.size,∃v∈(A.chart i).domain,(A.chart i).projection v=y:=A.finite.covers y

theorem axis_exact (A:GG06Data x d n S hn) (i:Fin A.finite.size) (z:E4) (hz:z∈(A.chart i).domain):
 (A.chart i).projection z∈actualTwoCapDivisor x d S.completion ↔ z∈A.axis i:=
 normalized809_axis_exact x d n S hn A.beta (A.finite.index i) z hz

theorem axis_closed (A:GG06Data x d n S hn) (i:Fin A.finite.size):IsClosed (A.axis i):=
 actual949_axis_closed x d n S (normalized809Origin x d n S (A.finite.index i))

theorem piece_readback (A:GG06Data x d n S hn) (i:Fin A.finite.size) (z:E4) (hz:z∈(A.chart i).domain):
 (A.chart i).projection z∈A.piece i:=normalized809_piece x d n S hn A.beta (A.finite.index i) z hz

theorem order_divides (A:GG06Data x d n S hn) (i:Fin A.finite.size): (A.chart i).order∣n:=
 normalized809_order_dvd x d n S hn A.beta (A.finite.index i)

theorem regular_dense (A:GG06Data x d n S hn) (i:Fin A.finite.size):
 Dense {v:(A.chart i).domain|(A.chart i).projection v.val∉actualTwoCapDivisor x d S.completion}:=
 normalized809_all_regular_dense x d n S hn A.beta (A.finite.index i)

theorem regular_Xreg (A:GG06Data x d n S hn) (i:Fin A.finite.size) (z:E4)
 (hz:z∈(A.chart i).domain) (reg:(A.chart i).projection z∉actualTwoCapDivisor x d S.completion):
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 ∃P:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
 z∈P.source ∧ ∀t∈P.source,t∈(A.chart i).domain→(P t).val=(A.chart i).projection t:=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 exact normalized809_all_regular_Xreg x d n S hn A.beta (A.finite.index i) z hz reg

end GG06Data

/-- For a fixed original physical tuple, use its beta here without running any
second C0 selector. All finite charts and geometric laws are constructed. -/
noncomputable def GG06Data.ofActualSameBeta (hn:0<n) (β:ℝ) (hβ:0<β) (hw:β<capAttachmentWidth x d):
 GG06Data x d n S hn where
 beta:=β
 beta_pos:=hβ
 beta_lt_width:=hw
 finite:=Classical.choice (by
  obtain ⟨N,hN,f,hf⟩:=normalized809_finite_indexed_presentation x d n S hn β hβ
  exact ⟨⟨N,hN,f,hf⟩⟩)

theorem GG06Data.ofActualSameBeta_beta (hn:0<n) (β:ℝ) (hβ:0<β) (hw:β<capAttachmentWidth x d):
 (GG06Data.ofActualSameBeta x d n S hn β hβ hw).beta=β:=rfl
theorem exists_GG06Data_original_C0 (hS:S.GeometryConditions) (hn:0<n)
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
 (∃A:GG06Data x d n S hn,A.beta=β) :=by
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 obtain ⟨g,β,hβ,hw,out,inc,N,hN,f,hf⟩:=Geometry.GG02.NormalizedC0Family809.normalized809_same_C0_beta_finite x d n S hS hn hInput hAb pos k
 exact ⟨g,β,hβ,hw,out,inc,⟨⟨β,hβ,hw,⟨N,hN,f,hf⟩⟩,rfl⟩⟩
#print axioms exists_GG06Data_original_C0
#print axioms GG06Data.regular_Xreg
#print axioms GG06Data.regular_dense
end KnotHolonomy.ContractRevision20261117.SourceForward0306
