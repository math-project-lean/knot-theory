import Field809NormalizedPieceV2
import P026FibrePieces
import P026NoncapGroupoid
import P026GG28RetainedGroupoid

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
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


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096


namespace GG28Construction
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.FieldTransport809

theorem normalized_opposite_caps_ne (hn : 0 < n) (β : ℝ)
    (a : actual962FullPiece x d n) (b : incomingCapBall) (z w : E4)
    (hz : z ∈ (normalized809Family x d n S hn β (.inl a)).domain)
    (hw : w ∈ (normalized809Family x d n S hn β (.inr (.inl b))).domain) :
    (normalized809Family x d n S hn β (.inl a)).projection z ≠
      (normalized809Family x d n S hn β (.inr (.inl b))).projection w := by
  have hz' := normalized809_piece x d n S hn β (.inl a) z hz
  have hw' := normalized809_piece x d n S hn β (.inr (.inl b)) w hw
  change _ ∈ range (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion) at hz'
  change _ ∈ range (Geometry.GP942.Rescue809.incomingInclusion x d S.completion) at hw'
  obtain ⟨c, hc⟩ := hz'
  obtain ⟨r, hr⟩ := hw'
  intro h
  have he := hc.trans (h.trans hr.symm)
  change leftInclusion (actualTwoCapOverlap x d S.completion) (.inl c) =
    leftInclusion (actualTwoCapOverlap x d S.completion) (.inr r) at he
  have impossible := leftInclusion_injective (actualTwoCapOverlap x d S.completion) he
  cases impossible

theorem selected_opposite_caps_empty (hn : 0 < n) (D : GG07Data x d n S hn)
    (f : D.native.Arrow) (a : actual962FullPiece x d n) (b : incomingCapBall)
    (hs : D.charts.finite.index (D.native.sourceChart f) = .inl a)
    (ht : D.charts.finite.index (D.native.targetChart f) = .inr (.inl b)) :
    D.native.arrowDomain f = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hsz := D.native.arrowDomain_subset f hz
  have htz := D.native.arrow_mem f z hz
  have he := D.native.arrow_projection f z hz
  change z ∈ (normalized809Family x d n S hn D.charts.beta
    (D.charts.finite.index (D.native.sourceChart f))).domain at hsz
  change D.native.arrow f z ∈ (normalized809Family x d n S hn D.charts.beta
    (D.charts.finite.index (D.native.targetChart f))).domain at htz
  change (normalized809Family x d n S hn D.charts.beta
      (D.charts.finite.index (D.native.targetChart f))).projection (D.native.arrow f z) =
    (normalized809Family x d n S hn D.charts.beta
      (D.charts.finite.index (D.native.sourceChart f))).projection z at he
  rw [hs] at hsz
  rw [ht] at htz
  rw [hs, ht] at he
  exact normalized_opposite_caps_ne x d n S hn D.charts.beta a b z (D.native.arrow f z) hsz htz he.symm

end GG28Construction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
