import Outgoing822OriginalSupplier

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001




theorem outgoing822_literal_full_restriction (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {ρ δ : ℝ} (hδ : δ≤ρ)
    (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n)) (emb : IsOpenEmbedding Z)
    (post : ∀ q,originalCollarAmbient x d S.completion true (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart)
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),(Z ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (Z q).val.2) :
    let L : C(axisBox a δ,ActualOutgoingFilledSeam x d n) :=
      ⟨fun q=>Z (full778_shrink hδ q),Z.continuous.comp (full778_shrink_continuous hδ)⟩
    (∀ q,L q=Z (full778_shrink hδ q)) ∧ IsOpenEmbedding L ∧
    (∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀ q : axisBox a δ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
    Outgoing822DeckData x d n hn L := by
  intro L
  have ol : IsOpenEmbedding L := emb.comp (original813_full_shrink_open hδ)
  have ii (q : axisBox a δ) (j : ℕ) : (L ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (L q).val.2 := by
    change (Z (full778_shrink hδ ((full779_positive n)^[j] q))).val.2=_
    rw [box792_local_inclusion_iterate (full778_shrink hδ) (fun _=>⟨rfl,rfl⟩)]
    exact iter _ j
  exact ⟨fun _=>rfl,ol,fun q=>post (full778_shrink hδ q),fun q=>source (full778_shrink hδ q),
    ii,outgoing822_full_iterate_parameter x d n L ii,outgoing822_full_inverse_deck x d n hn L ol.injective ii⟩
#print axioms outgoing822_literal_full_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
