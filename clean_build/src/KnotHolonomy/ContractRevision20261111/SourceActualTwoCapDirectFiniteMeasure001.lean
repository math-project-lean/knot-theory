import KnotHolonomy.ContractRevision20261111.SourceThreePieceOpenMeasureGlue001
import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001

/-!
Literal direct measure on the same full compact two-cap X. The outgoing and
incoming measures are pushed along the existing cap inclusions; the retained
measure is the existing restricted original physical measure. Two physical
seam identities remain caller obligations, not additional SOURCE Input fields.
The incoming source measure needs local finiteness, not finite total mass on
its open ball. Compactness is supplied by the already-proved actual-X theorem.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
open Set Function Filter Topology MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261111.SourceActualTwoCapDirectFiniteMeasure001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open SourceActualTwoCapMeasurePartition SourceActualTwoCapCompact001
open SourceThreePieceOpenMeasureGlue001 SourceActualTwoCapMeasureTransport001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)

local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance (gamma : ℝ) : MeasurableSpace (retainedOriginalOpen x d S.completion gamma) := borel _
local instance (gamma : ℝ) : BorelSpace (retainedOriginalOpen x d S.completion gamma) := ⟨rfl⟩

def actualDirectPhysicalMeasure (gamma : ℝ) (nuOut : Measure ClosedBall4)
    (nuIn : Measure incomingCapBall) : Measure (ActualTwoCapAttachment x d S.completion) :=
  directThreePieceMeasure
    (actualOutgoingMeasureOnX x d S.completion nuOut)
    (actualIncomingMeasureOnX x d S.completion nuIn)
    (actualRetainedOriginalMeasureOnX x d S gamma)
    (actualMeasureOutgoing x d S.completion)
    (actualMeasureIncoming x d S.completion)

theorem actualOutgoingMeasureOnX_supported (nuOut : Measure ClosedBall4) :
    (actualOutgoingMeasureOnX x d S.completion nuOut).restrict
      (actualMeasureOutgoing x d S.completion) = actualOutgoingMeasureOnX x d S.completion nuOut :=
  map_restrict_range (leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inl)
    ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).comp IsOpenEmbedding.inl)
    (outgoingAttachmentMeasure x d nuOut)

theorem actualIncomingMeasureOnX_supported (nuIn : Measure incomingCapBall) :
    (actualIncomingMeasureOnX x d S.completion nuIn).restrict
      (actualMeasureIncoming x d S.completion) = actualIncomingMeasureOnX x d S.completion nuIn :=
  map_restrict_range (leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inr)
    ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).comp IsOpenEmbedding.inr)
    nuIn

theorem actualCapComplement_subset_retained (gamma : ℝ) (hgamma : 0 < gamma) :
    (actualMeasureOutgoing x d S.completion ∪ actualMeasureIncoming x d S.completion)ᶜ ⊆
      range (retainedOriginalInclusion x d S.completion gamma) := by
  intro z hz
  have hc : z ∈ actualMeasureOutgoing x d S.completion ∪ actualMeasureIncoming x d S.completion ∪
      range (retainedOriginalInclusion x d S.completion gamma) := by
    rw [actualMeasureOutgoing, actualMeasureIncoming,
      actualTwoCap_shrunk_three_piece_cover x d S.completion gamma hgamma]
    exact mem_univ z
  exact hc.resolve_left hz

theorem actualDirectPhysicalMeasure_restrict_outgoing (gamma : ℝ)
    (nuOut : Measure ClosedBall4) (nuIn : Measure incomingCapBall) :
    (actualDirectPhysicalMeasure x d S gamma nuOut nuIn).restrict
      (actualMeasureOutgoing x d S.completion) = actualOutgoingMeasureOnX x d S.completion nuOut :=
  directThreePieceMeasure_restrict_left _ _ _ _ _
    (actualMeasureOutgoing_open x d S.completion).measurableSet
    (actualOutgoingMeasureOnX_supported x d S nuOut)
    (actualIncomingMeasureOnX_supported x d S nuIn)
    (actualMeasureCaps_disjoint x d S.completion)

theorem actualDirectPhysicalMeasure_restrict_incoming (gamma : ℝ)
    (nuOut : Measure ClosedBall4) (nuIn : Measure incomingCapBall) :
    (actualDirectPhysicalMeasure x d S gamma nuOut nuIn).restrict
      (actualMeasureIncoming x d S.completion) = actualIncomingMeasureOnX x d S.completion nuIn :=
  directThreePieceMeasure_restrict_right _ _ _ _ _
    (actualMeasureIncoming_open x d S.completion).measurableSet
    (actualOutgoingMeasureOnX_supported x d S nuOut)
    (actualIncomingMeasureOnX_supported x d S nuIn)
    (actualMeasureCaps_disjoint x d S.completion)

theorem actualDirectPhysicalMeasure_restrict_original (gamma : ℝ) (hgamma : 0 < gamma)
    (nuOut : Measure ClosedBall4) (nuIn : Measure incomingCapBall)
    (hseamOut : (actualOutgoingMeasureOnX x d S.completion nuOut).restrict
      (range (retainedOriginalInclusion x d S.completion gamma)) =
      (actualRetainedOriginalMeasureOnX x d S gamma).restrict (actualMeasureOutgoing x d S.completion))
    (hseamIn : (actualIncomingMeasureOnX x d S.completion nuIn).restrict
      (range (retainedOriginalInclusion x d S.completion gamma)) =
      (actualRetainedOriginalMeasureOnX x d S gamma).restrict (actualMeasureIncoming x d S.completion)) :
    (actualDirectPhysicalMeasure x d S gamma nuOut nuIn).restrict
      (range (retainedOriginalInclusion x d S.completion gamma)) = actualRetainedOriginalMeasureOnX x d S gamma :=
  directThreePieceMeasure_restrict_middle _ _ _ _ _ _
    (actualMeasureOutgoing_open x d S.completion).measurableSet
    (actualMeasureIncoming_open x d S.completion).measurableSet
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion gamma).isOpen_range.measurableSet
    (actualMeasureCaps_disjoint x d S.completion)
    (actualCapComplement_subset_retained x d S gamma hgamma) hseamOut hseamIn

/-- Local finiteness crosses the actual three open inclusions. In particular,
no finite-total-mass assumption on `nuIn` is made. -/
theorem actualDirectPhysicalMeasure_finite (hS : S.GeometryConditions)
    (gamma : ℝ) (hgamma : 0 < gamma) (nuOut : Measure ClosedBall4) [IsFiniteMeasure nuOut]
    (nuIn : Measure incomingCapBall) [IsLocallyFiniteMeasure nuIn]
    (hseamOut : (actualOutgoingMeasureOnX x d S.completion nuOut).restrict
      (range (retainedOriginalInclusion x d S.completion gamma)) =
      (actualRetainedOriginalMeasureOnX x d S gamma).restrict (actualMeasureOutgoing x d S.completion))
    (hseamIn : (actualIncomingMeasureOnX x d S.completion nuIn).restrict
      (range (retainedOriginalInclusion x d S.completion gamma)) =
      (actualRetainedOriginalMeasureOnX x d S gamma).restrict (actualMeasureIncoming x d S.completion)) :
    IsFiniteMeasure (actualDirectPhysicalMeasure x d S gamma nuOut nuIn) := by
  letI : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_compactSpace x d S.completion
  letI : IsFiniteMeasure (outgoingAttachmentMeasure x d nuOut) := outgoingAttachmentMeasure_finite x d nuOut
  letI : IsFiniteMeasure (retainedOriginalPhysicalMeasure x d S gamma) :=
    retainedOriginalPhysicalMeasure_finite x d S hS gamma
  apply finite_of_compact_finiteAtNhds (actualDirectPhysicalMeasure x d S gamma nuOut nuIn)
  intro z
  have hc : z ∈ actualMeasureOutgoing x d S.completion ∪ actualMeasureIncoming x d S.completion ∪
      range (retainedOriginalInclusion x d S.completion gamma) := by
    rw [actualMeasureOutgoing, actualMeasureIncoming,
      actualTwoCap_shrunk_three_piece_cover x d S.completion gamma hgamma]
    exact mem_univ z
  rcases hc with (hp | hm) | h0
  · rcases hp with ⟨p,rfl⟩
    exact finiteAtNhds_of_openEmbedding_restriction
      (leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inl)
      ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).comp IsOpenEmbedding.inl)
      (outgoingAttachmentMeasure x d nuOut) (actualDirectPhysicalMeasure x d S gamma nuOut nuIn)
      (actualDirectPhysicalMeasure_restrict_outgoing x d S gamma nuOut nuIn) p
  · rcases hm with ⟨p,rfl⟩
    exact finiteAtNhds_of_openEmbedding_restriction
      (leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inr)
      ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).comp IsOpenEmbedding.inr)
      nuIn (actualDirectPhysicalMeasure x d S gamma nuOut nuIn)
      (actualDirectPhysicalMeasure_restrict_incoming x d S gamma nuOut nuIn) p
  · rcases h0 with ⟨p,rfl⟩
    exact finiteAtNhds_of_openEmbedding_restriction
      (retainedOriginalInclusion x d S.completion gamma)
      (retainedOriginalInclusion_isOpenEmbedding x d S.completion gamma)
      (retainedOriginalPhysicalMeasure x d S gamma) (actualDirectPhysicalMeasure x d S gamma nuOut nuIn)
      (actualDirectPhysicalMeasure_restrict_original x d S gamma hgamma nuOut nuIn hseamOut hseamIn) p

#print axioms actualDirectPhysicalMeasure_restrict_outgoing
#print axioms actualDirectPhysicalMeasure_restrict_incoming
#print axioms actualDirectPhysicalMeasure_restrict_original
#print axioms actualDirectPhysicalMeasure_finite
end KnotHolonomy.ContractRevision20261111.SourceActualTwoCapDirectFiniteMeasure001
