import P026FullTransition
import P026NoncapSelected
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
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


namespace P026FullTransition
open Filter ASDCharacteristicNumbers
open GG28Construction P026Connection Geometry.GG26CanonicalFibre P026FullBundle P026FullModelPieces
open Geometry.GG02.NormalizedFamily809
variable {x d n S} {hn : 0 < n} {β : ℝ} [NeZero n]
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D20 : GG20Data x d S anchor)

open Geometry.GG02.Incoming809

theorem transition_deck {i : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i i)
    (k : ZMod (normalized809Family x d n S hn β i).order)
    (hdeck : ∀ u ∈ A.base.source, A.base u = (normalized809Family x d n S hn β i).deck k u)
    (u : E4) (hu : u ∈ A.base.source) :
    transition g D5 hS hAb pos anchor hR D20 A u = originalChartNativeDeck x d n S anchor hn β i k := by
  rcases i with ⟨q | p,hq⟩ | a | j
  · have hid : ∀ z ∈ A.base.source, A.base z = z := by
      intro z hz
      rw [hdeck z hz]
      change (P026GG28CapGlobalOutgoing.gauge x d n S hn ⟨.inl q,hq⟩)
        ((P026GG28CapGlobalOutgoing.gauge x d n S hn ⟨.inl q,hq⟩).symm z) = z
      exact ContinuousLinearEquiv.apply_symm_apply _ z
    change outgoing anchor A u = LinearIsometryEquiv.refl ℝ _
    exact outgoing_identity anchor A hid u hu
  · change ZMod n at k
    let q : actual962FullPiece x d n := ⟨.inr p,hq⟩
    let e := P026GG28CapGlobalOutgoing.gauge x d n S hn q
    have hp : ∀ z ∈ A.base.source,
        P026GG28CapGlobalOutgoing.physicalLift x d n S hn q (A.base z) =
          (capFilledPositiveDeck x d n)^[k.val]
            (P026GG28CapGlobalOutgoing.physicalLift x d n S hn q z) := by
      intro z hz
      rw [hdeck z hz]
      change actual962Chart x d n hn q (e.symm (e (actual962Deck x d n hn q k (e.symm z)))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (actual962_deck_readback x d n hn q rfl k (e.symm z) (A.source hz).1).1
    change outgoing anchor A u = capAction (S := S) anchor k
    rw [outgoing, A.outgoing.index_deck k.val hp u hu]
    simp only [ZMod.natCast_zmod_val]
  · change ZMod n at k
    have hd : ∀ z ∈ A.base.source, A.base z = actual958AmbientCLE n k z := hdeck
    change incoming anchor A u = capAction (S := S) anchor k
    rw [incoming, A.incoming.index_deck k hd u hu]
  · rcases j with ⟨p,a⟩ | ⟨p,a⟩ <;> exact A.noncap.transition_deck anchor k hdeck u hu

end P026FullTransition
end KnotHolonomy.ContractRevision20261117.SourceForward0306
