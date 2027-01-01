import P026GG28OutgoingLocality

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

namespace P026MixedOutgoingCompare
open P026GG28OutgoingLocality Filter

/-- Compare two genuine lifts into possibly different original outgoing
charts. The constant is an actual positive deck exponent on the filled cover. -/
theorem maps_locally_physical_deck
    (hn : 0 < n) (q r : actual962FullPiece x d n)
    (P R : OpenPartialHomeomorph E4 E4)
    (smooth : ContDiffOn ℝ ∞ P P.source)
    (inverseSmooth : ContDiffOn ℝ ∞ R.symm R.target)
    (targetP : P.target ⊆ (outgoing809NormalizedChart x d n S hn q).domain)
    (targetR : R.target ⊆ (outgoing809NormalizedChart x d n S hn r).domain)
    (projection : ∀ u ∈ P.source, u ∈ R.source →
      (outgoing809NormalizedChart x d n S hn q).projection (P u) =
      (outgoing809NormalizedChart x d n S hn r).projection (R u))
    (z : E4) (hP : z ∈ P.source) (hR : z ∈ R.source) :
    let gq := retained950NativeGauge
      (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)
    let gr := retained950NativeGauge
      (actual950OutgoingWeight x d n hn r (outgoing809SignData x d n S hn r).center)
    ∃ m : ℕ, ∀ᶠ u in 𝓝 z,
      actual962Chart x d n hn q (gq.symm (P u)) =
        (capFilledPositiveDeck x d n)^[m]
          (actual962Chart x d n hn r (gr.symm (R u))) := by
  intro gq gr
  let H := R.symm.trans P
  have hsm : ContDiffOn ℝ ∞ H H.source :=
    smooth.comp (inverseSmooth.mono (fun _ h => h.1)) (fun _ h => h.2)
  have hs : H.source ⊆ (outgoing809NormalizedChart x d n S hn r).domain :=
    fun _ h => targetR h.1
  have ht : H.target ⊆ (outgoing809NormalizedChart x d n S hn q).domain :=
    fun _ h => targetP h.1
  have hp : ∀ u ∈ H.source,
      (outgoing809NormalizedChart x d n S hn q).projection (H u) =
        (outgoing809NormalizedChart x d n S hn r).projection u := by
    intro u hu
    have h := projection (R.symm u) hu.2 (R.map_target hu.1)
    rwa [R.right_inv hu.1] at h
  have hz : R z ∈ H.source := by
    refine ⟨R.map_source hR, ?_⟩
    change R.symm (R z) ∈ P.source
    rwa [R.left_inv hR]
  obtain ⟨m, near⟩ := outgoing_pair_locally_physical_deck x d n S hn r q H hsm hs ht hp (R z) hz
  refine ⟨m, ?_⟩
  have pulled := (R.continuousAt hR).eventually near
  filter_upwards [pulled, R.eventually_left_inverse hR] with u he hi
  change actual962Chart x d n hn q (gq.symm (P (R.symm (R u)))) = _ at he
  rwa [hi] at he

#print axioms maps_locally_physical_deck
end P026MixedOutgoingCompare
end KnotHolonomy.ContractRevision20261117.SourceForward0306
