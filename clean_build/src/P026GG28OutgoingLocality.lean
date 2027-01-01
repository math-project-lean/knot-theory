import Native1005GaugePartial
import P026GG28ArrowLocality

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

namespace P026GG28OutgoingLocality
open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry1002 Geometry.GG02.Reentry1005 Geometry.GG02.Reentry983
open P026GG28AtlasLocality P026GG28ArrowLocality

/-- A selected outgoing deck is an actual positive iterate on the same
original filled cover. A regular sheet contributes exponent zero. -/
theorem normalized_deck_physical
    (hn : 0 < n) (q : actual962FullPiece x d n)
    (k : ZMod (outgoing809NormalizedChart x d n S hn q).order) :
    let g := retained950NativeGauge
      (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)
    ∃ m : ℕ, ∀ v ∈ (outgoing809NormalizedChart x d n S hn q).domain,
      actual962Chart x d n hn q
        (g.symm ((outgoing809NormalizedChart x d n S hn q).deck k v)) =
      (capFilledPositiveDeck x d n)^[m] (actual962Chart x d n hn q (g.symm v)) := by
  intro g
  rcases q with ⟨e | p, hq⟩
  · refine ⟨0, ?_⟩
    intro v hv
    change actual962Chart x d n hn ⟨Sum.inl e, hq⟩
      (g.symm (g (g.symm v))) = actual962Chart x d n hn ⟨Sum.inl e, hq⟩ (g.symm v)
    rw [g.symm_apply_apply]
  · refine ⟨k.val, ?_⟩
    intro v hv
    change actual962Chart x d n hn ⟨Sum.inr p, hq⟩
      (g.symm (g (actual962Deck x d n hn ⟨Sum.inr p, hq⟩ k (g.symm v)))) = _
    rw [g.symm_apply_apply]
    exact (actual962_deck_readback x d n hn ⟨Sum.inr p, hq⟩ rfl k (g.symm v) hv.1).1

/-- Arbitrary outgoing-cap arrows locally read as a constant actual positive
iterate on the original cyclic branched cover, including both axis and ordinary
chart centres. -/
theorem outgoing_pair_locally_physical_deck
    (hn : 0 < n) (q r : actual962FullPiece x d n)
    (P : OpenPartialHomeomorph E4 E4)
    (smooth : ContDiffOn ℝ ∞ P P.source)
    (source : P.source ⊆ (outgoing809NormalizedChart x d n S hn q).domain)
    (target : P.target ⊆ (outgoing809NormalizedChart x d n S hn r).domain)
    (projection : ∀ u ∈ P.source,
      (outgoing809NormalizedChart x d n S hn r).projection (P u) =
      (outgoing809NormalizedChart x d n S hn q).projection u)
    (z : E4) (hz : z ∈ P.source) :
    let ga := retained950NativeGauge
      (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)
    let gb := retained950NativeGauge
      (actual950OutgoingWeight x d n hn r (outgoing809SignData x d n S hn r).center)
    ∃ m : ℕ, ∀ᶠ u in 𝓝 z,
      actual962Chart x d n hn r (gb.symm (P u)) =
        (capFilledPositiveDeck x d n)^[m] (actual962Chart x d n hn q (ga.symm u)) := by
  intro ga gb
  let C := outgoing809NormalizedChart x d n S hn q
  let D := outgoing809NormalizedChart x d n S hn r
  have hzC : z ∈ C.domain := source hz
  have hzD : P z ∈ D.domain := target (P.map_source hz)
  obtain ⟨k, U, oU, zU, subC, subQ, mapsQ, hit, projQ⟩ :=
    actual950_registered_outgoing_local_lift x d n S hn q r
      (ga.symm z) (gb.symm (P z)) hzC.1 hzD.1 (projection z hz).symm
  let Q := actual950OutgoingOverlap x d n hn q r k
  let R := gauge1005Partial ga gb Q
  have rz : z ∈ R.source := (gauge1005_source ga gb Q z).mpr (subQ zU)
  have rzval : R z = P z := by
    rw [gauge1005_apply, hit, gb.apply_symm_apply]
  have sm := actual950_outgoing_overlap_smooth x d n hn q r k
  have smR := gauge1005_smooth ga gb Q sm.1 sm.2
  let W := R.source ∩ (C.domain ∩ (R ⁻¹' D.domain ∩ ga.symm ⁻¹' U))
  have oW : IsOpen W := by
    have h := R.continuousOn.isOpen_inter_preimage R.open_source D.domain_open
    have h2 := oU.preimage ga.symm.continuous
    simpa only [W, inter_assoc, inter_comm, inter_left_comm] using (C.domain_open.inter h2).inter h
  have wz : z ∈ W := ⟨rz, hzC, by change R z ∈ D.domain; rw [rzval]; exact hzD, zU⟩
  let N := R.restr W
  have ns : N.source = W := by
    change R.source ∩ interior W = W
    rw [oW.interior_eq]
    exact inter_eq_right.mpr inter_subset_left
  have nz : z ∈ N.source := ns.symm ▸ wz
  have nt : N.target ⊆ D.domain := by
    intro u hu
    have h : R (R.symm u) ∈ D.domain := (interior_subset hu.2).2.2.1
    rwa [R.right_inv hu.1] at h
  have pn : ∀ u ∈ P.source, u ∈ N.source →
      D.projection (P u) = D.projection (N u) := by
    intro u hu hnU
    have hW : u ∈ W := ns ▸ hnU
    have hN : D.projection (N u) = C.projection u := by
      change (actual966ChartAt x d n S hn r).projection (gb.symm (gb (Q (ga.symm u)))) = _
      rw [gb.symm_apply_apply]
      exact projQ (ga.symm u) hW.2.2.2
    exact (projection u hu).trans hN.symm
  obtain ⟨l, near⟩ := maps_locally_target_deck D P N smooth
    (smR.2.mono (fun _ h => h.1)) target nt pn
    (outgoing_has_local_deck_lifts x d n S hn r) z hz nz
  obtain ⟨m, mread⟩ := normalized_deck_physical x d n S hn r l
  refine ⟨m + k.val, ?_⟩
  filter_upwards [near, N.open_source.mem_nhds nz] with u hu hnU
  rw [hu]
  rw [mread (N u) (nt (N.map_source hnU))]
  have hW : u ∈ W := ns ▸ hnU
  have rawN : gb.symm (N u) = Q (ga.symm u) := by
    change gb.symm (gb (Q (ga.symm u))) = _
    exact gb.symm_apply_apply _
  rw [rawN, actual950_outgoing_overlap_readback x d n hn q r k
    (ga.symm u) (subQ hW.2.2.2), Function.iterate_add_apply]

#print axioms normalized_deck_physical
#print axioms outgoing_pair_locally_physical_deck
end P026GG28OutgoingLocality
end KnotHolonomy.ContractRevision20261117.SourceForward0306
