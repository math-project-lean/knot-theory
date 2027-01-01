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
namespace P026GG28RetainedExtension
open Registry809 P026GG28AtlasLocality P026GG28ArrowLocality P026GG28DeckLinear
open Geometry.GG02.Reentry982 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG02.Reentry985 Geometry.GG02.Reentry996 Geometry.GG02.OriginalFrame809

/-- An arbitrary retained-to-retained normalized native map is locally the
actual original atlas overlap followed by one original target deck. -/
theorem retained_local_original_reference
    (hn : 0 < n) (β : ℝ) (p q : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (bq : retained949Domain x d n S q)
    (P : OpenPartialHomeomorph E4 E4)
    (smooth : ContDiffOn ℝ ∞ P P.source)
    (source : P.source ⊆ (retained809NormalizedChart x d n S hn β p bp).domain)
    (target : P.target ⊆ (retained809NormalizedChart x d n S hn β q bq).domain)
    (projection : ∀ u ∈ P.source,
      (retained809NormalizedChart x d n S hn β q bq).projection (P u) =
      (retained809NormalizedChart x d n S hn β p bp).projection u)
    (z : E4) (hz : z ∈ P.source) :
    let ga := retained950NativeGauge (retained984Weight x d n S p bp.val)
    let gb := retained950NativeGauge (retained984Weight x d n S q bq.val)
    ∃ (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
      (k : ZMod n) (U : Set E4),
      IsOpen U ∧ z ∈ U ∧ U ⊆ P.source ∧
      (∀ u ∈ U, ga.symm u ∈ F.change.source) ∧
      (∀ u ∈ U, gb.symm (P u) =
        deckCoordinates n (k.val : ℤ) (F.change (ga.symm u))) := by
  intro ga gb
  let C := retained809NormalizedChart x d n S hn β p bp
  let D := retained809NormalizedChart x d n S hn β q bq
  obtain ⟨hs, hps, _, _⟩ := retained996_readback x d n S hn β p bp z (source hz)
  obtain ⟨ht, hpt, _, _⟩ := retained996_readback x d n S hn β q bq (P z)
    (target (P.map_source hz))
  have same : retained949Map x d n S p ⟨ga.symm z, hs⟩ =
      retained949Map x d n S q ⟨gb.symm (P z), ht⟩ :=
    hps.symm.trans ((projection z hz).symm.trans hpt)
  obtain ⟨F, hF, Fvalue, _, Fprojection⟩ := retained982_actual_sameX_overlap x d n S p q
    ⟨ga.symm z, hs⟩ ⟨gb.symm (P z), ht⟩ same
  let a := retained984Weight x d n S p bp.val
  let b := retained984Weight x d n S q bq.val
  let Q₀ := retained985Partial F a b Set.univ isOpen_univ
  have Q₀value (u : E4) : Q₀ u = gb (F.change (ga.symm u)) := rfl
  have hQ₀ : z ∈ Q₀.source := by
    have h := (retained985_source F a b Set.univ isOpen_univ (ga.symm z)).mpr
      ⟨Set.mem_univ _, hF⟩
    change ga (ga.symm z) ∈ Q₀.source at h
    rwa [ga.apply_symm_apply] at h
  have hit : Q₀ z = P z := by
    rw [Q₀value, Fvalue, gb.apply_symm_apply]
  have rawSource : ∀ u ∈ Q₀.source, ga.symm u ∈ F.change.source := by
    intro u hu
    have h : ga (ga.symm u) ∈ Q₀.source := by simpa only [ga.apply_symm_apply] using hu
    exact ((retained985_source F a b Set.univ isOpen_univ (ga.symm u)).mp h).2
  let U₀ := Q₀.source ∩ (C.domain ∩ Q₀ ⁻¹' D.domain)
  have oU₀ : IsOpen U₀ := by
    change IsOpen (Q₀.source ∩ (C.domain ∩ Q₀ ⁻¹' D.domain))
    have h := Q₀.continuousOn.isOpen_inter_preimage Q₀.open_source D.domain_open
    simpa only [inter_assoc, inter_comm, inter_left_comm] using C.domain_open.inter h
  have hzU₀ : z ∈ U₀ := by
    refine ⟨hQ₀, source hz, ?_⟩
    change Q₀ z ∈ D.domain
    rw [hit]
    exact target (P.map_source hz)
  let Q := Q₀.restr U₀
  have hQ : z ∈ Q.source := by
    change z ∈ Q₀.source ∩ interior U₀
    rw [oU₀.interior_eq]
    exact ⟨hQ₀, hzU₀⟩
  have targetQ : Q.target ⊆ D.domain := by
    intro u hu
    have h : Q₀ (Q₀.symm u) ∈ D.domain := (interior_subset hu.2).2.2
    rwa [Q₀.right_inv hu.1] at h
  have inverseQ : ContDiffOn ℝ ∞ Q.symm Q.target :=
    (retained985_smooth F a b Set.univ isOpen_univ).2.mono (fun _ hu => hu.1)
  have projectionQ : ∀ u ∈ Q.source, D.projection (Q u) = C.projection u := by
    intro u hu
    have hcu : u ∈ C.domain := (interior_subset hu.2).2.1
    obtain ⟨hsu, hpsu, _, _⟩ := retained996_readback x d n S hn β p bp u hcu
    obtain ⟨htu, hptu, _, _⟩ := retained996_readback x d n S hn β q bq (Q u)
      (targetQ (Q.map_source hu))
    obtain ⟨htF, hmap⟩ := Fprojection ⟨ga.symm u, hsu⟩ (rawSource u hu.1)
    have raw : gb.symm (Q u) = F.change (ga.symm u) := by
      change gb.symm (gb (F.change (ga.symm u))) = _
      rw [gb.symm_apply_apply]
    have subeq : (⟨gb.symm (Q u), htu⟩ : retained949Domain x d n S q) =
        ⟨F.change (ga.symm u), htF⟩ := Subtype.ext raw
    exact hptu.trans ((congrArg (retained949Map x d n S q) subeq).trans
      (hmap.trans hpsu.symm))
  obtain ⟨k, near⟩ := maps_locally_target_deck D P Q smooth inverseQ target targetQ
    (fun u hu hq => (projection u hu).trans (projectionQ u hq).symm)
    (retained_normalized_self_lift_locally_deck x d n S hn β q bq) z hz hQ
  have rawNear : ∀ᶠ u in 𝓝 z, gb.symm (P u) =
      deckCoordinates n (k.val : ℤ) (F.change (ga.symm u)) := by
    filter_upwards [near] with u hu
    have h := congrArg gb.symm hu
    change gb.symm (P u) =
      gb.symm (gb (retained949Deck n k (gb.symm (gb (F.change (ga.symm u)))))) at h
    simp only [gb.symm_apply_apply] at h
    change gb.symm (P u) = deckCoordinates n (k.val : ℤ) (F.change (ga.symm u)) at h
    exact h
  have nearP : ∀ᶠ u in 𝓝 z, u ∈ P.source := P.open_source.mem_nhds hz
  have nearQ : ∀ᶠ u in 𝓝 z, u ∈ Q.source := Q.open_source.mem_nhds hQ
  obtain ⟨U, sub, oU, zU⟩ := mem_nhds_iff.mp (nearP.and (nearQ.and rawNear))
  exact ⟨F, k, U, oU, zU, fun _ hu => (sub hu).1,
    fun u hu => rawSource u (sub hu).2.1.1, fun _ hu => (sub hu).2.2⟩

#print axioms retained_local_original_reference
end P026GG28RetainedExtension
end KnotHolonomy.ContractRevision20261117.SourceForward0306
