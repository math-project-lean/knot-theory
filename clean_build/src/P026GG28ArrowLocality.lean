import P026GG28AtlasLocality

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




namespace P026GG28ArrowLocality
open Registry809 GG07Reentry998 P026GG28AtlasLocality

/-- Projection comparison against a genuine local reference map; orientation
and source-chart packaging are unnecessary for the local deck argument. -/
theorem maps_locally_target_deck
    {M : Type*} [TopologicalSpace M] (C : Native949ChartData M)
    (P Q : OpenPartialHomeomorph E4 E4)
    (smooth : ContDiffOn ℝ ∞ P P.source)
    (inverseSmooth : ContDiffOn ℝ ∞ Q.symm Q.target)
    (targetP : P.target ⊆ C.domain) (targetQ : Q.target ⊆ C.domain)
    (projection : ∀ u ∈ P.source, u ∈ Q.source →
      C.projection (P u) = C.projection (Q u))
    (locality : HasLocalDeckLifts C)
    (z : E4) (hP : z ∈ P.source) (hQ : z ∈ Q.source) :
    ∃ k : ZMod C.order, (P : E4 → E4) =ᶠ[𝓝 z] fun u => C.deck k (Q u) := by
  let U : Set E4 := Q.target ∩ Q.symm ⁻¹' P.source
  have oU : IsOpen U :=
    Q.continuousOn_symm.isOpen_inter_preimage Q.open_target P.open_source
  let f : E4 → E4 := P ∘ Q.symm
  have hf : ContDiffOn ℝ ∞ f U :=
    smooth.comp (inverseSmooth.mono inter_subset_left) (fun _ hw => hw.2)
  have source : U ⊆ C.domain := fun _ hw => targetQ hw.1
  have target : MapsTo f U C.domain := fun _ hw => targetP (P.map_source hw.2)
  have eq : ∀ w ∈ U, C.projection (f w) = C.projection w := by
    intro w hw
    have h := projection (Q.symm w) hw.2 (Q.map_target hw.1)
    rwa [Q.right_inv hw.1] at h
  have hz : Q z ∈ U := by
    refine ⟨Q.map_source hQ, ?_⟩
    change Q.symm (Q z) ∈ P.source
    rwa [Q.left_inv hQ]
  obtain ⟨k, near⟩ := locality U oU f hf source target eq (Q z) hz
  refine ⟨k, ?_⟩
  have pulled := near.comp_tendsto (Q.continuousAt hQ)
  filter_upwards [pulled, Q.eventually_left_inverse hQ] with w heq hinv
  change P (Q.symm (Q w)) = C.deck k (Q w) at heq
  rwa [hinv] at heq

/-- Any two actual smooth projection-intertwining arrows with the same endpoints
are locally related by one deck of their actual target chart. -/
theorem arrows_locally_target_deck
    {M : Type*} [TopologicalSpace M] {ι : Type*}
    (C : ι → Native949ChartData M)
    (a b : Native950Arrow (fun i => (C i).domain) (fun i => (C i).projection))
    (sourceChart : a.sourceChart = b.sourceChart)
    (targetChart : a.targetChart = b.targetChart)
    (locality : HasLocalDeckLifts (C b.targetChart))
    (z : E4) (ha : z ∈ a.map.source) (hb : z ∈ b.map.source) :
    ∃ k : ZMod (C b.targetChart).order,
      (a.map : E4 → E4) =ᶠ[𝓝 z] fun u => (C b.targetChart).deck k (b.map u) := by
  let U : Set E4 := b.map.target ∩ b.map.symm ⁻¹' a.map.source
  have oU : IsOpen U :=
    b.map.continuousOn_symm.isOpen_inter_preimage b.map.open_target a.map.open_source
  let f : E4 → E4 := a.map ∘ b.map.symm
  have hf : ContDiffOn ℝ ∞ f U :=
    a.smooth.comp (b.smooth_inverse.mono inter_subset_left) (fun _ hw => hw.2)
  have source : U ⊆ (C b.targetChart).domain :=
    fun _ hw => b.target_subset hw.1
  have target : MapsTo f U (C b.targetChart).domain := by
    intro w hw
    change a.map (b.map.symm w) ∈ (C b.targetChart).domain
    rw [← targetChart]
    exact a.target_subset (a.map.map_source hw.2)
  have projection : ∀ w ∈ U, (C b.targetChart).projection (f w) =
      (C b.targetChart).projection w := by
    intro w hw
    have h₁ := a.projection_eq (b.map.symm w) hw.2
    have h₂ := b.projection_eq (b.map.symm w) (b.map.map_target hw.1)
    rw [sourceChart, targetChart] at h₁
    rw [b.map.right_inv hw.1] at h₂
    exact h₁.trans h₂.symm
  have hz : b.map z ∈ U := by
    refine ⟨b.map.map_source hb, ?_⟩
    change b.map.symm (b.map z) ∈ a.map.source
    rwa [b.map.left_inv hb]
  obtain ⟨k, near⟩ := locality U oU f hf source target projection (b.map z) hz
  refine ⟨k, ?_⟩
  have pulled := near.comp_tendsto (b.map.continuousAt hb)
  filter_upwards [pulled, b.map.eventually_left_inverse hb] with w heq hinv
  change a.map (b.map.symm (b.map w)) = (C b.targetChart).deck k (b.map w) at heq
  rwa [hinv] at heq

/-- All arrows of the exact original selected GG07 atlas satisfy the local
classification, not only the constructors used to prove chart coverage. -/
theorem selected_arrows_locally_target_deck
    (hn : 0 < n) (D : GG07Data x d n S hn)
    (a b : D.native.Arrow)
    (sourceChart : D.native.sourceChart a = D.native.sourceChart b)
    (targetChart : D.native.targetChart a = D.native.targetChart b)
    (z : D.native.Model) (ha : z ∈ D.native.arrowDomain a)
    (hb : z ∈ D.native.arrowDomain b) :
    ∃ k : ZMod (D.native.order (D.native.targetChart b)),
      D.native.arrow a =ᶠ[𝓝 z]
        fun u => D.native.deck (D.native.targetChart b) k (D.native.arrow b u) := by
  let C := fun i : Fin D.charts.finite.size =>
    Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn
      D.charts.beta (D.charts.finite.index i)
  exact arrows_locally_target_deck C a b sourceChart targetChart
    (normalized_has_local_deck_lifts x d n S hn D.charts.beta
      (D.charts.finite.index b.targetChart)) z ha hb

#print axioms selected_arrows_locally_target_deck
end P026GG28ArrowLocality
end KnotHolonomy.ContractRevision20261117.SourceForward0306
