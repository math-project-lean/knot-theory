import Ordinary1103ActualSelectedPostedPoint
import Ordinary1103ActualGeometricTwoSlotsV2
import Mathlib.Topology.Bases
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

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


local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open GG08Reentry1032 GG08Reentry1040
open Filter
open scoped Topology
open Geometry.GG02.NormalizedFamily809

/-- Countable cover by the literal ordinary coordinate windows, together with
the exact native source readback required to apply the one-window equality.
Countability is obtained on native E4, not assumed for the actual attachment. -/
theorem selected1103_ordinary_actual_window_cover (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inr ⟨q,v⟩))) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := S.completion.ambientT2
    let r := (retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)).symm
    let H : E4 → ASDGeometry.Complement S.completion :=
      GG08Reentry1032.ordinary1032Parameter x d n S q v ∘ r
    let P := (D.charts.chart i).projection
    let U := (D.charts.chart i).domain
    let V := fun a : ASDGeometry.Complement S.completion => U ∩ H ⁻¹' (extChartAt (𝓡 4) a).source
    let W := fun a : ASDGeometry.Complement S.completion => P '' V a
    (∀ a, IsOpen (W a) ∧ U ∩ P ⁻¹' (W a) = V a) ∧
    ∃ T : Set (ASDGeometry.Complement S.completion), T.Countable ∧
      (⋃ a ∈ T, V a) = U ∧ (⋃ a ∈ T, W a) = P '' U := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  intro _ambientCharts _ambientManifold _ambientT2 r H P U V W
  obtain ⟨hH, injH, _⟩ :=
    selected1103_ordinary_actual_geometric_two_slots x d n S hn g D M i q v hi
  let I := retainedOriginalInclusion x d S.completion D.charts.beta
  let B := retainedOriginalAmbientPoint x d S.completion D.charts.beta
  let inc : ASDGeometry.Complement S.completion → Completion.Ambient d.disk := Subtype.val
  have injI : Function.Injective I :=
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion D.charts.beta).injective
  have injP : InjOn P U := by
    intro t ht z hz heq
    obtain ⟨j, hpost, hamb⟩ := selected1103_ordinary_actual_posted_point x d n S hn D i q v hi t ht
    obtain ⟨k, hpost', hamb'⟩ := selected1103_ordinary_actual_posted_point x d n S hn D i q v hi z hz
    have hI : I j = I k := hpost.trans (heq.trans hpost'.symm)
    have hjk : j = k := injI hI
    have hinc : inc (H t) = inc (H z) :=
      hamb.symm.trans ((congrArg B hjk).trans hamb')
    exact injH ht hz (Subtype.val_injective hinc)
  have oU : IsOpen U := (D.charts.chart i).domain_open
  have oV (a : ASDGeometry.Complement S.completion) : IsOpen (V a) :=
    hH.continuousOn.isOpen_inter_preimage oU (isOpen_extChartAt_source a)
  constructor
  · intro a
    refine ⟨(D.charts.chart i).projection_open (V a) (oV a) inter_subset_left, ?_⟩
    ext t
    constructor
    · rintro ⟨ht, z, hz, hp⟩
      have eq : z = t := injP hz.1 ht hp
      exact eq ▸ hz
    · intro ht
      exact ⟨ht.1, ⟨t, ht, rfl⟩⟩
  · have cover : (⋃ a, V a) = U := by
      ext t
      constructor
      · intro ht
        obtain ⟨a, ha⟩ := mem_iUnion.mp ht
        exact ha.1
      · intro ht
        exact mem_iUnion.mpr ⟨H t, ht, mem_extChartAt_source (H t)⟩
    obtain ⟨T, hT, hSubcover⟩ := TopologicalSpace.isOpen_iUnion_countable V oV
    have eqV : (⋃ a ∈ T, V a) = U := hSubcover.trans cover
    refine ⟨T, hT, eqV, ?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := mem_iUnion.mp hy
      obtain ⟨_, ⟨t, ht, hP⟩⟩ := mem_iUnion.mp ha
      exact ⟨t, ht.1, hP⟩
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ ⋃ a ∈ T, V a := eqV.symm ▸ ht
      obtain ⟨a, ha⟩ := mem_iUnion.mp ht'
      obtain ⟨haT, hta⟩ := mem_iUnion.mp ha
      exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haT, ⟨t, hta, rfl⟩⟩⟩

#print axioms selected1103_ordinary_actual_window_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306
