import Retained1103ActualInjectivePatchCP1196
import Retained1103ActualNativeStabilizerCP1196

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

open GG08Reentry1038

theorem selected1103_retained_cp1196_actual_deck_disjoint (hn : 0 < n) (hS : S.GeometryConditions)
    (D : GG07Data x d n S hn)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩)))
    (z : E4) (hz : z ∈ (D.charts.chart i).domain)
    (hreg : (D.charts.chart i).projection z ∉ actualTwoCapDivisor x d S.completion) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let C := D.charts.chart i
    ∃ L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
        (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞,
      ∃ U : Set E4, IsOpen U ∧ z ∈ U ∧ U ⊆ L.source ∧
        U ⊆ (D.charts.chart i).domain ∧ InjOn L U ∧
        InjOn (D.charts.chart i).projection U ∧
        (∀ t ∈ U, (D.charts.chart i).projection t ∉ actualTwoCapDivisor x d S.completion) ∧
        (∀ t ∈ U, (retainedOriginalComplementInclusion x d S.completion D.charts.beta (L t)).val =
          (D.charts.chart i).projection t ) ∧
        Pairwise (fun k l : ZMod C.order => Disjoint (C.deck k '' U) (C.deck l '' U)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let C := D.charts.chart i
  obtain ⟨L,U,oU,zU,hL,hD,injL,injP,reg,post⟩ :=
    selected1103_retained_cp1196_actual_injective_patch x d n S hn hS D i p bp hi z hz hreg
  refine ⟨L,U,oU,zU,hL,hD,injL,injP,reg,post,?_⟩
  intro k l ne
  refine Set.disjoint_left.mpr ?_
  rintro q ⟨t,ht,htq⟩ ⟨s,hs,hsq⟩
  have eq : C.deck k t = C.deck l s := htq.trans hsq.symm
  have same : t = s := injP ht hs (calc
    C.projection t = C.projection (C.deck k t) := (C.deck_projection k t (hD ht)).symm
    _ = C.projection (C.deck l s) := congrArg C.projection eq
    _ = C.projection s := C.deck_projection l s (hD hs))
  subst s
  have fix : C.deck (-l + k) t = t := calc
    C.deck (-l + k) t = C.deck (-l) (C.deck k t) := C.deck_add (-l) k t (hD ht)
    _ = C.deck (-l) (C.deck l t) := congrArg (C.deck (-l)) eq
    _ = C.deck (-l + l) t := (C.deck_add (-l) l t (hD ht)).symm
    _ = t := by rw [neg_add_cancel, C.deck_zero t (hD ht)]
  have zero : -l + k = 0 :=
    selected1103_retained_cp1196_off_divisor_stabilizer x d n S hn hS D i p bp hi t (hD ht) (reg t ht) (-l + k) fix
  apply ne
  calc
    k = l + (-l + k) := by rw [← add_assoc, add_neg_cancel, zero_add]
    _ = l := by rw [zero, add_zero]

#print axioms selected1103_retained_cp1196_actual_deck_disjoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306
