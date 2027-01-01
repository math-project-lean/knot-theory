import Selected1029RetainedTensor
import Retained1038RegularPieceV2
import Selected1061QuotientNullV2

set_option maxHeartbeats 8000000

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

/-- The literal selected retained projection has a smooth injective
local lift to the original retained piece at each of its regular points.
The local lift is the actual composition through the physical complement. -/
theorem selected1103_retained_cp1196_actual_injective_patch (hn : 0 < n) (hS : S.GeometryConditions)
    (D : GG07Data x d n S hn)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩)))
    (z : E4) (hz : z ∈ (D.charts.chart i).domain)
    (hreg : (D.charts.chart i).projection z ∉ actualTwoCapDivisor x d S.completion) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    ∃ L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
        (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞,
      ∃ U : Set E4, IsOpen U ∧ z ∈ U ∧ U ⊆ L.source ∧
        U ⊆ (D.charts.chart i).domain ∧ InjOn L U ∧
        InjOn (D.charts.chart i).projection U ∧
        (∀ t ∈ U, (D.charts.chart i).projection t ∉ actualTwoCapDivisor x d S.completion) ∧
        ∀ t ∈ U, (retainedOriginalComplementInclusion x d S.completion D.charts.beta (L t)).val =
          (D.charts.chart i).projection t := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  have ci : D.charts.chart i = retained809NormalizedChart x d n S hn D.charts.beta p bp :=
    (selected1029_retained_full_tensor x d n S hn hS D i p bp hi).1
  have hz' : z ∈ (retained809NormalizedChart x d n S hn D.charts.beta p bp).domain :=
    congrArg (fun C => C.domain) ci ▸ hz
  have reg' : (retained809NormalizedChart x d n S hn D.charts.beta p bp).projection z ∉
      actualTwoCapDivisor x d S.completion :=
    congrArg (fun C => C.projection z) ci ▸ hreg
  obtain ⟨P, hzP, post⟩ := D.charts.regular_Xreg i z hz hreg
  obtain ⟨b, hb, _⟩ := retained1038_actual_regular_piece x d n S hn D.charts.beta p bp z hz' reg'
  let C := retainedPieceDiffeomorph x d S.completion D.charts.beta b
  have hc : (C : retainedOriginalComplementOpen x d S.completion D.charts.beta →
      ActualTwoCapComplement x d S.completion) =
      retainedOriginalComplementInclusion x d S.completion D.charts.beta :=
    funext (retainedPieceDiffeomorph_apply x d S.completion D.charts.beta b)
  have pb : P z = C b := by
    rw [hc]
    apply Subtype.ext
    exact (post z hzP hz).trans ((congrArg (fun C => C.projection z) ci).trans hb.symm)
  let L := P.trans C.symm
  have hzL : z ∈ L.source := by
    refine ⟨hzP, ?_⟩
    change P z ∈ C.target
    rw [pb]
    exact C.toOpenPartialHomeomorph.map_source
      (retainedPieceDiffeomorph_mem_source x d S.completion D.charts.beta b b)
  let Cnative := D.charts.chart i
  let U0 : Set E4 := L.source ∩ Cnative.domain
  let Δ := actualTwoCapDivisor x d S.completion
  let U : Set E4 := U0 ∩ Cnative.projection ⁻¹' Δᶜ
  have hU0 : IsOpen U0 :=
    L.toOpenPartialHomeomorph.open_source.inter Cnative.domain_open
  have hU : IsOpen U :=
    (Cnative.projection_continuous.mono (show U0 ⊆ Cnative.domain from inter_subset_right)).isOpen_inter_preimage hU0 (actualTwoCapDivisor_isClosed x d S.completion).isOpen_compl
  have hSource : U ⊆ L.source := fun _ ht => ht.1.1
  have hDom : U ⊆ Cnative.domain := fun _ ht => ht.1.2
  have hInj : InjOn Cnative.projection U := by
    intro t ht w hw ep
    have hP : P t = P w := by
      apply Subtype.ext
      exact (post t ht.1.1.1 (hDom ht)).trans
        (ep.trans (post w hw.1.1.1 (hDom hw)).symm)
    exact P.toOpenPartialHomeomorph.injOn ht.1.1.1 hw.1.1.1 hP
  refine ⟨L,U,hU,⟨⟨hzL,hz⟩,hreg⟩,hSource,hDom,
    L.toOpenPartialHomeomorph.injOn.mono hSource,hInj,(fun _ ht => ht.2),?_⟩
  intro t ht
  have htP : t ∈ P.source := ht.1.1.1
  have htC : P t ∈ C.target := ht.1.1.2
  have eq : C (L t) = P t := C.toOpenPartialHomeomorph.right_inv htC
  rw [hc] at eq
  exact (congrArg Subtype.val eq).trans (post t htP (hDom ht))

#print axioms selected1103_retained_cp1196_actual_injective_patch
end KnotHolonomy.ContractRevision20261117.SourceForward0306
