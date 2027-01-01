import Retained1103ActualSameKPostedBorelCP1196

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

open GG08Reentry1033 GG08Reentry1038

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩

open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001

/-- Read the original retained restriction at the literal posting of the
input cut K, using the same retained lift and its actual ambient image. -/
theorem selected1103_retained_cp1196_same_k_posted_mu (hn : 0 < n)
    (D : GG07Data x d n S hn)
    (μ : Measure (ActualTwoCapAttachment x d S.completion))
    (hRet : μ.restrict (Set.range (retainedOriginalInclusion x d S.completion D.charts.beta)) =
      actualRetainedOriginalMeasureOnX x d S D.charts.beta) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    ∀ (L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
        (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞)
      (W : Set E4), W ⊆ L.source →
      ∀ z : E4,
        let β := D.charts.beta
        let H := actualRetainedOriginalPoint x d n S β ∘ L
        let e := extChartAt (𝓡 4) (H z)
        let F := fun t => (retainedOriginalComplementInclusion x d S.completion β (L t)).val
        ∀ K : Set E4, MeasurableSet K → K ⊆ W ∩ H ⁻¹' e.source →
          μ (F '' K) = S.measure (H '' K) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro _ambientCharts _ambientManifold L W hW z β H e F K mK hK
  let I := retainedOriginalInclusion x d S.completion β
  let R := Set.range I
  have mR : MeasurableSet R :=
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion β).isOpen_range.measurableSet
  have sub : F '' K ⊆ R := by
    rintro _ ⟨t,_,rfl⟩
    let j : retainedOriginalOpen x d S.completion β := ⟨(L t).val.val, by
      have h := (L t).property
      change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime
        d.disk (L t).val.val.val < 2 + β at h ⊢
      exact h⟩
    exact ⟨j,rfl⟩
  have ret : μ (F '' K) = actualRetainedOriginalMeasureOnX x d S β (F '' K) := by
    have eRet := congrArg (fun η : Measure (ActualTwoCapAttachment x d S.completion) => η (F '' K)) hRet
    change (μ.restrict R) (F '' K) = _ at eRet
    rw [Measure.restrict_apply' mR, inter_eq_left.mpr sub] at eRet
    exact eRet
  let inc : ASDGeometry.Complement S.completion → Completion.Ambient d.disk := Subtype.val
  have post := selected1103_retained_cp1196_same_k_posted_borel x d n S hn D L W hW z K mK hK
  have pre : inc ⁻¹' (inc '' (H '' K)) = H '' K := by
    ext y
    constructor
    · rintro ⟨q,hq,heq⟩
      exact (Subtype.val_injective heq) ▸ hq
    · intro hy
      exact ⟨y,hy,rfl⟩
  calc
    μ (F '' K) = actualRetainedOriginalMeasureOnX x d S β (F '' K) := ret
    _ = originalAmbientPhysicalMeasure S
        (retainedOriginalAmbientPoint x d S.completion β ''
          (retainedOriginalInclusion x d S.completion β ⁻¹' (F '' K))) :=
      actualRetainedOriginalMeasureOnX_apply x d S β (F '' K)
    _ = originalAmbientPhysicalMeasure S (inc '' (H '' K)) :=
      congrArg (originalAmbientPhysicalMeasure S) post.2.1
    _ = S.measure (inc ⁻¹' (inc '' (H '' K))) :=
      originalAmbientPhysicalMeasure_apply S _ post.2.2.2
    _ = S.measure (H '' K) := congrArg S.measure pre

#print axioms selected1103_retained_cp1196_same_k_posted_mu
end KnotHolonomy.ContractRevision20261117.SourceForward0306
