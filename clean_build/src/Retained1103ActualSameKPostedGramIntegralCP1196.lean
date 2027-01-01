import Retained1103ActualSameKPhysicalCOVCP1196V2
import Retained1103ActualSameKPostedMuCP1196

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

open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001

/-- Compare literal posted physical mass and native Gram mass on the single cut. -/
theorem selected1103_retained_cp1196_same_k_posted_gram_integral
    (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (μ : Measure (ActualTwoCapAttachment x d S.completion))
    (hRet : μ.restrict (Set.range (retainedOriginalInclusion x d S.completion D.charts.beta)) =
      actualRetainedOriginalMeasureOnX x d S D.charts.beta)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩))) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := capFilledChartedSpace x d n hn
    let := capFilledIsManifold x d n hn
    ∀ (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion)),
      ActualSameCapMetricRestrictions x d n S hn g D.charts.beta gX →
      ∀ z ∈ (D.charts.chart i).domain,
        (D.charts.chart i).projection z ∉ actualTwoCapDivisor x d S.completion →
        ∃ L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
            (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞,
          ∃ W : Set E4, IsOpen W ∧ z ∈ W ∧ W ⊆ L.source ∧
            W ⊆ (D.charts.chart i).domain ∧ InjOn L W ∧
            InjOn (D.charts.chart i).projection W ∧
            (∀ t ∈ W, (D.charts.chart i).projection t ∉ actualTwoCapDivisor x d S.completion) ∧
            (∀ t ∈ W, (retainedOriginalComplementInclusion x d S.completion D.charts.beta (L t)).val =
              (D.charts.chart i).projection t) ∧
            let H := actualRetainedOriginalPoint x d n S D.charts.beta ∘ L
            let e := extChartAt (𝓡 4) (H z)
            let F := fun t => (retainedOriginalComplementInclusion x d S.completion D.charts.beta (L t)).val
            ∀ K : Set E4, MeasurableSet K → K ⊆ W ∩ H ⁻¹' e.source →
              μ (F '' K) =
                ∫⁻ t in K, gg09_1048GramDensity (M.metric.tensor i) t := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  intro _ambientCharts _ambientManifold _filledCharts _filledManifold gX res z hz reg
  obtain ⟨L,W,oW,zW,hLW,hWD,injL,injP,hReg,hPost,cov⟩ :=
    selected1103_retained_cp1196_same_k_physical_covar x d n S hn hS g D M i p bp hi gX res z hz reg
  refine ⟨L,W,oW,zW,hLW,hWD,injL,injP,hReg,hPost,?_⟩
  intro H e F K mK hK
  calc
    μ (F '' K) = S.measure (H '' K) :=
      selected1103_retained_cp1196_same_k_posted_mu x d n S hn D μ hRet L W hLW z K mK hK
    _ = ∫⁻ t in K, gg09_1048GramDensity (M.metric.tensor i) t :=
      cov K mK hK

#print axioms selected1103_retained_cp1196_same_k_posted_gram_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306
