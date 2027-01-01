import Selected1103ActualFourChartDispatch
import Retained1103ActualFiniteNormalizedMeasureSum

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
open KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001

open Geometry.GG01

/-- Apply the exact all-chart dispatcher and finite sum to one and the same
original R013 completion witness, not to a new selected measure. -/
theorem selected1103_actual_same_r013_finite_package_fields
    (hS : S.GeometryConditions) (hn : 0 < n)
    (pos : PositiveNormalConvention S) (k : Circle) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := capFilledChartedSpace x d n hn
    let := capFilledIsManifold x d n hn
    ∃ (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (ν : Measure ClosedBall4) (β : ℝ)
      (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion))
      (μ : Measure (ActualTwoCapAttachment x d S.completion)),
      IsFiniteMeasure μ ∧ μ (actualTwoCapDivisor x d S.completion) = 0 ∧
      Measure.IsOpenPosMeasure μ ∧
      μ.restrict (actualMeasureOutgoing x d S.completion) =
        actualOutgoingMeasureOnX x d S.completion ν ∧
      μ.restrict (actualMeasureIncoming x d S.completion) =
        actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn) ∧
      μ.restrict (Set.range (retainedOriginalInclusion x d S.completion β)) =
        actualRetainedOriginalMeasureOnX x d S β ∧
      ∃ (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D),
        D.charts.beta = β ∧
        ActualSameCapMetricRestrictions x d n S hn g D.charts.beta gX ∧
        (∀ i : Fin D.charts.finite.size,
          let O := (D.charts.chart i).projection '' (D.charts.chart i).domain
          (actualNormalizedChartGram x d n S hn g D M i).restrict O = μ.restrict O) ∧
        ∃ F : Fin D.charts.finite.size → Set (ActualTwoCapAttachment x d S.completion),
          (∀ i, MeasurableSet (F i)) ∧
          (∀ i, F i ⊆ (D.charts.chart i).projection '' (D.charts.chart i).domain) ∧
          (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ (⋃ i, F i) = univ ∧
          let Q := Measure.sum
            (fun i => (actualNormalizedChartGram x d n S hn g D M i).restrict (F i))
          Q = μ ∧ ∀ f : ActualTwoCapAttachment x d S.completion → ℝ≥0∞,
            (∫⁻ y, f y ∂Q) = ∫⁻ y, f y ∂μ := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  obtain ⟨g,σ,ν,W,V,β,gX,μ,h,_axisOut,_axisIn,_axisCaps,nul,pm,_sigmaPos,_nuPos,_completion⟩ :=
    Geometry.GG02.exactR013_sameWitness_physicalMetricCompletionMeasure x d n S hS hn k
  obtain ⟨phys,hβ,hw,_hb,res,meas,fin,hOut,hIn,hRet⟩ := h
  have D1 := GG01Data.ofActual x d n hn S hS pos
  have D2 := GG02Data.ofPhysical x d n S hS hn k g σ ν W V β gX phys res
  have D3 := GG03Data.ofPhysical x d n S hS hn k g σ ν W V β phys D1 D2
  have D5 := GG05Data.ofRegistered x d n S hS hn k g σ ν W V β phys D3
  let A := GG06Data.ofActualSameBeta x d n S hn β hβ hw
  have eqA : A.beta = β := rfl
  have da : GG05Data x d n S hn g A.beta := by
    rw [eqA]
    exact D5
  let D := GG07Data.ofRegistered A g da
  have chart : D.charts = A := rfl
  have betaD : D.charts.beta = β :=
    (congrArg (fun a : GG06Data x d n S hn => a.beta) chart).trans eqA
  have resD : ActualSameCapMetricRestrictions x d n S hn g D.charts.beta gX := by
    rw [betaD]
    exact res
  let M := GG08Data.ofSameWitness x d n S hn hS k g σ ν W V phys D gX resD
  have measD : μ = actualDirectPhysicalMeasure x d S D.charts.beta ν
      (incomingActualPhysicalMeasure x d S hn) := by
    rw [betaD]
    exact meas
  have hRetD : μ.restrict (Set.range (retainedOriginalInclusion x d S.completion D.charts.beta)) =
      actualRetainedOriginalMeasureOnX x d S D.charts.beta := by
    rw [betaD]
    exact hRet
  have localEq := selected1103_actual_four_chart_dispatch
    x d n S hn hS k g σ ν W V phys D M μ measD hIn hRetD nul gX resD
  exact ⟨g,ν,β,gX,μ,fin,nul,pm,hOut,hIn,hRet,D,M,betaD,resD,localEq,
    selected1103_actual_finite_normalized_measure_sum x d n S hn g D M μ localEq⟩

#print axioms selected1103_actual_same_r013_finite_package_fields
end KnotHolonomy.ContractRevision20261117.SourceForward0306
