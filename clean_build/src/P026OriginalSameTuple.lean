import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG05
import Selected1103ActualSameR013FinitePackageFields
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG11
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OriginalSameTuple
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

/-- Preserve all the original simultaneous C0/R013 witnesses before any
consumer is called.  The finite atlas is selected exactly once, at the original
beta.  D5, the metric, the physical measure and D11 all refer to that same atlas.
This geometric construction has no late reduction or solution hypothesis. -/
theorem exists_original_C0
    (hS : S.GeometryConditions) (hn : 0 < n)
    (_hInput : SourceEndpointContracts.Task0306.Input)
    (_hAb : KnotHolonomy.FullContracts20261013.EndpointIndexContracts.AbelianBoundary S)
    (pos : PositiveNormalConvention S) (k : Circle) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := capFilledChartedSpace x d n hn
    let := capFilledIsManifold x d n hn
    (∀ p : Completion.Surface d.disk,
      0 < n ∧ (n : ℝ) * (x.omega : ℝ) = ((S.atlas.charts p).ell : ℝ)) ∧
    ∃ (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (σ : Measure (CapFilledCarrier x d n)) (ν : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4)
      (β : ℝ)
      (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion))
      (μ : Measure (ActualTwoCapAttachment x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g σ ν W V ∧
      0 < β ∧ β < capAttachmentWidth x d ∧ β ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g β gX ∧
      μ = actualDirectPhysicalMeasure x d S β ν (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure μ ∧ μ (actualTwoCapDivisor x d S.completion) = 0 ∧
      Measure.IsOpenPosMeasure μ ∧
      GG02Data x d n hn S g β ∧ GG03Data x d n S hn g β ∧
      GG05Data x d n S hn g β ∧ GG04BData x d n S hn g β ∧
      ∃ (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn g D7),
        D7.charts.beta = β ∧
        GG05Data x d n S hn g D7.charts.beta ∧
        ActualSameCapMetricRestrictions x d n S hn g D7.charts.beta gX ∧
        GG08Data.actual1049RegularLaw x d n S hn g D7 D8 gX ∧
        Nonempty (GG11Data x d n S hn g ν β μ D7 D8) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  obtain ⟨g,σ,ν,W,V,β,gX,μ,h,_axisOut,_axisIn,_axisCaps,nul,pm,
      _sigmaPos,_nuPos,_completion⟩ :=
    Geometry.GG02.exactR013_sameWitness_physicalMetricCompletionMeasure x d n S hS hn k
  obtain ⟨phys,hβ,hw,hb,res,meas,fin,hOut,hIn,hRet⟩ := h
  have D1 := GG01Data.ofActual x d n hn S hS pos
  have D2 := GG02Data.ofPhysical x d n S hS hn k g σ ν W V β gX phys res
  have D3 := GG03Data.ofPhysical x d n S hS hn k g σ ν W V β phys D1 D2
  have D5 := GG05Data.ofRegistered x d n S hS hn k g σ ν W V β phys D3
  have D4 := GG05Data.original04BView x d n S hn g β D5
  let A := GG06Data.ofActualSameBeta x d n S hn β hβ hw
  have eqA : A.beta = β := rfl
  have da : GG05Data x d n S hn g A.beta := by
    rw [eqA]
    exact D5
  let D7 := GG07Data.ofRegistered A g da
  have chart : D7.charts = A := rfl
  have betaD : D7.charts.beta = β :=
    (congrArg (fun a : GG06Data x d n S hn => a.beta) chart).trans eqA
  have D5D : GG05Data x d n S hn g D7.charts.beta := by
    rw [betaD]
    exact D5
  have resD : ActualSameCapMetricRestrictions x d n S hn g D7.charts.beta gX := by
    rw [betaD]
    exact res
  let D8 := GG08Data.ofSameWitness x d n S hn hS k g σ ν W V phys D7 gX resD
  have slots : GG08Data.actual1049RegularLaw x d n S hn g D7 D8 gX := by
    intro i z hz reg P zp post u v
    exact GG08Data.actual1049_regular_readback x d n S hn hS k g σ ν W V phys
      D7 D8 i z hz reg gX resD P zp post u v
  have measD : μ = actualDirectPhysicalMeasure x d S D7.charts.beta ν
      (incomingActualPhysicalMeasure x d S hn) := by
    rw [betaD]
    exact meas
  have hRetD : μ.restrict (Set.range (retainedOriginalInclusion x d S.completion D7.charts.beta)) =
      actualRetainedOriginalMeasureOnX x d S D7.charts.beta := by
    rw [betaD]
    exact hRet
  have localEq := selected1103_actual_four_chart_dispatch
    x d n S hn hS k g σ ν W V phys D7 D8 μ measD hIn hRetD nul gX resD
  obtain ⟨F,mF,sF,dF,cF,hQ,hint⟩ :=
    selected1103_actual_finite_normalized_measure_sum x d n S hn g D7 D8 μ localEq
  have once (y : ActualTwoCapAttachment x d S.completion) : ∃! i, y ∈ F i := by
    have hy : y ∈ ⋃ i, F i := cF.symm ▸ mem_univ y
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    refine ⟨i,hi,?_⟩
    intro j hj
    by_contra ne
    exact (Set.disjoint_left.mp (dF j i ne)) hj hi
  let pkg : NativeMeasureData x d n S hn g D7 D8 μ := {
    cell := F
    cellBorel := mF
    cellSub := sF
    cellDisjoint := dF
    cellCover := cF
    cellOnce := once
    chartOrder := fun i => ⟨D7.native.order_pos i,rfl⟩
    gramSmooth := fun i => (selected_realGram_smooth_positive x d n S hn g D7 D8 i).1
    gramPositive := fun i => (selected_realGram_smooth_positive x d n S hn g D7 D8 i).2
    gramAxisNull := actual_exhaustion_axis_null x d n S hn g D7 D8
    normalizedAxisNull := actual_normalized_chart_axis_null x d n S hn g D7 D8
    physicalAxisNull := nul
    fullChartReadback := localEq
    finite := fin
    integrationReadback := hQ
    lintegralReadback := hint }
  let D11 : GG11Data x d n S hn g ν β μ D7 D8 := {
    native := pkg
    betaEq := betaD
    outgoing := hOut
    incoming := hIn
    retained := hRet
    retainedTwoSlots := retained1065_original_native_metric_law x d n S hS
    retainedGramVolume := by
      intro a
      exact retained1065_original_Gram_volume x d n S hS a }
  exact ⟨fun p => ⟨(S.atlas.charts p).positive_order,
      (S.atlas.charts p).original_cover_integrality⟩,
    g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,fin,nul,pm,D2,D3,D5,D4,
    D7,D8,betaD,D5D,resD,slots,⟨D11⟩⟩

#print axioms exists_original_C0
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OriginalSameTuple
