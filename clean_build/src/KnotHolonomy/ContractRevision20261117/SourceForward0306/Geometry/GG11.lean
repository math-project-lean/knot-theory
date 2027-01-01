import Selected1103ActualSameR013FinitePackageFields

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

/- Elaborate the original dependent field propositions separately so the
structure elaborator does not repeatedly normalize their measure and manifold
instances while generating projection declarations. Definitions are ordinary
transparent constants with exactly the original field propositions. -/
namespace GG11Fields

def gramSmooth (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (selectedRealGram x d n S hn g D M i) (D.charts.chart i).domain

def gramPositive (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D) : Prop :=
  ∀ i y, y ∈ (D.charts.chart i).domain → 0 < selectedRealGram x d n S hn g D M i y

def gramAxisNull (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D) : Prop :=
  ∀ i, (((volume : Measure E4).restrict (D.charts.chart i).domain).withDensity
    (gg09_1048GramDensity (M.metric.tensor i))) (D.charts.axis i) = 0

def normalizedAxisNull (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D) : Prop :=
  ∀ i, actualNormalizedChartGram x d n S hn g D M i
    (actualTwoCapDivisor x d S.completion) = 0

def fullChartReadback (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (μ : Measure (ActualTwoCapAttachment x d S.completion)) : Prop :=
  ∀ i,
    let O := (D.charts.chart i).projection '' (D.charts.chart i).domain
    (actualNormalizedChartGram x d n S hn g D M i).restrict O = μ.restrict O

def integrationReadback (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (μ : Measure (ActualTwoCapAttachment x d S.completion))
    (cell : Fin D.charts.finite.size → Set (ActualTwoCapAttachment x d S.completion)) : Prop :=
  Measure.sum (fun i => (actualNormalizedChartGram x d n S hn g D M i).restrict (cell i)) = μ

def lintegralReadback (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (μ : Measure (ActualTwoCapAttachment x d S.completion))
    (cell : Fin D.charts.finite.size → Set (ActualTwoCapAttachment x d S.completion)) : Prop :=
  ∀ f : ActualTwoCapAttachment x d S.completion → ℝ≥0∞,
    (∫⁻ y, f y ∂(Measure.sum
      (fun i => (actualNormalizedChartGram x d n S hn g D M i).restrict (cell i)))) =
      ∫⁻ y, f y ∂μ

def outgoing (ν : Measure ClosedBall4) (μ : Measure (ActualTwoCapAttachment x d S.completion)) : Prop :=
  μ.restrict (actualMeasureOutgoing x d S.completion) =
    actualOutgoingMeasureOnX x d S.completion ν

def incoming (hn : 0 < n) (μ : Measure (ActualTwoCapAttachment x d S.completion)) : Prop :=
  μ.restrict (actualMeasureIncoming x d S.completion) =
    actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn)

def retained (β : ℝ) (μ : Measure (ActualTwoCapAttachment x d S.completion)) : Prop :=
  μ.restrict (Set.range (retainedOriginalInclusion x d S.completion β)) =
    actualRetainedOriginalMeasureOnX x d S β

def retainedGramVolume : Prop :=
  let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    ∀ a : ASDGeometry.Complement S.completion,
      Measure.map (extChartAt (𝓡 4) a) (S.measure.restrict (extChartAt (𝓡 4) a).source) =
        ((volume : Measure E4).withDensity (fun y => ENNReal.ofReal (Real.sqrt
          (ASDGeometry.chartMetricGram S.completion S.metricData.metric a y).det))).restrict
          (extChartAt (𝓡 4) a).target

end GG11Fields

/-- The normalized integration, finite assignment, readback and nullity part
of the original NativeMeasureData contract. GG12 owns support/approximation. -/
structure NativeMeasureDataShape (Carrier : Type*)
    (P_cellBorel : Carrier → Prop)
    (P_cellSub : Carrier → Prop)
    (P_cellDisjoint : Carrier → Prop)
    (P_cellCover : Carrier → Prop)
    (P_cellOnce : Carrier → Prop)
    (P_chartOrder : Prop)
    (P_gramSmooth : Prop)
    (P_gramPositive : Prop)
    (P_gramAxisNull : Prop)
    (P_normalizedAxisNull : Prop)
    (P_physicalAxisNull : Prop)
    (P_fullChartReadback : Prop)
    (P_finite : Prop)
    (P_integrationReadback : Carrier → Prop)
    (P_lintegralReadback : Carrier → Prop) where
  cell : Carrier
  cellBorel : P_cellBorel cell
  cellSub : P_cellSub cell
  cellDisjoint : P_cellDisjoint cell
  cellCover : P_cellCover cell
  cellOnce : P_cellOnce cell
  chartOrder : P_chartOrder
  gramSmooth : P_gramSmooth
  gramPositive : P_gramPositive
  gramAxisNull : P_gramAxisNull
  normalizedAxisNull : P_normalizedAxisNull
  physicalAxisNull : P_physicalAxisNull
  fullChartReadback : P_fullChartReadback
  finite : P_finite
  integrationReadback : P_integrationReadback cell
  lintegralReadback : P_lintegralReadback cell

abbrev NativeMeasureData (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (μ : Measure (ActualTwoCapAttachment x d S.completion)) :=
  NativeMeasureDataShape
    (Fin D.charts.finite.size → Set (ActualTwoCapAttachment x d S.completion))
    (fun cell => ∀ i, MeasurableSet (cell i))
    (fun cell => ∀ i, cell i ⊆ D.native.projection i '' D.native.domain i)
    (fun cell => ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (fun cell => (⋃ i, cell i) = univ)
    (fun cell => ∀ y, ∃! i, y ∈ cell i)
    (∀ i, 0 < D.native.order i ∧ D.native.order i = (D.charts.chart i).order)
    (GG11Fields.gramSmooth x d n S hn g D M)
    (GG11Fields.gramPositive x d n S hn g D M)
    (GG11Fields.gramAxisNull x d n S hn g D M)
    (GG11Fields.normalizedAxisNull x d n S hn g D M)
    (μ (actualTwoCapDivisor x d S.completion) = 0)
    (GG11Fields.fullChartReadback x d n S hn g D M μ)
    (IsFiniteMeasure μ)
    (fun cell => GG11Fields.integrationReadback x d n S hn g D M μ cell)
    (fun cell => GG11Fields.lintegralReadback x d n S hn g D M μ cell)

/-- A package for one original R013 chart selection, metric and measure. -/
structure GG11DataShape (Carrier : Type*)
    (P_betaEq : Prop)
    (P_outgoing : Prop)
    (P_incoming : Prop)
    (P_retained : Prop)
    (P_retainedTwoSlots : Prop)
    (P_retainedGramVolume : Prop) where
  native : Carrier
  betaEq : P_betaEq
  outgoing : P_outgoing
  incoming : P_incoming
  retained : P_retained
  retainedTwoSlots : P_retainedTwoSlots
  retainedGramVolume : P_retainedGramVolume

abbrev GG11Data (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (ν : Measure ClosedBall4) (β : ℝ)
    (μ : Measure (ActualTwoCapAttachment x d S.completion))
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D) :=
  GG11DataShape
    (NativeMeasureData x d n S hn g D M μ)
    (D.charts.beta = β)
    (GG11Fields.outgoing x d n S ν μ)
    (GG11Fields.incoming x d n S hn μ)
    (GG11Fields.retained x d n S β μ)
    (Retained1065NativeGramLaw x d n S)
    (GG11Fields.retainedGramVolume x d n S)

/-- Construct the canonical GG11 layer from the exact V3 same-witness output.
Original open positivity is kept beside the package for the GG12-facing use. -/
theorem GG11Data.ofSameR013
    (hS : S.GeometryConditions) (hn : 0 < n)
    (pos : PositiveNormalConvention S) (k : Circle) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := capFilledChartedSpace x d n hn
    let := capFilledIsManifold x d n hn
    ∃ (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (ν : Measure ClosedBall4) (β : ℝ)
      (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion))
      (μ : Measure (ActualTwoCapAttachment x d S.completion))
      (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D),
      ActualSameCapMetricRestrictions x d n S hn g D.charts.beta gX ∧
      Measure.IsOpenPosMeasure μ ∧ Nonempty (GG11Data x d n S hn g ν β μ D M) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  obtain ⟨g,ν,β,gX,μ,fin,nul,pm,hOut,hIn,hRet,D,M,betaD,resD,localEq,F,mF,sF,dF,cF,hQ,hint⟩ :=
    selected1103_actual_same_r013_finite_package_fields x d n S hS hn pos k
  have once (y : ActualTwoCapAttachment x d S.completion) : ∃! i, y ∈ F i := by
    have hy : y ∈ ⋃ i, F i := cF.symm ▸ mem_univ y
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    refine ⟨i,hi,?_⟩
    intro j hj
    by_contra ne
    exact (Set.disjoint_left.mp (dF j i ne)) hj hi
  let pkg : NativeMeasureData x d n S hn g D M μ := {
    cell := F
    cellBorel := mF
    cellSub := sF
    cellDisjoint := dF
    cellCover := cF
    cellOnce := once
    chartOrder := fun i => ⟨D.native.order_pos i,rfl⟩
    gramSmooth := fun i => (selected_realGram_smooth_positive x d n S hn g D M i).1
    gramPositive := fun i => (selected_realGram_smooth_positive x d n S hn g D M i).2
    gramAxisNull := actual_exhaustion_axis_null x d n S hn g D M
    normalizedAxisNull := actual_normalized_chart_axis_null x d n S hn g D M
    physicalAxisNull := nul
    fullChartReadback := localEq
    finite := fin
    integrationReadback := hQ
    lintegralReadback := hint }
  exact ⟨g,ν,β,gX,μ,D,M,resD,pm,⟨{
    native := pkg
    betaEq := betaD
    outgoing := hOut
    incoming := hIn
    retained := hRet
    retainedTwoSlots := retained1065_original_native_metric_law x d n S hS
    retainedGramVolume := by
      intro a
      exact retained1065_original_Gram_volume x d n S hS a }⟩⟩

#print axioms GG11Data.ofSameR013
end KnotHolonomy.ContractRevision20261117.SourceForward0306
