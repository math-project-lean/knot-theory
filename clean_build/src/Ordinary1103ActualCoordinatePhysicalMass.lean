import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Measure.WithDensity
import Retained1065VolumeV2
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


open SourceActualOriginalNormalFiniteMeasure001

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- Evaluate the actual original measure in one literal ambient coordinate
window. No selected chart measure or normalization appears on either side. -/
theorem selected1103_actual_coordinate_physical_mass (hS : S.GeometryConditions)
    (a : ASDGeometry.Complement S.completion) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let e := extChartAt (𝓡 4) a
    ∀ B : Set E4, MeasurableSet B → B ⊆ e.target →
      S.measure (e ⁻¹' B ∩ e.source) =
        ∫⁻ y in B, ENNReal.ofReal (Real.sqrt
          (ASDGeometry.chartMetricGram S.completion S.metricData.metric a y).det) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro _ambientCharts _ambientManifold e B mB Bt
  let density : E4 → ℝ≥0∞ := fun y => ENNReal.ofReal
    (Real.sqrt (ASDGeometry.chartMetricGram S.completion S.metricData.metric a y).det)
  have msource : MeasurableSet e.source := (isOpen_extChartAt_source a).measurableSet
  have smoothE : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e e.source := by
    change ContMDiffOn (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a) (extChartAt (𝓡 4) a).source
    simp only [extChartAt_source]
    exact contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)
  have he : AEMeasurable e (S.measure.restrict e.source) :=
    smoothE.continuousOn.aemeasurable msource
  have law : Measure.map e (S.measure.restrict e.source) =
      ((volume : Measure E4).withDensity density).restrict e.target :=
    retained1065_original_Gram_volume x d n S hS a
  change S.measure (e ⁻¹' B ∩ e.source) = ∫⁻ y in B, density y
  calc
    S.measure (e ⁻¹' B ∩ e.source) = (S.measure.restrict e.source) (e ⁻¹' B) :=
      (Measure.restrict_apply' msource).symm
    _ = (Measure.map e (S.measure.restrict e.source)) B :=
      (Measure.map_apply_of_aemeasurable he mB).symm
    _ = (((volume : Measure E4).withDensity density).restrict e.target) B :=
      congrArg (fun m : Measure E4 => m B) law
    _ = ∫⁻ y in B, density y := by
      rw [Measure.restrict_apply mB, inter_eq_left.mpr Bt, withDensity_apply _ mB]

#print axioms selected1103_actual_coordinate_physical_mass
end KnotHolonomy.ContractRevision20261117.SourceForward0306
