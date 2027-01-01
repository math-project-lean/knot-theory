import Halfspace733OpenVolume
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedTopology
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCornerChartMeasure SourceChartMetricDensity
open SourceActualCapEvenlyCovered
open SourceActualTwoCapDivisor001 SourceActualSeifertCap

open SourceActualOriginalNormalFiniteMeasure001

open KnotHolonomy.ContractRevision20261020.NativeMetricVolume
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

open SourceActualIncomingBallDensity001 SourceActualIncomingBallNative001

theorem original733_open_contains_regular
    (U : Set (Completion.Ambient d.disk)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q : ASDGeometry.Complement S.completion, q.val ∈ U := by
  classical
  obtain ⟨p,hp⟩ := hne
  by_cases hreg : p ∉ range (Completion.surfaceMap d.disk)
  · exact ⟨⟨p,hreg⟩,hp⟩
  obtain ⟨s,rfl⟩ := not_not.mp hreg
  let C := (S.atlas.charts s).chart
  have ht : Completion.surfaceMap d.disk s ∈ C.chart.target := S.atlas.covers_surface s
  let O := C.chart.source ∩ C.chart ⁻¹' U
  have ho : IsOpen O := C.chart.continuousOn.isOpen_inter_preimage C.chart.open_source hU
  have hn : O.Nonempty := ⟨C.chart.symm (Completion.surfaceMap d.disk s),C.chart.map_target ht,
    by simpa only [Set.mem_preimage,C.chart.right_inv ht] using hp⟩
  have hpO : 0 < volume O := ho.measure_pos volume hn
  have outside : ∃ z ∈ O, incomingNormalCoordinate z ≠ 0 := by
    by_contra h
    have sub : O ⊆ {z : E4 | incomingNormalCoordinate z=0} := by
      intro z hz
      by_contra hnz
      exact h ⟨z,hz,hnz⟩
    exact (ne_of_gt hpO) (measure_mono_null sub incomingFixedNormalPlane_volume_zero)
  obtain ⟨z,hz,hnz⟩ := outside
  refine ⟨⟨C.chart z,?_⟩,hz.2⟩
  intro haxis
  have normal := (C.surface_iff z hz.1).mp haxis
  exact hnz ((incomingNormalCoordinate_zero_iff z).mpr normal)

theorem original733_ambient_open_positive (hS : S.GeometryConditions)
    (U : Set (Completion.Ambient d.disk)) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < originalAmbientPhysicalMeasure S U :=
  attachment731_original_regular_open_positive x d n S hS U hU
    (original733_open_contains_regular x d n S U hU hne)
#print axioms original733_open_contains_regular
#print axioms original733_ambient_open_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
