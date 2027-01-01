import P036OriginalTargetSpace
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalDeckCompactMeasure
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalCompactWeakJets

/-! Actual compact chart measures for the unchanged original full measure.
Normal charts use the original normalized finite cover, including the
finite deck saturation; regular charts use the original coordinate measure.
Every bound and pushforward equality is produced from the original data. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace KnotHolonomy.P036OriginalCompactChartMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalDeckCompactMeasure
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalCompactWeakJets
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCover
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
  KnotHolonomy.P002I02.originalComplementMeasurableSpace
  KnotHolonomy.P002I02.originalComplementBorelSpace

/-- A compact native chart has a produced local measure with exactly the
same original pushforward and a finite Lebesgue upper bound. -/
structure CompactChartMeasure (i : OriginalNativeChart S) (Q : Set (NativeE 4)) where
  carrier : Set (NativeE 4)
  compact : IsCompact carrier
  source_subset : Q ⊆ carrier
  domain_subset : carrier ⊆ (originalNativeAtlas S).domain i
  measure : Measure (NativeE 4)
  ae_mem : ∀ᵐ x ∂measure, x ∈ carrier
  measurableProjection : AEMeasurable ((originalNativeAtlas S).projection i) measure
  map_actual : Measure.map ((originalNativeAtlas S).projection i) measure =
    (originalFullMeasure S).restrict ((originalNativeAtlas S).projection i '' Q)
  upper : ℝ≥0∞
  upper_ne_top : upper ≠ ⊤
  domination : measure ≤ upper • volume.restrict carrier

/-- The compact chart-measure data are obtained without an atlas orientation
law or a measure-comparison premise. -/
theorem exists_compactChartMeasure (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (Q : Set (NativeE 4))
    (hQ : IsCompact Q) (hQU : Q ⊆ (originalNativeAtlas S).domain i) :
    Nonempty (CompactChartMeasure S i Q) := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  cases i with
  | inl p =>
    let W := originalNormalDeckCompactSaturation S p Q
    have hW := originalNormalDeckCompactSaturation_properties S p Q hQ hQU
    have hWU : W ⊆ ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p) := by
      rw [← hS.atlasReduction.1 p]
      exact hW.2.2.1
    obtain ⟨lo,hi,hlo0,hloT,hhi,hlo,hupper⟩ :=
      originalNormalCompactMeasure_bounds S hS p W hW.1 hWU
    refine ⟨{
      carrier := W
      compact := hW.1
      source_subset := hW.2.1
      domain_subset := hW.2.2.1
      measure := (originalNormalNormalizedCoverMeasure S p).restrict W
      ae_mem := ae_restrict_mem hW.1.measurableSet
      measurableProjection := ?_
      map_actual := originalNormalDeckCompactSaturation_map_actual S hS p Q hQ hQU
      upper := hi
      upper_ne_top := hhi
      domination := hupper }⟩
    exact (((originalNativeAtlas S).projection_continuous (Sum.inl p)).mono
      hW.2.2.1).aemeasurable hW.1.measurableSet
  | inr a =>
    obtain ⟨lo,hi,hlo0,hloT,hhi,hlo,hupper⟩ :=
      originalRegularCompactMeasure_bounds S a Q hQ hQU
    refine ⟨{
      carrier := Q
      compact := hQ
      source_subset := Set.Subset.rfl
      domain_subset := hQU
      measure := (originalRegularCoordinateMeasure S a).restrict Q
      ae_mem := ae_restrict_mem hQ.measurableSet
      measurableProjection := ?_
      map_actual := originalRegularCompactCoordinateMeasure_map_actual S hS a Q hQ hQU
      upper := hi
      upper_ne_top := hhi
      domination := hupper }⟩
    exact (((originalNativeAtlas S).projection_continuous (Sum.inr a)).mono
      hQU).aemeasurable hQ.measurableSet

#print axioms exists_compactChartMeasure
end KnotHolonomy.P036OriginalCompactChartMeasure

