import KnotHolonomy.ContractRevision20261020.NativeAmbientMetricVolume
import KnotHolonomy.ContractRevision20261109.SourceActualNormalQuotientMeasure

/-!
Exact physical original-measure supplier for the SAME two-cap construction.
The full original ambient zero-extension and its local finiteness are reused
from NativeAmbientMetricVolume, whose proof uses the original cone normal
form and original metric-volume law.  The compact-image consequence below
uses the actual chart, including its divisor.  No new measurability of an
anchor and no new finite-mass assumption are introduced.

Qualification is recorded externally by the same-source build/audit binding.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeAmbientMetricVolume

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (Complement S.completion) := borel _
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d) := borel _
local instance : BorelSpace (Completion.Ambient d) := ⟨rfl⟩

/-- Literal zero extension of the ORIGINAL S.measure to its own ambient. -/
def originalAmbientPhysicalMeasure : Measure (Completion.Ambient d) :=
  actualAmbientMetricVolume S.completion S.measure

theorem originalAmbientPhysicalMeasure_apply (A : Set (Completion.Ambient d))
    (hA : MeasurableSet A) :
    originalAmbientPhysicalMeasure S A =
      S.measure ((Subtype.val : Complement S.completion → Completion.Ambient d) ⁻¹' A) :=
  actualAmbientMetricVolume_apply S.completion S.measure A hA

theorem originalAmbientPhysicalMeasure_divisor_zero :
    originalAmbientPhysicalMeasure S (range (Completion.surfaceMap d)) = 0 := by
  rw [originalAmbientPhysicalMeasure_apply S _ S.completion.surfaceClosed.measurableSet]
  have he : (Subtype.val : Complement S.completion → Completion.Ambient d) ⁻¹'
      range (Completion.surfaceMap d) = ∅ := by
    ext q
    exact iff_false_intro q.property
  rw [he, measure_empty]

theorem originalAmbientPhysicalMeasure_locallyFinite (hS : S.GeometryConditions) :
    IsLocallyFiniteMeasure (originalAmbientPhysicalMeasure S) :=
  actualAmbientMetricVolume_isLocallyFiniteMeasure S.completion nu hS.metric.1
    S.metricData hS.metric.2.1 S.measure hS.volume

theorem originalAmbientPhysicalMeasure_compact_lt_top (hS : S.GeometryConditions)
    (A : Set (Completion.Ambient d)) (hA : IsCompact A) :
    originalAmbientPhysicalMeasure S A < (⊤ : ℝ≥0∞) := by
  letI := originalAmbientPhysicalMeasure_locallyFinite S hS
  exact hA.measure_lt_top

/-- A compact set in actual physical normal coordinates keeps finite
ORIGINAL mass even when it meets the full divisor. -/
theorem originalS_normalCompactImage_lt_top (hS : S.GeometryConditions)
    (s : Completion.Surface d) (B : Set (Model 4)) (hB : IsCompact B)
    (hBC : B ⊆ (S.atlas.charts s).chart.chart.source) :
    S.measure ((Subtype.val : Complement S.completion → Completion.Ambient d) ⁻¹'
      ((S.atlas.charts s).chart.chart '' B)) < (⊤ : ℝ≥0∞) := by
  have hImage : IsCompact ((S.atlas.charts s).chart.chart '' B) :=
    hB.image_of_continuousOn ((S.atlas.charts s).chart.chart.continuousOn.mono hBC)
  exact actualMetricVolume_ambient_compact_lt_top S.completion nu hS.metric.1
    S.metricData hS.metric.2.1 S.measure hS.volume _ hImage

theorem originalAmbientPhysicalMeasure_normalCompactImage_lt_top (hS : S.GeometryConditions)
    (s : Completion.Surface d) (B : Set (Model 4)) (hB : IsCompact B)
    (hBC : B ⊆ (S.atlas.charts s).chart.chart.source) :
    originalAmbientPhysicalMeasure S ((S.atlas.charts s).chart.chart '' B) < (⊤ : ℝ≥0∞) :=
  originalAmbientPhysicalMeasure_compact_lt_top S hS _
    (hB.image_of_continuousOn ((S.atlas.charts s).chart.chart.continuousOn.mono hBC))

#print axioms originalAmbientPhysicalMeasure_divisor_zero
#print axioms originalAmbientPhysicalMeasure_locallyFinite
#print axioms originalS_normalCompactImage_lt_top
end KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001
