import P053PartialChartMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Composition of an actual coordinate measure law and a possibly
branched projection. A prescribed real normalization is preserved once.
The pointwise commuting square is used on the actual open source. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory
open scoped ENNReal
namespace P053.MeasuredProjectionTransport
variable {X E Z : Type*}
  [TopologicalSpace X] [TopologicalSpace E]
  [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace Z]
  [BorelSpace X] [BorelSpace E]

theorem real_scaled_density (μ : Measure E) (r : ℝ) (hr : 0 ≤ r) (f : E → ℝ) :
    μ.withDensity (fun z => ENNReal.ofReal (r * f z)) =
      ENNReal.ofReal r • μ.withDensity (fun z => ENNReal.ofReal (f z)) := by
  have hf : (fun z => ENNReal.ofReal (r*f z)) =
      ENNReal.ofReal r • (fun z => ENNReal.ofReal (f z)) := by
    funext z
    exact ENNReal.ofReal_mul hr
  rw [hf,withDensity_smul' _ _ ENNReal.ofReal_ne_top]

theorem scaled_coordinate (e : OpenPartialHomeomorph X E)
    (μ : Measure X) (ν : Measure E)
    (hchart : Measure.map e (μ.restrict e.source) = ν.restrict e.target)
    (r : ℝ≥0∞) :
    Measure.map e ((r • μ).restrict e.source) = (r • ν).restrict e.target := by
  have he : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  rw [Measure.restrict_smul,Measure.map_smul _ he,hchart,Measure.restrict_smul]

theorem transport (e : OpenPartialHomeomorph X E)
    (μ : Measure X) (ν : Measure E) (π : E → Z) (ψ : X → Z) (σ : Measure Z)
    (hchart : Measure.map e (μ.restrict e.source) = ν.restrict e.target)
    (hπ : AEMeasurable π (ν.restrict e.target))
    (hcomm : ∀ z ∈ e.source, π (e z) = ψ z)
    (hbase : Measure.map π (ν.restrict e.target) = σ) :
    Measure.map ψ (μ.restrict e.source) = σ := by
  have he : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hπe : AEMeasurable π (Measure.map e (μ.restrict e.source)) := by
    rw [hchart]
    exact hπ
  calc
    _ = Measure.map (π ∘ e) (μ.restrict e.source) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem e.open_source.measurableSet] with z hz
      exact (hcomm z hz).symm
    _ = Measure.map π (Measure.map e (μ.restrict e.source)) :=
      (AEMeasurable.map_map_of_aemeasurable hπe he).symm
    _ = σ := by rw [hchart,hbase]

#print axioms real_scaled_density
#print axioms scaled_coordinate
#print axioms transport
end P053.MeasuredProjectionTransport
