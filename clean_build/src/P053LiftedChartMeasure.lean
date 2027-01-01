import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Exact measure transport for an existing chart posted by an open
embedding. This keeps the original chart and its full target restriction. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory Topology
namespace P053.LiftedChartMeasure
variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
  [BorelSpace X] [BorelSpace Y] [BorelSpace E] [Nonempty E]

theorem map_inverse_lift (e : OpenPartialHomeomorph X E)
    (j : X → Y) (hj : IsOpenEmbedding j)
    (μ : Measure X) (ν : Measure Y) (lam : Measure E)
    (hν : ν.restrict (range j) = Measure.map j μ)
    (hμ : Measure.map e.symm (lam.restrict e.target) = μ.restrict e.source) :
    Measure.map (e.lift_openEmbedding hj).symm
        (lam.restrict (e.lift_openEmbedding hj).target) =
      ν.restrict (e.lift_openEmbedding hj).source := by
  have he : AEMeasurable e.symm (lam.restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  have hm : MeasurableEmbedding j := hj.measurableEmbedding
  have hs : j '' e.source ⊆ range j := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_range_self x
  calc
    _ = Measure.map j (Measure.map e.symm (lam.restrict e.target)) :=
      (AEMeasurable.map_map_of_aemeasurable hm.measurable.aemeasurable he).symm
    _ = Measure.map j (μ.restrict e.source) := congrArg (Measure.map j) hμ
    _ = (Measure.map j μ).restrict (j '' e.source) := by
      simpa only [Set.preimage_image_eq _ hm.injective] using
        (hm.restrict_map μ (j '' e.source)).symm
    _ = ν.restrict (j '' e.source) := by
      rw [← hν,Measure.restrict_restrict_of_subset hs]
    _ = _ := rfl

end P053.LiftedChartMeasure
#print axioms P053.LiftedChartMeasure.map_inverse_lift
