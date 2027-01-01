import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Exact inverse pushforward on an original open partial chart, retaining
its full prescribed target restriction. No density identity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory
namespace P053.PartialChartMeasure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem inverse_map_restrict (e : OpenPartialHomeomorph X Y) (μ : Measure X)
    (U : Set Y) (hU : IsOpen U) (hsub : U ⊆ e.target) :
    Measure.map e.symm ((Measure.map e (μ.restrict e.source)).restrict U) =
      μ.restrict (e.symm '' U) := by
  have he : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hs0 : AEMeasurable e.symm ((Measure.map e (μ.restrict e.source)).restrict U) :=
    (e.continuousOn_symm.mono hsub).aemeasurable hU.measurableSet
  have hs : AEMeasurable e.symm
      (Measure.map e ((μ.restrict e.source).restrict (e ⁻¹' U))) := by
    rw [← Measure.restrict_map_of_aemeasurable he hU.measurableSet]
    exact hs0
  have hset : e ⁻¹' U ∩ e.source = e.symm '' U := by
    ext x
    constructor
    · rintro ⟨hxU,hxS⟩
      exact ⟨e x,hxU,e.left_inv hxS⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨by simpa only [mem_preimage, e.right_inv (hsub hy)] using hy,
        e.map_target (hsub hy)⟩
  rw [Measure.restrict_map_of_aemeasurable he hU.measurableSet,
    AEMeasurable.map_map_of_aemeasurable hs he.restrict]
  calc
    _ = Measure.map id ((μ.restrict e.source).restrict (e ⁻¹' U)) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_of_ae (ae_restrict_mem e.open_source.measurableSet)] with x hx
      exact e.left_inv hx
    _ = (μ.restrict e.source).restrict (e ⁻¹' U) := Measure.map_id
    _ = _ := by rw [Measure.restrict_restrict' e.open_source.measurableSet,hset]

end P053.PartialChartMeasure
#print axioms P053.PartialChartMeasure.inverse_map_restrict
