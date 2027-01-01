import P053PartialChartImageMeasure

/-! The inverse map law of the original partial chart gives its exact
measure on every measurable coordinate subset. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
open Set Function MeasureTheory
namespace P053.PartialChartImageReadback

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem image (e : OpenPartialHomeomorph X Y) (μ : Measure X) (ν : Measure Y)
    (hmap : Measure.map e.symm (ν.restrict e.target) = μ.restrict e.source)
    (Q : Set Y) (hQ : MeasurableSet Q) (hsub : Q ⊆ e.target) :
    μ (e.symm '' Q) = ν Q := by
  have hI : MeasurableSet (e.symm '' Q) :=
    PartialChartImageMeasure.measurable_image e.symm Q hQ hsub
  have hIsub : e.symm '' Q ⊆ e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (hsub hz)
  have hm : AEMeasurable e.symm (ν.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  have hpre : e.symm ⁻¹' (e.symm '' Q) ∩ e.target = Q := by
    ext z
    constructor
    · rintro ⟨⟨w,hw,he⟩,hz⟩
      have hwz : w = z := e.symm.injOn (hsub hw) hz he
      exact hwz ▸ hw
    · intro hz
      exact ⟨⟨z,hz,rfl⟩,hsub hz⟩
  calc
    μ (e.symm '' Q) = (μ.restrict e.source) (e.symm '' Q) := by
      rw [Measure.restrict_apply hI,inter_eq_left.mpr hIsub]
    _ = (Measure.map e.symm (ν.restrict e.target)) (e.symm '' Q) :=
      congrArg (fun m : Measure X => m (e.symm '' Q)) hmap.symm
    _ = ν (e.symm ⁻¹' (e.symm '' Q) ∩ e.target) := by
      rw [Measure.map_apply_of_aemeasurable hm hI,
        Measure.restrict_apply' e.open_target.measurableSet]
    _ = ν Q := congrArg ν hpre

#print axioms image
end P053.PartialChartImageReadback
