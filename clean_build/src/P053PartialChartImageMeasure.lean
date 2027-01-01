import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Small independent calculus layer for partial-chart image laws.
The proofs are the same original measurable-image and exact inverse-map
arguments already used in P015/P053, without importing their geometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory
namespace P053.PartialChartImageMeasure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem measurable_image (e : OpenPartialHomeomorph X Y) (A : Set X)
    (hA : MeasurableSet A) (hsub : A ⊆ e.source) : MeasurableSet (e '' A) := by
  let H := e.toHomeomorphSourceTarget
  have hdom : MeasurableSet (Subtype.val ⁻¹' A : Set e.source) :=
    measurable_subtype_coe hA
  have hlocal : MeasurableSet (H '' (Subtype.val ⁻¹' A : Set e.source)) :=
    H.toMeasurableEquiv.measurableSet_image.mpr hdom
  have hglobal := (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr hlocal
  have heq : Subtype.val '' (H '' (Subtype.val ⁻¹' A : Set e.source)) = e '' A := by
    ext z
    constructor
    · rintro ⟨z',⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y.val,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨H ⟨y,hsub hy⟩,⟨⟨y,hsub hy⟩,hy,rfl⟩,rfl⟩
  rwa [heq] at hglobal

theorem inverse_map (e : OpenPartialHomeomorph X Y) (μ : Measure X) (ν : Measure Y)
    (himage : ∀ Q : Set Y, MeasurableSet Q → Q ⊆ e.target → μ (e.symm '' Q) = ν Q) :
    Measure.map e.symm (ν.restrict e.target) = μ.restrict e.source := by
  have he : AEMeasurable e.symm (ν.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  apply Measure.ext
  intro T hT
  let Q : Set Y := e.symm ⁻¹' T ∩ e.target
  have hQimage : e '' (T ∩ e.source) = Q := by
    ext z
    constructor
    · rintro ⟨p,⟨hp,hps⟩,rfl⟩
      exact ⟨by simpa only [mem_preimage,e.left_inv hps] using hp,e.map_source hps⟩
    · rintro ⟨hz,hzt⟩
      exact ⟨e.symm z,⟨hz,e.symm.map_source hzt⟩,e.right_inv hzt⟩
  have hQ : MeasurableSet Q := by
    rw [← hQimage]
    exact measurable_image e (T ∩ e.source) (hT.inter e.open_source.measurableSet) inter_subset_right
  have hback : e.symm '' Q = T ∩ e.source := by
    ext p
    constructor
    · rintro ⟨z,⟨hz,hzt⟩,rfl⟩
      exact ⟨hz,e.symm.map_source hzt⟩
    · rintro ⟨hp,hps⟩
      refine ⟨e p,⟨?_,e.map_source hps⟩,e.left_inv hps⟩
      simpa only [mem_preimage,e.left_inv hps] using hp
  rw [Measure.map_apply_of_aemeasurable he hT,
    Measure.restrict_apply' e.open_target.measurableSet,Measure.restrict_apply hT]
  exact (himage Q hQ inter_subset_right).symm.trans (congrArg μ hback)

#print axioms measurable_image
#print axioms inverse_map
end P053.PartialChartImageMeasure
