import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalRegularChartIntegral

/-! # Borel transport identities for the actual open-piece density construction -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem measureEmbedding_weighted_map (f : X → Y) (hf : MeasurableEmbedding f)
    (μ : Measure X) (w : Y → ℝ≥0∞) (hw : Measurable w) :
    (μ.map f).withDensity w = (μ.withDensity (w ∘ f)).map f := by
  apply Measure.ext
  intro S hS
  rw [withDensity_apply _ hS, hf.map_apply, withDensity_apply _ (hf.measurable hS)]
  exact setLIntegral_map hS hw hf.measurable

theorem measureSubtype_weighted_comap (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (w : X → ℝ≥0∞) :
    (μ.withDensity w).comap (Subtype.val : U → X) =
      (μ.comap (Subtype.val : U → X)).withDensity (fun x => w x.val) := by
  apply Measure.ext
  intro S hS
  rw [(MeasurableEmbedding.subtype_coe hU).comap_apply,
    withDensity_apply _ ((MeasurableEmbedding.subtype_coe hU).measurableSet_image.mpr hS),
    withDensity_apply _ hS]
  exact (setLIntegral_subtype hU S w).symm

def measureRestrictedMap (f : X → Y) (U : Set Y) : (f ⁻¹' U) → U :=
  fun x => ⟨f x.val,x.property⟩

theorem measureRestrictedMap_measurableEmbedding (f : X → Y) (hf : MeasurableEmbedding f)
    (U : Set Y) (hU : MeasurableSet U) : MeasurableEmbedding (measureRestrictedMap f U) where
  injective := by
    intro x z h
    exact Subtype.ext (hf.injective (congrArg Subtype.val h))
  measurable := (hf.measurable.comp measurable_subtype_coe).subtype_mk
  measurableSet_image' := by
    intro S hS
    apply (MeasurableEmbedding.subtype_coe hU).measurableSet_image.mp
    have hD := hf.measurable hU
    have h := hf.measurableSet_image.mpr ((MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hS)
    have he : (Subtype.val : U → Y) '' (measureRestrictedMap f U '' S) =
        f '' ((Subtype.val : (f ⁻¹' U) → X) '' S) := by
      simp only [← image_comp]
      rfl
    rw [he]
    exact h

theorem measure_comap_map_restrict (f : X → Y) (hf : MeasurableEmbedding f)
    (μ : Measure X) (U : Set Y) (hU : MeasurableSet U) :
    (μ.map f).comap (Subtype.val : U → Y) =
      Measure.map (measureRestrictedMap f U) (μ.comap (Subtype.val : (f ⁻¹' U) → X)) := by
  apply Measure.ext
  intro S _
  rw [(MeasurableEmbedding.subtype_coe hU).comap_apply, hf.map_apply,
    (measureRestrictedMap_measurableEmbedding f hf U hU).map_apply,
    (MeasurableEmbedding.subtype_coe (hf.measurable hU)).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨z,hz,hzx⟩
    have hx : f x ∈ U := hzx ▸ z.property
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    change measureRestrictedMap f U ⟨x,hx⟩ ∈ S
    have he : measureRestrictedMap f U ⟨x,hx⟩ = z := Subtype.ext hzx.symm
    rw [he]
    exact hz
  · rintro ⟨z,hz,rfl⟩
    exact ⟨measureRestrictedMap f U z,hz,rfl⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
