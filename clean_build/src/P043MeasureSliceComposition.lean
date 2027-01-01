import P043CollarMeasurePullbackTools

/-! Composition identities for actual embedded physical measure slices. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043MeasureSliceComposition

theorem comap_comp_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (f : Y→Z) (g : X→Y)
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g) (mu : Measure Y) :
    Measure.comap (f ∘ g) (Measure.map f mu)=Measure.comap g mu := by
  calc
    _ = Measure.comap g (Measure.comap f (Measure.map f mu)) :=
      (Measure.comap_comap (fun s hs=>hg.measurableSet_image.mpr hs)
        hf.injective (fun s hs=>hf.measurableSet_image.mpr hs) (Measure.map f mu)).symm
    _ = _ := by rw [hf.comap_map]

theorem comap_comp_map_comap
    {X Y Z T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace T]
    (f : Y→Z) (g : X→Y) (h : Y→T)
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (hh : MeasurableEmbedding h) (mu : Measure T) :
    Measure.comap (f ∘ g) (Measure.map f (Measure.comap h mu))=
      Measure.comap (h ∘ g) mu := by
  calc
    _ = Measure.comap g (Measure.comap h mu) := comap_comp_map f g hf hg _
    _ = _ := Measure.comap_comap (fun s hs=>hg.measurableSet_image.mpr hs)
      hh.injective (fun s hs=>hh.measurableSet_image.mpr hs) mu

#print axioms comap_comp_map_comap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043MeasureSliceComposition
