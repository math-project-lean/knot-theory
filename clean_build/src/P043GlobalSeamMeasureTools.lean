import P043CollarMeasurePullbackTools

/-! Equality of the two actual embedded pullbacks identifies their
restrictions to the full intersection of the original images. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSeamMeasureTools

theorem seam_from_common_slice
    {X Y Z T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace T]
    (f : X→Z) (g : Y→Z) (c : T→Z)
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g) (hc : MeasurableEmbedding c)
    (mu : Measure X) (nu : Measure Y)
    (hr : range c=range f∩range g)
    (hp : Measure.comap c (Measure.map f mu)=Measure.comap c (Measure.map g nu)) :
    (Measure.map f mu).restrict (range g)=(Measure.map g nu).restrict (range f) := by
  have hsF : (Measure.map f mu).restrict (range f)=Measure.map f mu := by
    rw [←hf.map_comap,hf.comap_map]
  have hsG : (Measure.map g nu).restrict (range g)=Measure.map g nu := by
    rw [←hg.map_comap,hg.comap_map]
  have hs := congrArg (Measure.map c) hp
  rw [hc.map_comap,hc.map_comap] at hs
  calc
    _ = ((Measure.map f mu).restrict (range f)).restrict (range g) :=
      congrArg (fun m : Measure Z=>m.restrict (range g)) hsF.symm
    _ = (Measure.map f mu).restrict (range g∩range f) := Measure.restrict_restrict hg.measurableSet_range
    _ = (Measure.map f mu).restrict (range c) := by rw [hr,Set.inter_comm]
    _ = (Measure.map g nu).restrict (range c) := hs
    _ = (Measure.map g nu).restrict (range f∩range g) := by rw [hr]
    _ = ((Measure.map g nu).restrict (range g)).restrict (range f) :=
      (Measure.restrict_restrict hf.measurableSet_range).symm
    _ = _ := congrArg (fun m : Measure Z=>m.restrict (range f)) hsG

#print axioms seam_from_common_slice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSeamMeasureTools
