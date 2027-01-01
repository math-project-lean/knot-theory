import P053LiftedChartMeasure

/-! A genuine existing chart on an open submanifold reads the pullback of
the original measure, with the exact unchanged coordinate density. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
open Set Function MeasureTheory Topology
namespace P053.PullbackChartMeasure
variable {X Y E : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
  [BorelSpace X] [BorelSpace Y] [BorelSpace E]

theorem map_inverse_pullback (f : OpenPartialHomeomorph X E)
    (e : OpenPartialHomeomorph Y E) (j : X → Y) (hj : IsOpenEmbedding j)
    (hsource : f.source = j ⁻¹' e.source) (hvalue : ∀ p, f p = e (j p))
    (nu : Measure Y) (lam : Measure E)
    (hemap : Measure.map e.symm (lam.restrict e.target) = nu.restrict e.source) :
    Measure.map f.symm (lam.restrict f.target) =
      (Measure.comap j nu).restrict f.source := by
  have hm : MeasurableEmbedding j := hj.measurableEmbedding
  have hpoint (z : E) (hz : z ∈ f.target) : j (f.symm z) = e.symm z := by
    have hx : j (f.symm z) ∈ e.source := by
      have hh : f.symm z ∈ f.source := f.symm.map_source hz
      rwa [hsource] at hh
    exact (e.left_inv hx).symm.trans
      (congrArg e.symm ((hvalue (f.symm z)).symm.trans (f.right_inv hz)))
  have ht : f.target = e.target ∩ e.symm ⁻¹' range j := by
    ext z
    constructor
    · intro hz
      have hx : j (f.symm z) ∈ e.source := by
        have hh : f.symm z ∈ f.source := f.symm.map_source hz
        rwa [hsource] at hh
      refine ⟨?_,⟨f.symm z,hpoint z hz⟩⟩
      rw [← f.right_inv hz,hvalue]
      exact e.map_source hx
    · rintro ⟨hz,⟨p,hp⟩⟩
      have hx : p ∈ f.source := by
        rw [hsource]
        change j p ∈ e.source
        rw [hp]
        exact e.symm.map_source hz
      have heq : f p = z := (hvalue p).trans (by rw [hp,e.right_inv hz])
      rw [← heq]
      exact f.map_source hx
  have he : AEMeasurable e.symm (lam.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  have hf : AEMeasurable f.symm (lam.restrict f.target) :=
    f.symm.continuousOn.aemeasurable f.open_target.measurableSet
  have hJ : MeasurableSet (range j) := hj.isOpen_range.measurableSet
  apply hm.map_injective
  calc
    _ = Measure.map (j ∘ f.symm) (lam.restrict f.target) :=
      AEMeasurable.map_map_of_aemeasurable hm.measurable.aemeasurable hf
    _ = Measure.map e.symm (lam.restrict f.target) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem f.open_target.measurableSet] with z hz
      exact hpoint z hz
    _ = (Measure.map e.symm (lam.restrict e.target)).restrict (range j) := by
      rw [Measure.restrict_map_of_aemeasurable he hJ,
        Measure.restrict_restrict' e.open_target.measurableSet,ht,inter_comm]
    _ = (nu.restrict e.source).restrict (range j) := congrArg (fun m => m.restrict (range j)) hemap
    _ = (nu.restrict (range j)).restrict e.source := by
      rw [Measure.restrict_restrict hJ,
        Measure.restrict_restrict e.open_source.measurableSet,inter_comm]
    _ = (Measure.map j (Measure.comap j nu)).restrict e.source := by rw [hm.map_comap]
    _ = _ := by rw [hm.restrict_map,hsource]

#print axioms map_inverse_pullback
end P053.PullbackChartMeasure
end
