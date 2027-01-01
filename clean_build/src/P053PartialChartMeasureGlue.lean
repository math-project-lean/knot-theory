import P053PartialChartMeasure
import P053LocalMeasureUniqueness
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Exact local-to-global measure transport through an actual partial
homeomorphism. The coordinate measures may vary with the chart. Their
already proved change-of-variables equations are glued over a countable
open cover; no finiteness of the total measure is needed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
open Set Function MeasureTheory
namespace P053.PartialChartMeasureGlue

variable {X Y Z ι : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [BorelSpace X] [BorelSpace Y] [BorelSpace Z]

theorem restrict_inverse_source (c : OpenPartialHomeomorph X Z)
    (μ : Measure X) (ρ : Measure Z)
    (hc : Measure.map c.symm (ρ.restrict c.target) = μ.restrict c.source)
    (U : Set X) (hU : IsOpen U) :
    Measure.map c.symm (ρ.restrict (c.target ∩ c.symm ⁻¹' U)) =
      μ.restrict (U ∩ c.source) := by
  have hcm : AEMeasurable c.symm (ρ.restrict c.target) :=
    c.symm.continuousOn.aemeasurable c.open_target.measurableSet
  calc
    _ = (Measure.map c.symm (ρ.restrict c.target)).restrict U := by
      rw [Measure.restrict_map_of_aemeasurable hcm hU.measurableSet,
        Measure.restrict_restrict' c.open_target.measurableSet,inter_comm]
    _ = (μ.restrict c.source).restrict U := congrArg (fun m => m.restrict U) hc
    _ = _ := by rw [Measure.restrict_restrict hU.measurableSet]

theorem map_restrict_target (e : OpenPartialHomeomorph X Y) (μ : Measure X)
    (V : Set Y) (hV : IsOpen V) :
    (Measure.map e (μ.restrict e.source)).restrict V =
      Measure.map e (μ.restrict (e ⁻¹' V ∩ e.source)) := by
  have he : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  rw [Measure.restrict_map_of_aemeasurable he hV.measurableSet,
    Measure.restrict_restrict' e.open_source.measurableSet]

theorem map_supported (e : OpenPartialHomeomorph X Y) (μ : Measure X) :
    (Measure.map e (μ.restrict e.source)).restrict e.target =
      Measure.map e (μ.restrict e.source) := by
  rw [map_restrict_target e μ e.target e.open_target]
  have hs : e ⁻¹' e.target ∩ e.source = e.source := by
    ext x
    exact ⟨fun h => h.2,fun h => ⟨e.map_source h,h⟩⟩
  rw [hs]

theorem local_transport (e : OpenPartialHomeomorph X Y)
    (c : OpenPartialHomeomorph X Z) (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    (hc : Measure.map c.symm (ρ.restrict c.target) = μ.restrict c.source)
    (hF : Measure.map (c.symm.trans e) (ρ.restrict (c.symm.trans e).source) =
      ν.restrict (c.symm.trans e).target) :
    (Measure.map e (μ.restrict e.source)).restrict (c.symm.trans e).target =
      ν.restrict (c.symm.trans e).target := by
  have hpre : e ⁻¹' (c.symm.trans e).target ∩ e.source = e.source ∩ c.source := by
    ext x
    constructor
    · rintro ⟨⟨_,hc⟩,he⟩
      exact ⟨he,by simpa only [mem_preimage,e.left_inv he,c.symm_target] using hc⟩
    · rintro ⟨he,hc⟩
      exact ⟨⟨e.map_source he,by simpa only [mem_preimage,e.left_inv he,c.symm_target] using hc⟩,he⟩
  rw [map_restrict_target e μ _ (c.symm.trans e).open_target,hpre]
  have hlocal := restrict_inverse_source c μ ρ hc e.source e.open_source
  change Measure.map c.symm (ρ.restrict (c.symm.trans e).source) =
    μ.restrict (e.source ∩ c.source) at hlocal
  have hc0 : AEMeasurable c.symm (ρ.restrict (c.symm.trans e).source) := by
    exact (c.symm.continuousOn.mono inter_subset_left).aemeasurable
      (c.symm.trans e).open_source.measurableSet
  have he0 : AEMeasurable e (μ.restrict (e.source ∩ c.source)) :=
    (e.continuousOn.mono inter_subset_left).aemeasurable
      (e.open_source.inter c.open_source).measurableSet
  have he1 : AEMeasurable e (Measure.map c.symm (ρ.restrict (c.symm.trans e).source)) := by
    rw [hlocal]
    exact he0
  rw [← hlocal,AEMeasurable.map_map_of_aemeasurable he1 hc0]
  exact hF

theorem transport_of_chart_cover [HereditarilyLindelofSpace Y]
    (e : OpenPartialHomeomorph X Y) (c : ι → OpenPartialHomeomorph X Z)
    (μ : Measure X) (ν : Measure Y) (ρ : ι → Measure Z)
    (hcover : ∀ x ∈ e.source, ∃ i, x ∈ (c i).source)
    (hc : ∀ i, Measure.map (c i).symm ((ρ i).restrict (c i).target) =
      μ.restrict (c i).source)
    (hF : ∀ i, Measure.map ((c i).symm.trans e)
        ((ρ i).restrict ((c i).symm.trans e).source) =
      ν.restrict ((c i).symm.trans e).target) :
    Measure.map e (μ.restrict e.source) = ν.restrict e.target := by
  let V : ι → Set Y := fun i => ((c i).symm.trans e).target
  have hV (i) : IsOpen (V i) := ((c i).symm.trans e).open_target
  have hsub (i) : V i ⊆ e.target := inter_subset_left
  have hcoverV : e.target ⊆ ⋃ i, V i := by
    intro y hy
    obtain ⟨i,hi⟩ := hcover (e.symm y) (e.map_target hy)
    exact mem_iUnion.mpr ⟨i,hy,hi⟩
  obtain ⟨J,hJ,hJV⟩ := (HereditarilyLindelofSpace.isLindelof e.target).elim_countable_subcover V hV hcoverV
  have hJVeq : (⋃ i ∈ J, V i) = e.target :=
    Subset.antisymm (iUnion_subset fun i => iUnion_subset fun _ => hsub i) hJV
  have heq : ∀ i ∈ J,
      (Measure.map e (μ.restrict e.source)).restrict (V i) = ν.restrict (V i) :=
    fun i _ => local_transport e (c i) μ ν (ρ i) (hc i) (hF i)
  have h := (Measure.restrict_biUnion_congr hJ).mpr heq
  rw [hJVeq,map_supported] at h
  exact h

#print axioms restrict_inverse_source
#print axioms map_restrict_target
#print axioms map_supported
#print axioms local_transport
#print axioms transport_of_chart_cover
end P053.PartialChartMeasureGlue
