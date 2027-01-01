import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Comap

/-! Pulling the actual cap and original measures to the same embedded
finite collar slice. Every measure and map is supplied literally by the
geometric adapters; these are elementary measure identities. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CollarMeasurePullbackTools

theorem comap_restrict_of_range {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X→Y) (he : MeasurableEmbedding e) (mu : Measure Y) (U : Set Y)
    (hU : range e⊆U) : Measure.comap e (mu.restrict U)=Measure.comap e mu := by
  rw [he.comap_restrict]
  have hp : e⁻¹' U=univ := by
    ext x
    simp only [mem_preimage,mem_univ,iff_true]
    exact hU ⟨x,rfl⟩
  rw [hp,Measure.restrict_univ]

theorem comap_of_restrict_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X→Y) (he : MeasurableEmbedding e) (mu nu : Measure Y)
    (U V : Set Y) (hU : range e⊆U) (hV : range e⊆V)
    (h : mu.restrict U=nu.restrict V) : Measure.comap e mu=Measure.comap e nu := by
  have hc := congrArg (Measure.comap e) h
  rw [comap_restrict_of_range e he mu U hU,
    comap_restrict_of_range e he nu V hV] at hc
  exact hc

theorem comap_of_map_eq_restrict
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X→Y) (he : MeasurableEmbedding e) (nu : Measure X) (mu : Measure Y)
    (h : Measure.map e nu=mu.restrict (range e)) : Measure.comap e mu=nu := by
  have hc := congrArg (Measure.comap e) h
  rw [he.comap_map,comap_restrict_of_range e he mu (range e) Subset.rfl] at hc
  exact hc.symm

theorem comap_prod_right
    {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]
    (mu : Measure X) (nu : Measure T) (e : Y→T) (he : MeasurableEmbedding e)
    [SFinite mu] [SFinite nu] [SFinite (Measure.comap e nu)] :
    Measure.comap (Prod.map id e) (mu.prod nu)=mu.prod (Measure.comap e nu) := by
  apply comap_of_map_eq_restrict (Prod.map id e) (MeasurableEmbedding.id.prodMap he)
  calc
    _ = (Measure.map id mu).prod (Measure.map e (Measure.comap e nu)) :=
      (Measure.map_prod_map mu (Measure.comap e nu) measurable_id he.measurable).symm
    _ = mu.prod (nu.restrict (range e)) := by rw [Measure.map_id,he.map_comap]
    _ = (mu.prod nu).restrict (univ×ˢrange e) := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ:=mu) (ν:=nu) univ (range e))
    _ = _ := by rw [Set.range_prodMap,Set.range_id]

#print axioms comap_of_restrict_eq
#print axioms comap_prod_right
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CollarMeasurePullbackTools

