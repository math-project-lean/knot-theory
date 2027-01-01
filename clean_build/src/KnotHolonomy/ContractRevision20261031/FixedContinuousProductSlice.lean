import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Constructions.SumProd

/-!
One good time of a continuous product representative recovers the SAME
spatial AE class. No evaluation of an arbitrary L2 representative on a
preassigned slice is asserted, and no measurable-predicate premise is used.
SOURCE_ONLY until exact native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology

namespace KnotHolonomy.ContractRevision20261031.FixedContinuousProductSlice

theorem exists_continuous_spatial_representative
    {X T Y : Type*} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace T]
    (mu : Measure X) (nu : Measure T) [SFinite mu] [SFinite nu]
    (U : Set X) (hU : MeasurableSet U) (V : Set T) (hV : nu V ≠ 0)
    (f : X → Y) (F : X × T → Y)
    (hc : ContinuousOn F (U ×ˢ V))
    (hae : ∀ᵐ p ∂mu.prod nu, p ∈ U ×ˢ V → F p = f p.1) :
    ∃ g : X → Y, ContinuousOn g U ∧ f =ᵐ[mu.restrict U] g := by
  have hswap : ∀ᵐ p ∂nu.prod mu,
      (p.2,p.1) ∈ U ×ˢ V → F (p.2,p.1) = f p.2 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae
  have htime : ∀ᵐ t ∂nu, ∀ᵐ x ∂mu,
      (x,t) ∈ U ×ˢ V → F (x,t) = f x := Measure.ae_ae_of_ae_prod hswap
  obtain ⟨t,ht,htgood⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hV (ae_restrict_of_ae htime)
  refine ⟨fun x => F (x,t),hc.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun x hx => ⟨hx,ht⟩),?_⟩
  rw [Filter.EventuallyEq,ae_restrict_iff' hU]
  filter_upwards [htgood] with x hx hxU
  exact (hx ⟨hxU,ht⟩).symm

#print axioms exists_continuous_spatial_representative
end KnotHolonomy.ContractRevision20261031.FixedContinuousProductSlice
end
