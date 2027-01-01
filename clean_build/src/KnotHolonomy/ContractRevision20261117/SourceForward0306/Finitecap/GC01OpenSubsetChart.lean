import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01BoundaryChartRestriction
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Turn a proved homeomorphism between actual open subsets into a partial
chart. Off-domain defaults are explicit and carry no mathematical claim. -/
def openSubsetChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (x0 : X) (y0 : Y) : OpenPartialHomeomorph X Y := by
  classical
  let f : X → Y := fun x => if hx : x ∈ U then (e ⟨x,hx⟩).val else y0
  let g : Y → X := fun y => if hy : y ∈ V then (e.symm ⟨y,hy⟩).val else x0
  have hf : ∀ z : U, f z.val = (e z).val := by
    intro z
    simp only [f,dif_pos z.property]
  have hg : ∀ z : V, g z.val = (e.symm z).val := by
    intro z
    simp only [g,dif_pos z.property]
  refine {
    toFun := f
    invFun := g
    source := U
    target := V
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    open_source := hU
    open_target := hV }
  · intro x hx
    rw [hf ⟨x,hx⟩]
    exact (e ⟨x,hx⟩).property
  · intro y hy
    rw [hg ⟨y,hy⟩]
    exact (e.symm ⟨y,hy⟩).property
  · intro x hx
    rw [hf ⟨x,hx⟩,hg (e ⟨x,hx⟩),e.symm_apply_apply]
  · intro y hy
    rw [hg ⟨y,hy⟩,hf (e.symm ⟨y,hy⟩),e.apply_symm_apply]
  · apply continuousOn_iff_continuous_restrict.mpr
    have heq : (fun z : U => f z.val) = (fun z : U => (e z).val) := funext hf
    change Continuous (fun z : U => f z.val)
    rw [heq]
    exact continuous_subtype_val.comp e.continuous
  · apply continuousOn_iff_continuous_restrict.mpr
    have heq : (fun z : V => g z.val) = (fun z : V => (e.symm z).val) := funext hg
    change Continuous (fun z : V => g z.val)
    rw [heq]
    exact continuous_subtype_val.comp e.symm.continuous

#print axioms openSubsetChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
