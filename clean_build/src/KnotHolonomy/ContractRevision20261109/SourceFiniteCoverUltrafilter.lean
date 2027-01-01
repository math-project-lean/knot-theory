import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.Compactness.Compact

/-! The minimum compactness direction for an actual finite covering.
If an ultrafilter's projected points tend to a base point, a genuine point
of that fibre is a limit upstairs. The actual local trivialization and
the finite fibre supply the limit; properness is not an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
universe u v
namespace KnotHolonomy.ContractRevision20261109.SourceFiniteCoverUltrafilter

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : E → B}

theorem finiteCover_ultrafilter_lift (hf : IsCoveringMap f) (b : B)
    [Nonempty (f ⁻¹' {b})] [Finite (f ⁻¹' {b})]
    (u : Ultrafilter E) (hu : Tendsto f (u : Filter E) (𝓝 b)) :
    ∃ e : E, f e=b ∧ (u : Filter E)≤𝓝 e := by
  let t := (hf b).toTrivialization
  let v : Ultrafilter (f ⁻¹' {b}) := u.map (fun e => (t e).2)
  have hv : ∃ i : f ⁻¹' {b}, (v : Filter (f ⁻¹' {b}))≤𝓝 i := by
    obtain ⟨i,_,hi⟩ := (isCompact_iff_ultrafilter_le_nhds.mp
      (isCompact_univ : IsCompact (univ : Set (f ⁻¹' {b})))) v (by simp)
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hv
  have hbase : b∈t.baseSet := (hf b).mem_toTrivialization_baseSet
  have htarget : (b,i)∈t.target := by
    rw [t.target_eq]
    exact ⟨hbase,mem_univ _⟩
  have hmem : ∀ᶠ e in (u : Filter E), e∈t.source := by
    have h := hu.eventually (t.open_baseSet.mem_nhds hbase)
    filter_upwards [h] with e he
    exact t.mem_source.mpr he
  have hi' : Tendsto (fun e => (t e).2) (u : Filter E) (𝓝 i) := hi
  have ht : Tendsto (fun e => t e) (u : Filter E) (𝓝 (b,i)) := by
    apply (hu.prodMk_nhds hi').congr'
    filter_upwards [hmem] with e he
    change (f e,(t e).2)=t e
    exact Prod.ext (t.proj_toFun e he).symm rfl
  have hback := (t.toOpenPartialHomeomorph.symm.continuousAt htarget).tendsto.comp ht
  have hlim : Tendsto id (u : Filter E) (𝓝 (t.toOpenPartialHomeomorph.symm (b,i))) := by
    apply hback.congr'
    filter_upwards [hmem] with e he
    exact t.toOpenPartialHomeomorph.left_inv he
  exact ⟨t.toOpenPartialHomeomorph.symm (b,i),t.proj_symm_apply htarget,
    by simpa only [Tendsto,map_id] using hlim⟩

#print axioms finiteCover_ultrafilter_lift
end KnotHolonomy.ContractRevision20261109.SourceFiniteCoverUltrafilter
