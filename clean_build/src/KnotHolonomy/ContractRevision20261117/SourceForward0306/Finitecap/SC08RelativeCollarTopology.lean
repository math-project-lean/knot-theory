import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08RelativeCollarProfile
noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08

variable {F : Type*} [TopologicalSpace F]
variable (B : Set F) (ε : ℝ)
open SC07

def collarCollapsed (s : ℝ) (z : CollarDomain B ε) : CollarDomain B ε :=
  ⟨(z.val.1, collapseNormal ε (s,z.val.2)), z.property.1,
    collapseNormal_mem z.property.2⟩

variable {U : Set F} (H : CollarDomain B ε ≃ₜ U) (hε : 0 < ε)

def collarCollapse (hε : 0 < ε) (s : ℝ) (p : F) : F := by
  classical
  exact if hp : p ∈ U then (H (collarCollapsed B ε s (H.symm ⟨p,hp⟩))).val else p

theorem collarCollapse_read (s : ℝ) (z : CollarDomain B ε) :
    collarCollapse B ε H hε s (H z).val = (H (collarCollapsed B ε s z)).val := by
  unfold collarCollapse
  rw [dif_pos (H z).property]
  rw [H.symm_apply_apply]

theorem collarCollapse_fixed_outside (s : ℝ) {p : F} (hp : p ∉ U) :
    collarCollapse B ε H hε s p = p := by simp [collarCollapse, hp]

theorem collarCollapse_start {s : ℝ} (hs : s ≤ 0) (p : F) :
    collarCollapse B ε H hε s p = p := by
  by_cases hp : p ∈ U
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hp⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    rw [←hh,collarCollapse_read]
    have hr : collarCollapsed B ε s z = z := by
      apply Subtype.ext
      exact Prod.ext rfl (collapseNormal_start hs)
    rw [hr]
  · exact collarCollapse_fixed_outside B ε H hε s hp

theorem collarCollapse_stop {s : ℝ} (hs : 1 ≤ s) (p : F) :
    collarCollapse B ε H hε s p = collarCollapse B ε H hε 1 p := by
  by_cases hp : p ∈ U
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hp⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    rw [←hh,collarCollapse_read,collarCollapse_read]
    have hr : collarCollapsed B ε s z = collarCollapsed B ε 1 z := by
      apply Subtype.ext
      exact Prod.ext rfl ((collapseNormal_stop hs).trans (collapseNormal_stop le_rfl).symm)
    rw [hr]
  · rw [collarCollapse_fixed_outside B ε H hε s hp,collarCollapse_fixed_outside B ε H hε 1 hp]

theorem collarCollapse_collar_fixed (s : ℝ) (z : CollarDomain B ε) (ht : ε / 2 ≤ z.val.2) :
    collarCollapse B ε H hε s (H z).val = (H z).val := by
  rw [collarCollapse_read]
  have hr : collarCollapsed B ε s z = z := by
    apply Subtype.ext
    exact Prod.ext rfl (collapseNormal_fixed hε ht)
  rw [hr]

variable (hzero : ∀ b : B, (H ⟨(b.val,0), b.property, le_rfl, hε⟩).val = b.val)

include hzero in
theorem boundary_subset_range : B ⊆ U := by
  intro b hb
  let z : CollarDomain B ε := ⟨(b,0),hb,le_rfl,hε⟩
  have he : (H z).val = b := hzero ⟨b,hb⟩
  exact he ▸ (H z).property

include hzero in
theorem collarPos_iff (z : CollarDomain B ε) :
    (H z).val ∉ B ↔ 0 < z.val.2 := by
  constructor
  · intro hz
    by_contra! h
    apply hz
    have ht : z.val.2 = 0 := le_antisymm h z.property.2.1
    let b : B := ⟨z.val.1,z.property.1⟩
    have he : z = ⟨(b.val,0), b.property,le_rfl,hε⟩ := Subtype.ext (Prod.ext rfl ht)
    rw [he,hzero]
    exact b.property
  · intro ht hb
    let b : B := ⟨(H z).val,hb⟩
    let y : CollarDomain B ε := ⟨(b.val,0), b.property,le_rfl,hε⟩
    have hy : H y = H z := Subtype.ext (hzero b)
    have he : y = z := H.injective hy
    exact (ne_of_gt ht) (congrArg (fun a : CollarDomain B ε => a.val.2) he).symm

include hzero in
include hzero in
theorem collarCollapse_boundary (s : ℝ) (p : F) (hp : p ∈ B) :
    collarCollapse B ε H hε s p = p := by
  let b : B := ⟨p,hp⟩
  let z : CollarDomain B ε := ⟨(p,0),hp,le_rfl,hε⟩
  have he : (H z).val = p := hzero b
  rw [← he,collarCollapse_read]
  congr 2
  exact Subtype.ext (Prod.ext rfl (collapseNormal_zero ε s))

theorem collarCollapse_end_slab (z : CollarDomain B ε) (hz : z.val.2 ≤ ε/8) :
    collarCollapse B ε H hε 1 (H z).val =
      (H ⟨(z.val.1,0),z.property.1,le_rfl,hε⟩).val := by
  rw [collarCollapse_read]
  congr 2
  exact Subtype.ext (Prod.ext rfl (collapseNormal_inner hε hz))

#print axioms collarCollapse_boundary
#print axioms collarCollapse_end_slab
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
