import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07SmoothProfile
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07

variable {F : Type*} [TopologicalSpace F]
variable (B : Set F) (ε : ℝ)
abbrev CollarDomain := ↥(B ×ˢ Ico 0 ε)

def collarStepped (hε : 0 < ε) (s : ℝ) (z : CollarDomain B ε) : CollarDomain B ε :=
  ⟨(z.val.1, normalHomotopy ε (s,z.val.2)), z.property.1,
    normalHomotopy_mem hε z.property.2⟩

variable {U : Set F} (H : CollarDomain B ε ≃ₜ U) (hε : 0 < ε)

def collarPush (s : ℝ) (p : F) : F := by
  classical
  exact if hp : p ∈ U then (H (collarStepped B ε hε s (H.symm ⟨p,hp⟩))).val else p

theorem collarPush_read (s : ℝ) (z : CollarDomain B ε) :
    collarPush B ε H hε s (H z).val = (H (collarStepped B ε hε s z)).val := by
  unfold collarPush
  rw [dif_pos (H z).property]
  rw [H.symm_apply_apply]

theorem collarPush_fixed_outside (s : ℝ) {p : F} (hp : p ∉ U) :
    collarPush B ε H hε s p = p := by simp [collarPush, hp]

theorem collarPush_start {s : ℝ} (hs : s ≤ 0) (p : F) :
    collarPush B ε H hε s p = p := by
  by_cases hp : p ∈ U
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hp⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    rw [←hh,collarPush_read]
    have hr : collarStepped B ε hε s z = z := by
      apply Subtype.ext
      exact Prod.ext rfl (normalHomotopy_time_start hs)
    rw [hr]
  · exact collarPush_fixed_outside B ε H hε s hp

theorem collarPush_stop {s : ℝ} (hs : 1 ≤ s) (p : F) :
    collarPush B ε H hε s p = collarPush B ε H hε 1 p := by
  by_cases hp : p ∈ U
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hp⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    rw [←hh,collarPush_read,collarPush_read]
    have hr : collarStepped B ε hε s z = collarStepped B ε hε 1 z := by
      apply Subtype.ext
      exact Prod.ext rfl ((normalHomotopy_time_stop hs).trans (normalHomotopy_time_stop le_rfl).symm)
    rw [hr]
  · rw [collarPush_fixed_outside B ε H hε s hp,collarPush_fixed_outside B ε H hε 1 hp]

theorem collarPush_collar_fixed (s : ℝ) (z : CollarDomain B ε) (ht : ε / 2 ≤ z.val.2) :
    collarPush B ε H hε s (H z).val = (H z).val := by
  rw [collarPush_read]
  have hr : collarStepped B ε hε s z = z := by
    apply Subtype.ext
    exact Prod.ext rfl (normalHomotopy_fixed hε ht)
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
theorem collarPush_preserves_interior (s : ℝ) {p : F} (hp : p ∉ B) :
    collarPush B ε H hε s p ∉ B := by
  by_cases hu : p ∈ U
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hu⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    rw [←hh,collarPush_read]
    apply (collarPos_iff B ε H hε hzero _).mpr
    apply normalHomotopy_positive hε
    exact ⟨(collarPos_iff B ε H hε hzero _).mp (hh ▸ hp),z.property.2.2⟩
  · rwa [collarPush_fixed_outside B ε H hε s hu]

include hzero in
theorem collarPush_end_interior (p : F) :
    collarPush B ε H hε 1 p ∉ B := by
  by_cases hu : p ∈ U
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hu⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    rw [←hh,collarPush_read]
    apply (collarPos_iff B ε H hε hzero _).mpr
    change 0 < normalHomotopy ε (1,z.val.2)
    rw [normalHomotopy_time_stop le_rfl]
    exact (endpointNormal_pos_lt hε z.property.2).1
  · rw [collarPush_fixed_outside B ε H hε 1 hu]
    exact fun h => hu (boundary_subset_range B ε H hε hzero h)

#print axioms collarPush_end_interior
#print axioms collarPush_preserves_interior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
