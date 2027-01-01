import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08SmallInwardProfile
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CollarPushTopology
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08

variable {F : Type*} [TopologicalSpace F]
variable (B : Set F) (ε : ℝ)
open SC07
variable (r : ℝ) (hr : 0 < r) (hre : r ≤ ε)

def smallStepped (s : ℝ) (z : CollarDomain B ε) : CollarDomain B ε :=
  ⟨(z.val.1, normalHomotopy r (s,z.val.2)), z.property.1,
    smallNormal_range hr hre z.property.2⟩

variable {U : Set F} (H : CollarDomain B ε ≃ₜ U)

def smallPush (s : ℝ) (p : F) : F := by
  classical
  exact if hp : p ∈ U then (H (smallStepped B ε r hr hre s (H.symm ⟨p,hp⟩))).val else p

theorem smallPush_read (s : ℝ) (z : CollarDomain B ε) :
    smallPush B ε r hr hre H s (H z).val = (H (smallStepped B ε r hr hre s z)).val := by
  unfold smallPush
  rw [dif_pos (H z).property]
  rw [H.symm_apply_apply]

theorem smallPush_fixed_outside (s : ℝ) {p : F} (hp : p ∉ U) :
    smallPush B ε r hr hre H s p = p := by simp [smallPush, hp]

theorem smallPush_start {s : ℝ} (hs : s ≤ 0) (p : F) :
    smallPush B ε r hr hre H s p = p := by
  by_cases hp : p ∈ U
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hp⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    rw [←hh,smallPush_read]
    have hr : smallStepped B ε r hr hre s z = z := by
      apply Subtype.ext
      exact Prod.ext rfl (normalHomotopy_time_start hs)
    rw [hr]
  · exact smallPush_fixed_outside B ε r hr hre H s hp

theorem smallPush_stop {s : ℝ} (hs : 1 ≤ s) (p : F) :
    smallPush B ε r hr hre H s p = smallPush B ε r hr hre H 1 p := by
  by_cases hp : p ∈ U
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hp⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    rw [←hh,smallPush_read,smallPush_read]
    have hr : smallStepped B ε r hr hre s z = smallStepped B ε r hr hre 1 z := by
      apply Subtype.ext
      exact Prod.ext rfl ((normalHomotopy_time_stop hs).trans (normalHomotopy_time_stop le_rfl).symm)
    rw [hr]
  · rw [smallPush_fixed_outside B ε r hr hre H s hp,smallPush_fixed_outside B ε r hr hre H 1 hp]

theorem smallPush_collar_fixed (s : ℝ) (z : CollarDomain B ε) (ht : r / 2 ≤ z.val.2) :
    smallPush B ε r hr hre H s (H z).val = (H z).val := by
  rw [smallPush_read]
  have hr : smallStepped B ε r hr hre s z = z := by
    apply Subtype.ext
    exact Prod.ext rfl (normalHomotopy_fixed hr ht)
  rw [hr]

variable (hε : 0 < ε)
variable (hzero : ∀ b : B, (H ⟨(b.val,0), b.property, le_rfl, hε⟩).val = b.val)

include hzero in
theorem smallPush_preserves_interior (s : ℝ) {p : F} (hp : p ∉ B) :
    smallPush B ε r hr hre H s p ∉ B := by
  by_cases hu : p ∈ U
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hu⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    rw [←hh,smallPush_read]
    apply (collarPos_iff B ε H hε hzero _).mpr
    apply smallNormal_positive_interior hr
    exact ⟨(collarPos_iff B ε H hε hzero _).mp (hh ▸ hp),z.property.2.2⟩
  · rwa [smallPush_fixed_outside B ε r hr hre H s hu]

include hzero in
theorem smallPush_end_interior (p : F) :
    smallPush B ε r hr hre H 1 p ∉ B := by
  by_cases hu : p ∈ U
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hu⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    rw [←hh,smallPush_read]
    apply (collarPos_iff B ε H hε hzero _).mpr
    change 0 < normalHomotopy r (1,z.val.2)
    exact smallNormal_end_positive hr z.property.2
  · rw [smallPush_fixed_outside B ε r hr hre H 1 hu]
    exact fun h => hu (boundary_subset_range B ε H hε hzero h)

#print axioms smallPush_end_interior
#print axioms smallPush_preserves_interior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
