import Registry809Core
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
universe u v
variable {E:Type u} {M:Type v} [TopologicalSpace E] [TopologicalSpace M]
def native949Extend {U:Set E} (p:U→M) (b:U) (x:E) : M :=
 by
 classical
 exact if h:x∈U then p ⟨x,h⟩ else p b
omit [TopologicalSpace E] [TopologicalSpace M] in
@[simp] theorem native949_extend_apply {U:Set E} (p:U→M) (b:U) (x:U) :
 native949Extend p b x=p x := by simp [native949Extend]
theorem native949_extend_continuous {U:Set E} (p:U→M) (b:U) (hp:Continuous p) :
 ContinuousOn (native949Extend p b) U := by
 rw [continuousOn_iff_continuous_domRestrict]
 convert hp using 1
 ext x
 exact native949_extend_apply p b x
omit [TopologicalSpace E] [TopologicalSpace M] in
theorem native949_extend_image {U:Set E} (p:U→M) (b:U) (V:Set E) (h:V⊆U) :
 native949Extend p b '' V=p '' (Subtype.val ⁻¹' V) := by
 ext y
 constructor
 · rintro ⟨x,hx,rfl⟩
   exact ⟨⟨x,h hx⟩,hx,(native949_extend_apply p b ⟨x,h hx⟩).symm⟩
 · rintro ⟨x,hx,rfl⟩
   exact ⟨x,hx,native949_extend_apply p b x⟩
theorem native949_extend_open {U:Set E} (p:U→M) (b:U) (hp:IsOpenMap p)
 (V:Set E) (hv:IsOpen V) (h:V⊆U) : IsOpen (native949Extend p b '' V) := by
 rw [native949_extend_image p b V h]
 exact hp _ (hv.preimage continuous_subtype_val)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
