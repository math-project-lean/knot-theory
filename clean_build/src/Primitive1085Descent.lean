import Primitive1085Seed
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
universe u
variable {X:Type u} [TopologicalSpace X]
def descend (C:Chart X) (f:E → ℝ) (q:X) : ℝ := by
 classical
 exact if h:∃z∈C.domain,C.projection z=q then f h.choose else 0

theorem descend_readback (C:Chart X) (f:E → ℝ)
 (hinv:∀ a z,z∈C.domain → f (C.deck a z)=f z) (z:E) (hz:z∈C.domain) :
 descend C f (C.projection z)=f z :=by
 classical
 unfold descend
 split_ifs with h
 · obtain ⟨a,ha⟩:=(C.projection_fibres h.choose z h.choose_spec.1 hz).mp h.choose_spec.2
   exact (hinv a h.choose h.choose_spec.1).symm.trans (congrArg f ha)
 · exact (h ⟨z,hz,rfl⟩).elim

theorem descend_outside (C:Chart X) (f:E → ℝ)
 (K:Set E) (zero:∀ z∈C.domain,z∉K → f z=0) (q:X)
 (hq:q∉C.projection '' K) : descend C f q=0 :=by
 classical
 unfold descend
 split_ifs with h
 · apply zero h.choose h.choose_spec.1
   intro hk
   exact hq ⟨h.choose,hk,h.choose_spec.2⟩
 · rfl

theorem image_compact_closed [T2Space X] (C:Chart X)
 (K:Set E) (kc:IsCompact K) (kd:K⊆C.domain) :
 IsCompact (C.projection '' K) ∧ IsClosed (C.projection '' K) ∧
 C.projection '' K ⊆ C.projection '' C.domain :=by
 have hc:=kc.image_of_continuousOn (C.projection_continuous.mono kd)
 exact ⟨hc,hc.isClosed,Set.image_mono kd⟩
end GC10Primitive1085
