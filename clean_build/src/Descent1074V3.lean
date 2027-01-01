import Native1073ActualInvariantSeed
noncomputable section
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {X:Type u} [TopologicalSpace X]
open Registry809

def native1074Descend (C:Native949ChartData X) (f:Model 4 → ℝ) (q:X) : ℝ := by
 classical
 exact if h:∃z∈C.domain,C.projection z=q then f h.choose else 0

theorem native1074_descend_readback (C:Native949ChartData X) (f:Model 4 → ℝ)
 (hinv:∀ a z,z∈C.domain → f (C.deck a z)=f z) (z:Model 4) (hz:z∈C.domain) :
 native1074Descend C f (C.projection z)=f z :=by
 classical
 unfold native1074Descend
 split_ifs with h
 · obtain ⟨a,ha⟩:=(C.projection_fibres h.choose z h.choose_spec.1 hz).mp h.choose_spec.2
   exact (hinv a h.choose h.choose_spec.1).symm.trans (congrArg f ha)
 · exact (h ⟨z,hz,rfl⟩).elim

theorem native1074_descend_outside (C:Native949ChartData X) (f:Model 4 → ℝ)
 (K:Set (Model 4)) (zero:∀ z∈C.domain,z∉K → f z=0) (q:X)
 (hq:q∉C.projection '' K) : native1074Descend C f q=0 :=by
 classical
 unfold native1074Descend
 split_ifs with h
 · apply zero h.choose h.choose_spec.1
   intro hk
   exact hq ⟨h.choose,hk,h.choose_spec.2⟩
 · rfl

theorem native1074_image_compact_closed [T2Space X] (C:Native949ChartData X)
 (K:Set (Model 4)) (kc:IsCompact K) (kd:K⊆C.domain) :
 IsCompact (C.projection '' K) ∧ IsClosed (C.projection '' K) ∧
 C.projection '' K ⊆ C.projection '' C.domain :=by
 have hc:=kc.image_of_continuousOn (C.projection_continuous.mono kd)
 exact ⟨hc,hc.isClosed,Set.image_mono kd⟩
#print axioms native1074_descend_readback
#print axioms native1074_descend_outside
#print axioms native1074_image_compact_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306
