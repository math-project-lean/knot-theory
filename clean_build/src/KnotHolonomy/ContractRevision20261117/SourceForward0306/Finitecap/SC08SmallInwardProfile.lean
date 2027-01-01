import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07SmoothProfile
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open SC07

theorem smallNormal_range {r ε s t : ℝ} (hr : 0 < r) (hre : r ≤ ε)
    (ht : t ∈ Ico 0 ε) : normalHomotopy r (s,t) ∈ Ico 0 ε := by
  by_cases hn : t < r
  · have H := normalHomotopy_mem hr (s:=s) ⟨ht.1,hn⟩
    exact ⟨H.1,H.2.trans_le hre⟩
  · rwa [normalHomotopy_fixed hr (by linarith : r/2 ≤ t)]

theorem smallNormal_positive_interior {r ε s t : ℝ} (hr : 0 < r)
    (ht : t ∈ Ioo 0 ε) : 0 < normalHomotopy r (s,t) := by
  by_cases hn : t < r
  · exact normalHomotopy_positive hr ⟨ht.1,hn⟩
  · rw [normalHomotopy_fixed hr (by linarith : r/2 ≤ t)]; exact ht.1

theorem smallNormal_end_positive {r ε t : ℝ} (hr : 0 < r)
    (ht : t ∈ Ico 0 ε) : 0 < normalHomotopy r (1,t) := by
  rw [normalHomotopy_time_stop le_rfl]
  by_cases hn : t < r
  · exact (endpointNormal_pos_lt hr ⟨ht.1,hn⟩).1
  · rw [endpointNormal_identity hr (by linarith : r/2 ≤ t)]
    linarith

theorem smallNormal_inner_slab {r s t : ℝ} (hr : 0 < r)
    (ht : t ∈ Icc 0 (r/2)) : normalHomotopy r (s,t) ∈ Ico 0 r :=
  normalHomotopy_mem hr ⟨ht.1,ht.2.trans_lt (by linarith)⟩

#print axioms smallNormal_range
#print axioms smallNormal_end_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
