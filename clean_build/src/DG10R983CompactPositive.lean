import DG10R982SameFamily
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R983
open DG08

theorem compact_positive_parameter_tube
 {P X:Type*} [NormedAddCommGroup P] [MetricSpace X]
 (U:Set P) (V K:Set X) (hU:IsOpen U) (hV:IsOpen V) (h0:(0:P)∈U)
 (hK:IsCompact K) (hKV:K⊆V) (s:P×X→ℝ)
 (hs:ContinuousOn s (U×ˢV)) (hpos:∀x∈K,0<s (0,x)) :
 ∃δ:ℝ,0<δ ∧ ∀p,‖p‖<δ→∀x∈K,0<s (p,x) := by
 classical
 have hlocal (x:K):∃r:ℝ,0<r ∧ ball ((0:P),x.val) r⊆s⁻¹' Ioi 0 := by
   have hc:ContinuousAt s ((0:P),x.val):=
     hs.continuousAt ((hU.prod hV).mem_nhds ⟨h0,hKV x.property⟩)
   exact Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (Ioi_mem_nhds (hpos x x.property)))
 choose r hr hball using hlocal
 obtain ⟨T,hT⟩:=hK.elim_finite_subcover (fun x:K=>ball x.val (r x/2)) (fun _=>isOpen_ball)
   (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (hr ⟨x,hx⟩))⟩)
 obtain ⟨δ,hδ,hδr⟩:=finitePatch_common_buffer T (fun x=>r x/2) (fun x=>half_pos (hr x))
 refine ⟨δ,hδ,?_⟩
 intro p hp x hx
 obtain ⟨q,hq,hxq⟩:=mem_iUnion₂.mp (hT hx)
 apply hball q
 have hpq:‖p‖<r q := (hp.trans_le (hδr q hq)).trans (by linarith [hr q])
 have hxq':dist x q.val<r q := (mem_ball.mp hxq).trans (by linarith [hr q])
 simpa only [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff] using And.intro hpq hxq'
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R983
