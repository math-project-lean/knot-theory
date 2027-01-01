import DG10R988RegularGerm
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R989
open KnotHolonomy.Dots.SharedGeometry DG08
theorem compact_metric_germ_parameter_tube
 {X:Type*} [MetricSpace X]
 (C:Set X) (hC:IsCompact C) (G:E4×X→Prop)
 (hG:∀z∈C,∀ᶠt in 𝓝 ((0:E4),z),G t) :
 ∃η:ℝ,0<η ∧ ∀p,‖p‖<η→∀z∈C,G (p,z) := by
 classical
 have hlocal (z:C):∃r:ℝ,0<r ∧ ball ((0:E4),z.val) r⊆{t | G t} :=
   Metric.mem_nhds_iff.mp (hG z z.property)
 choose r hr hball using hlocal
 obtain ⟨T,hcover⟩:=hC.elim_finite_subcover (fun z:C=>ball z.val (r z/2)) (fun _=>isOpen_ball)
   (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr ⟨z,hz⟩))⟩)
 obtain ⟨η,hη,hηr⟩:=finitePatch_common_buffer T (fun z=>r z/2) (fun z=>half_pos (hr z))
 refine ⟨η,hη,?_⟩
 intro p hp z hz
 obtain ⟨q,hq,hzq⟩:=mem_iUnion₂.mp (hcover hz)
 apply hball q
 have hpq:‖p‖<r q := (hp.trans_le (hηr q hq)).trans (by linarith [hr q])
 have hzq':dist z q.val<r q := (mem_ball.mp hzq).trans (by linarith [hr q])
 simpa only [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff] using And.intro hpq hzq'
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R989
