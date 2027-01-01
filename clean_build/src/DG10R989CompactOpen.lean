import DG10R989CompactTube
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R989
open KnotHolonomy.Dots.SharedGeometry DG08

theorem compact_image_open_parameter_tube
 {X Y:Type*} [MetricSpace X] [TopologicalSpace Y]
 (F:E4×X→Y) (V:Set E4) (hV:IsOpen V) (h0:(0:E4)∈V)
 (hF:ContinuousOn F (V×ˢ univ))
 (C:Set X) (hC:IsCompact C) (O:Set Y) (hO:IsOpen O)
 (hbase:∀z∈C,F (0,z)∈O) :
 ∃η:ℝ,0<η ∧ ∀p,‖p‖<η→∀z∈C,F (p,z)∈O := by
 apply compact_metric_germ_parameter_tube C hC (fun t=>F t∈O)
 intro z hz
 have hc:ContinuousAt F (0,z):=hF.continuousAt
   ((hV.prod isOpen_univ).mem_nhds ⟨h0,mem_univ z⟩)
 exact hc.preimage_mem_nhds (hO.mem_nhds (hbase z hz))

theorem finite_compact_image_open_parameter_tube
 {X Y:Type*} [MetricSpace X] [TopologicalSpace Y]
 (F:E4×X→Y) (V:Set E4) (hV:IsOpen V) (h0:(0:E4)∈V)
 (hF:ContinuousOn F (V×ˢ univ)) (m:ℕ)
 (C:Fin m→Set X) (hC:∀k,IsCompact (C k))
 (O:Fin m→Set Y) (hO:∀k,IsOpen (O k))
 (hbase:∀k z,z∈C k→F (0,z)∈O k) :
 ∃η:ℝ,0<η ∧ ∀p,‖p‖<η→∀k z,z∈C k→F (p,z)∈O k := by
 classical
 have hh:∀k,∃η:ℝ,0<η ∧ ∀p,‖p‖<η→∀z∈C k,F (p,z)∈O k :=
   fun k=>compact_image_open_parameter_tube F V hV h0 hF (C k) (hC k) (O k) (hO k) (hbase k)
 choose r hr hs using hh
 obtain ⟨η,hη,hηr⟩:=finitePatch_common_buffer Finset.univ r hr
 refine ⟨η,hη,?_⟩
 intro p hp k z hz
 exact hs k p (hp.trans_le (hηr k (Finset.mem_univ k))) z hz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R989
