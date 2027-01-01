import DG11R1017Joint
noncomputable section
set_option autoImplicit false
open Set Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
/-- A genuine new source chart gets a NEW small closed ball, inside the old
open chart ball's actual source image. No equality of charts or radii. -/
theorem new_chart_closed_subball {X E F:Type*} [TopologicalSpace X]
 [MetricSpace E] [MetricSpace F]
 (e:OpenPartialHomeomorph X E) (a:OpenPartialHomeomorph X F)
 (z:X) (he:z∈e.source) (ha:z∈a.source) (r:ℝ) (hr:0<r) :
 ∃δ:ℝ,0<δ ∧ closedBall (a z) δ⊆a.target ∧
 a.symm '' closedBall (a z) δ⊆e.symm '' ball (e z) r := by
 let U:Set X:=e.source∩e ⁻¹' ball (e z) r
 have hu:IsOpen U:=e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
 have hz:z∈U:=⟨he,mem_ball_self hr⟩
 let W:Set F:=a.target∩a.symm ⁻¹' U
 have hw:IsOpen W:=a.symm.continuousOn.isOpen_inter_preimage a.open_target hu
 have haz:a z∈W:=⟨a.map_source ha,by
   change a.symm (a z)∈U
   rw [a.left_inv ha]
   exact hz⟩
 obtain ⟨s,hs,hsub⟩:=Metric.isOpen_iff.mp hw (a z) haz
 have hsmall:closedBall (a z) (s/2)⊆W:=by
   intro v hv
   apply hsub
   exact (mem_closedBall.mp hv).trans_lt (half_lt_self hs)
 refine ⟨s/2,half_pos hs,fun v hv=>(hsmall hv).1,?_⟩
 intro y hy
 obtain ⟨v,hv,rfl⟩:=hy
 have hU: a.symm v∈U:=(hsmall hv).2
 exact ⟨e (a.symm v),hU.2,e.left_inv hU.1⟩

/-- Existing disjointness survives the coordinate change by inclusion, rather
than reselecting a new independent family of local windows. -/
theorem family_new_chart_closed_subballs {I X E F:Type*} [TopologicalSpace X]
 [MetricSpace E] [MetricSpace F]
 (e:I→OpenPartialHomeomorph X E) (a:I→OpenPartialHomeomorph X F) (z:I→X)
 (he:∀i,z i∈(e i).source) (ha:∀i,z i∈(a i).source) (r:I→ℝ) (hr:∀i,0<r i)
 (sep:∀i j,i≠j→Disjoint ((e i).symm '' closedBall (e i (z i)) (r i))
   ((e j).symm '' closedBall (e j (z j)) (r j))) :
 ∃δ:I→ℝ,(∀i,0<δ i) ∧ (∀i,closedBall (a i (z i)) (δ i)⊆(a i).target) ∧
 (∀i,(a i).symm '' closedBall (a i (z i)) (δ i)⊆(e i).symm '' ball (e i (z i)) (r i)) ∧
 ∀i j,i≠j→Disjoint ((a i).symm '' closedBall (a i (z i)) (δ i))
   ((a j).symm '' closedBall (a j (z j)) (δ j)) := by
 classical
 choose δ hδ ht hsub using fun i=>new_chart_closed_subball (e i) (a i) (z i) (he i) (ha i) (r i) (hr i)
 refine ⟨δ,hδ,ht,hsub,?_⟩
 intro i j hij
 exact (sep i j hij).mono ((hsub i).trans (image_mono ball_subset_closedBall))
   ((hsub j).trans (image_mono ball_subset_closedBall))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
