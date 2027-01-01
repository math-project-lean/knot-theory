import DG11R1002Separated
noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1002
open KnotHolonomy.Dots.SharedGeometry
/-- Select actual coordinate closed balls in preassigned charts, with pairwise
separated source images and exactly the prescribed zero in each image. -/
theorem finite_chart_closedBalls {X:Type*} [MetricSpace X]
 (C:Set X) (hc:C.Finite)
 (e:C→OpenPartialHomeomorph X E4) (he:∀z,(z:X)∈(e z).source)
 (r:C→ℝ) (hr:∀z,0<r z) :
 ∃ρ:C→ℝ,(∀z,0<ρ z) ∧
 (∀z,closedBall (e z z) (ρ z)⊆ball (e z z) (r z)∩(e z).target) ∧
 (∀z w:C,z≠w→Disjoint ((e z).symm '' closedBall (e z z) (ρ z))
   ((e w).symm '' closedBall (e w w) (ρ w))) ∧
 ∀z,((e z).symm '' closedBall (e z z) (ρ z))∩C={z.val} := by
 classical
 obtain ⟨R,hR,hsep,hzero⟩:=finite_separated_closedBalls C hc
 have hi:∀z:C,∃s:ℝ,0<s ∧ ball (e z z) s⊆
     (e z).target∩(e z).symm ⁻¹' ball (z:X) (R z):=by
   intro z
   have ht: e z z∈(e z).target:=(e z).map_source (he z)
   have hc':ContinuousAt (e z).symm (e z z):=
     (e z).symm.continuousOn.continuousAt ((e z).open_target.mem_nhds ht)
   have hmem:ball (z:X) (R z)∈𝓝 ((e z).symm (e z z)):=by
     rw [(e z).left_inv (he z)]
     exact isOpen_ball.mem_nhds (mem_ball_self (hR z))
   have hp: (e z).symm ⁻¹' ball (z:X) (R z)∈𝓝 (e z z):=
     hc'.preimage_mem_nhds hmem
   exact Metric.mem_nhds_iff.mp (inter_mem ((e z).open_target.mem_nhds ht) hp)
 choose s hs hsub using hi
 let ρ:C→ℝ:=fun z=>min (r z) (s z)/2
 have hρ:∀z,0<ρ z:=fun z=>div_pos (lt_min (hr z) (hs z)) (by norm_num)
 have hsmall:∀z,closedBall (e z z) (ρ z)⊆ball (e z z) (r z)∩ball (e z z) (s z):=by
   intro z u hu
   have hd:=mem_closedBall.mp hu
   have h1:=min_le_left (r z) (s z)
   have h2:=min_le_right (r z) (s z)
   have hm:0<min (r z) (s z):=lt_min (hr z) (hs z)
   dsimp [ρ] at hd
   constructor <;> change dist u (e z z)<_ <;> linarith
 have hmap:∀z, (e z).symm '' closedBall (e z z) (ρ z)⊆closedBall (z:X) (R z):=by
   intro z u hu
   obtain ⟨v,hv,rfl⟩:=hu
   exact mem_closedBall.mpr (le_of_lt (mem_ball.mp ((hsub z ((hsmall z hv).2)).2)))
 refine ⟨ρ,hρ,fun z u hu=>⟨(hsmall z hu).1,(hsub z (hsmall z hu).2).1⟩,?_,?_⟩
 · intro z w hzw
   exact (hsep z w hzw).mono (hmap z) (hmap w)
 · intro z
   apply Set.Subset.antisymm
   · exact fun y hy=>(hzero z).subset ⟨hmap z hy.1,hy.2⟩
   · intro y hy
     have h:=Set.mem_singleton_iff.mp hy
     subst y
     exact ⟨⟨e z z,mem_closedBall_self (le_of_lt (hρ z)),(e z).left_inv (he z)⟩,z.property⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1002
