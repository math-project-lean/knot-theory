import DG10R979Cylinder
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01

theorem actualSphere_small_translation
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (P:CapFilledCarrier x d n)
 (U K:Set Sphere2) (hU:IsOpen U) (hK:IsClosed K) (hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (hb:∀a,0≤b a ∧ b a≤1) (hzero:∀a,a∉K→b a=0)
 (r:ℝ) (hr:0<r) :
 letI := capMetric x d n hn
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 (∀a∈U,(f a).val∈e.source ∧ e (f a).val∈ball (e P) (r/2)) →
 closedBall (e P) r ⊆ e.target →
 (∀z∈closedBall (e P) r,e.symm z∉actualBoundary x d n hn) →
 ∀ε:ℝ,0<ε→∃η:ℝ,0<η ∧ η≤r/2 ∧
 ∀v:KnotHolonomy.Dots.SharedGeometry.E4,‖v‖<η→
 ∃F:C(Sphere2,ActualCapInterior x d n hn),∃Q:f.Homotopy F,
   IsCompact (range Q) ∧
   (∀t:I,∀a∈U,(Q (t,a)).val=e.symm (e (f a).val+(t.val*b a)•v)) ∧
   (∀t:I,∀a,a∉K→Q (t,a)=f a) ∧
   ∀t:I,∀a,dist (Q (t,a)).val (f a).val<ε := by
 letI := capMetric x d n hn
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 dsimp only
 intro hf htar hint ε hε
 have huc:UniformContinuousOn e.symm (closedBall (e P) r) :=
   (isCompact_closedBall (e P) r).uniformContinuousOn_of_continuous
     ((continuousOn_extChartAt_symm («I» := IC) P).mono htar)
 obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
 refine ⟨min η (r/2),lt_min hη (half_pos hr),min_le_right _ _,?_⟩
 intro v hv
 have hvr:‖v‖<r/2:=hv.trans_le (min_le_right _ _)
 obtain ⟨F,Q,hcomp,hread,hfix⟩ := actualSphere_translation_cylinder x d n hn f P U K hU hK hKU b hb hzero r v hvr hf htar hint
 refine ⟨F,Q,hcomp,hread,hfix,?_⟩
 intro t a
 by_cases ha:a∈U
 · let q:=e (f a).val
   let z:=q+(t.val*b a)•v
   have hc:0≤t.val*b a ∧ t.val*b a≤1 :=
     ⟨mul_nonneg t.property.1 (hb a).1,
       (mul_le_mul_of_nonneg_right t.property.2 (hb a).1).trans (by simpa using (hb a).2)⟩
   have hn:‖(t.val*b a)•v‖≤‖v‖ := by
     rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.1]
     exact mul_le_of_le_one_left (norm_nonneg _) hc.2
   have hzq:dist z q≤‖v‖ := by simpa only [z,dist_eq_norm,add_sub_cancel_left] using hn
   have hq:dist q (e P)<r/2 := (hf a ha).2
   have hqb:q∈closedBall (e P) r := mem_closedBall.mpr (by linarith)
   have hzb:z∈closedBall (e P) r := mem_closedBall.mpr
     ((dist_triangle z q (e P)).trans (by linarith))
   have ht:=hclose z hzb q hqb (hzq.trans_lt (hv.trans_le (min_le_left _ _)))
   rw [hread t a ha]
   change dist (e.symm z) (f a).val<ε
   change dist (e.symm z) (e.symm (e (f a).val))<ε at ht
   rw [e.left_inv (hf a ha).1] at ht
   exact ht
 · rw [hfix t a (fun hk=>ha (hKU hk))]
   simpa using hε
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
