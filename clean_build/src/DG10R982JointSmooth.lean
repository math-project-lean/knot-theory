import DG10R980ActualParameter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R982
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01

open DG10R979 DG10975
open KnotHolonomy.Dots.SharedGeometry
open DG10R980
theorem actual_joint_smooth_parameter_family
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (P:CapFilledCarrier x d n)
 (U K:Set Sphere2) (hU:IsOpen U) (hK:IsClosed K) (hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (hb:∀a,0≤b a ∧ b a≤1) (hzero:∀a,a∉K→b a=0)
 (hbs:ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ b)
 (r:ℝ) :
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 (∀a∈U,(f a).val∈e.source ∧ e (f a).val∈ball (e P) (r/2)) →
 closedBall (e P) r ⊆ e.target →
 (∀z∈closedBall (e P) r,e.symm z∉actualBoundary x d n hn) →
 ∃F:E4→C(Sphere2,ActualCapInterior x d n hn),
 ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) IC ∞ (fun z:E4×Sphere2=>(F z.1 z.2).val)
   (ball (0:E4) (r/2) ×ˢ univ) ∧
 (∀v,‖v‖<r/2→∃Q:f.Homotopy (F v),IsCompact (range Q) ∧
   (∀t:I,∀a∈U,(Q (t,a)).val=e.symm (e (f a).val+(t.val*b a)•v)) ∧
   (∀t:I,∀a,a∉K→Q (t,a)=f a)) ∧
 (∀v,‖v‖<r/2→∀a∈U,e (F v a).val=e (f a).val+b a•v) ∧
 ∀v,‖v‖<r/2→∀a∈U,
  HasFDerivAt (fun w:E4=>e (F w a).val) (b a • ContinuousLinearMap.id ℝ E4) v ∧
  (b a≠0→Function.Surjective (fderiv ℝ (fun w:E4=>e (F w a).val) v)) := by
 classical
 letI := capFilledChartedSpace x d n hn
 letI := capFilledIsManifold x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 dsimp only
 intro hfs hf htar hint
 obtain ⟨F,H,hcoord,hderiv⟩:=actual_local_parameter_family x d n hn f P U K hU hK hKU b hb hzero r hf htar hint
 refine ⟨F,?_,H,hcoord,hderiv⟩
 let V:Set (E4×Sphere2):=ball (0:E4) (r/2) ×ˢ U
 have hvnorm (z:E4×Sphere2) (hz:z∈V):‖z.1‖<r/2 := by
   simpa only [mem_ball,dist_zero_right] using hz.1
 have hsource:MapsTo (fun z:E4×Sphere2=>(f z.2).val) V (chartAt (EuclideanHalfSpace 4) P).source := by
   intro z hz
   simpa only [extChartAt_source] using (hf z.2 hz.2).1
 have hc:ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) 𝓘(ℝ,E4) ∞
     (fun z:E4×Sphere2=>e (f z.2).val+b z.2•z.1) V :=
   (contMDiffOn_extChartAt.comp (hfs.comp contMDiff_snd).contMDiffOn hsource).add
    ((hbs.comp contMDiff_snd).contMDiffOn.smul contMDiff_fst.contMDiffOn)
 have ht:MapsTo (fun z:E4×Sphere2=>e (f z.2).val+b z.2•z.1) V e.target := by
   intro z hz
   apply htar
   have hs:‖b z.2•z.1‖≤‖z.1‖ := by
     rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb z.2).1]
     exact mul_le_of_le_one_left (norm_nonneg _) (hb z.2).2
   have hq:dist (e (f z.2).val) (e P)<r/2 := (hf z.2 hz.2).2
   have he:dist (e (f z.2).val+b z.2•z.1) (e (f z.2).val)≤‖z.1‖ := by
     simpa only [dist_eq_norm,add_sub_cancel_left] using hs
   exact mem_closedBall.mpr ((dist_triangle _ (e (f z.2).val) _).trans (by linarith [hvnorm z hz]))
 have hFV:ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) IC ∞ (fun z:E4×Sphere2=>(F z.1 z.2).val) V := by
   apply ((contMDiffOn_extChartAt_symm («I» := IC) P).comp hc ht).congr
   intro z hz
   obtain ⟨Q,_,hread,_⟩:=H z.1 (hvnorm z hz)
   have hh:=hread 1 z.2 hz.2
   have hQ:Q (1,z.2)=F z.1 z.2 := Q.map_one_left z.2
   rw [hQ] at hh
   change (F z.1 z.2).val=e.symm (e (f z.2).val+((1:ℝ)*b z.2)•z.1) at hh
   simpa only [e,Function.comp_apply,one_mul] using hh
 have hFC:ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) IC ∞ (fun z:E4×Sphere2=>(F z.1 z.2).val)
     (ball (0:E4) (r/2) ×ˢ Kᶜ) := by
   apply (hfs.comp contMDiff_snd).contMDiffOn.congr
   intro z hz
   have hv:‖z.1‖<r/2 := by simpa only [mem_ball,dist_zero_right] using hz.1
   obtain ⟨Q,_,_,hfix⟩:=H z.1 hv
   exact congrArg Subtype.val (by simpa using hfix 1 z.2 hz.2)
 intro z hz
 by_cases ha:z.2∈U
 · exact (hFV.contMDiffAt ((isOpen_ball.prod hU).mem_nhds ⟨hz.1,ha⟩)).contMDiffWithinAt
 · exact (hFC.contMDiffAt ((isOpen_ball.prod hK.isOpen_compl).mem_nhds
     ⟨hz.1,fun hk=>ha (hKU hk)⟩)).contMDiffWithinAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R982
