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

theorem actual_translation_endpoint_smooth
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f F:C(Sphere2,ActualCapInterior x d n hn)) (P:CapFilledCarrier x d n)
 (U K:Set Sphere2) (hU:IsOpen U) (hK:IsClosed K) (hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (hb:∀a,0≤b a ∧ b a≤1)
 (hbs:ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ b)
 (r:ℝ) (v:KnotHolonomy.Dots.SharedGeometry.E4) (hv:‖v‖<r/2) :
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 (∀a∈U,(f a).val∈e.source ∧ e (f a).val∈ball (e P) (r/2)) →
 closedBall (e P) r ⊆ e.target →
 (∀a∈U,(F a).val=e.symm (e (f a).val+b a•v)) →
 (∀a,a∉K→F a=f a) →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(F a).val) := by
 letI := capFilledChartedSpace x d n hn
 letI := capFilledIsManifold x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 dsimp only
 intro hfs hf htar hread hfix
 have hsource:MapsTo (fun a=>(f a).val) U (chartAt (EuclideanHalfSpace 4) P).source := by
   intro a ha
   simpa only [extChartAt_source] using (hf a ha).1
 have hcoord:ContMDiffOn (𝓡 2) 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E4) ∞
     (fun a=>e (f a).val+b a•v) U :=
   (contMDiffOn_extChartAt.comp hfs.contMDiffOn hsource).add
     (hbs.contMDiffOn.smul contMDiffOn_const)
 have htarget:MapsTo (fun a=>e (f a).val+b a•v) U e.target := by
   intro a ha
   apply htar
   have hs:‖b a•v‖≤‖v‖ := by
     rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb a).1]
     exact mul_le_of_le_one_left (norm_nonneg _) (hb a).2
   have hq:dist (e (f a).val) (e P)<r/2 := (hf a ha).2
   have he:dist (e (f a).val+b a•v) (e (f a).val)≤‖v‖ := by
     simpa only [dist_eq_norm,add_sub_cancel_left] using hs
   exact mem_closedBall.mpr ((dist_triangle _ (e (f a).val) _).trans (by linarith))
 have hFU:ContMDiffOn (𝓡 2) IC ∞ (fun a=>(F a).val) U := by
   apply ((contMDiffOn_extChartAt_symm («I» := IC) P).comp hcoord htarget).congr
   intro a ha
   exact hread a ha
 have hFc:ContMDiffOn (𝓡 2) IC ∞ (fun a=>(F a).val) Kᶜ := by
   apply hfs.contMDiffOn.congr
   intro a ha
   exact congrArg Subtype.val (hfix a ha)
 intro a
 by_cases ha:a∈U
 · exact hFU.contMDiffAt (hU.mem_nhds ha)
 · exact hFc.contMDiffAt (hK.isOpen_compl.mem_nhds (fun hk=>ha (hKU hk)))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
