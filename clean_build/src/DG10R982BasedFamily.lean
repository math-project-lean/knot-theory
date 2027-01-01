import DG10R982JointSmooth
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
theorem actual_based_joint_parameter_family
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
 (0<r→F 0=f) ∧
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
 let IC:=modelWithCornersEuclideanHalfSpace 4
 let e:=extChartAt IC P
 dsimp only
 intro hfs hf htar hint
 obtain ⟨F,hjoint,H,hcoord,hderiv⟩:=actual_joint_smooth_parameter_family x d n hn f P U K hU hK hKU b hb hzero hbs r hfs hf htar hint
 refine ⟨F,?_,hjoint,H,hcoord,hderiv⟩
 intro hr
 have hr0:‖(0:E4)‖<r/2 := by simpa using half_pos hr
 obtain ⟨Q,_,hread,hfix⟩:=H 0 hr0
 apply ContinuousMap.ext
 intro a
 by_cases ha:a∈U
 · apply Subtype.ext
   have hh:=hread 1 a ha
   have hQ:Q (1,a)=F 0 a:=Q.map_one_left a
   rw [hQ] at hh
   change (F 0 a).val=e.symm (e (f a).val+((1:ℝ)*b a)•(0:E4)) at hh
   rw [smul_zero,add_zero,e.left_inv (hf a ha).1] at hh
   exact hh
 · have hh:=hfix 1 a (fun hk=>ha (hKU hk))
   simpa using hh
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R982
