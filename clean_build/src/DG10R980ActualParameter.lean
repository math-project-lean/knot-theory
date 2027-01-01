import DG10R980FiniteBumps
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R980
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01

open DG10R979 DG10975
open KnotHolonomy.Dots.SharedGeometry
theorem actual_local_parameter_family
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (P:CapFilledCarrier x d n)
 (U K:Set Sphere2) (hU:IsOpen U) (hK:IsClosed K) (hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (hb:∀a,0≤b a ∧ b a≤1) (hzero:∀a,a∉K→b a=0)
 (r:ℝ) :
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 (∀a∈U,(f a).val∈e.source ∧ e (f a).val∈ball (e P) (r/2)) →
 closedBall (e P) r ⊆ e.target →
 (∀z∈closedBall (e P) r,e.symm z∉actualBoundary x d n hn) →
 ∃F:E4→C(Sphere2,ActualCapInterior x d n hn),
 (∀v,‖v‖<r/2→∃Q:f.Homotopy (F v),IsCompact (range Q) ∧
   (∀t:I,∀a∈U,(Q (t,a)).val=e.symm (e (f a).val+(t.val*b a)•v)) ∧
   (∀t:I,∀a,a∉K→Q (t,a)=f a)) ∧
 (∀v,‖v‖<r/2→∀a∈U,e (F v a).val=e (f a).val+b a•v) ∧
 ∀v,‖v‖<r/2→∀a∈U,
  HasFDerivAt (fun w:E4=>e (F w a).val) (b a • ContinuousLinearMap.id ℝ E4) v ∧
  (b a≠0→Function.Surjective (fderiv ℝ (fun w:E4=>e (F w a).val) v)) := by
 classical
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 dsimp only
 intro hf htar hint
 have all:∀v:E4,∃F:C(Sphere2,ActualCapInterior x d n hn),
   ‖v‖<r/2→∃Q:f.Homotopy F,IsCompact (range Q) ∧
    (∀t:I,∀a∈U,(Q (t,a)).val=e.symm (e (f a).val+(t.val*b a)•v)) ∧
    (∀t:I,∀a,a∉K→Q (t,a)=f a) := by
   intro v
   by_cases hv:‖v‖<r/2
   · obtain ⟨F,Q,H⟩:=actualSphere_translation_cylinder x d n hn f P U K hU hK hKU b hb hzero r v hv hf htar hint
     exact ⟨F,fun _=>⟨Q,H⟩⟩
   · exact ⟨f,fun h=>False.elim (hv h)⟩
 choose F H using all
 have coord:∀v,‖v‖<r/2→∀a∈U,e (F v a).val=e (f a).val+b a•v := by
   intro v hv a ha
   obtain ⟨Q,_,hrd,_⟩:=H v hv
   have hr:(F v a).val=e.symm (e (f a).val+b a•v) := by simpa using hrd 1 a ha
   have hs:‖b a•v‖≤‖v‖ := by
     rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb a).1]
     exact mul_le_of_le_one_left (norm_nonneg _) (hb a).2
   have hq:dist (e (f a).val) (e P)<r/2 := (hf a ha).2
   have he:dist (e (f a).val+b a•v) (e (f a).val)≤‖v‖ := by
     simpa only [dist_eq_norm,add_sub_cancel_left] using hs
   have hz:e (f a).val+b a•v∈e.target:=htar (mem_closedBall.mpr
     ((dist_triangle _ (e (f a).val) _).trans (by linarith)))
   rw [hr,e.right_inv hz]
 refine ⟨F,H,coord,?_⟩
 intro v hv a ha
 have hd:HasFDerivAt (fun w:E4=>e (F w a).val) (b a • ContinuousLinearMap.id ℝ E4) v := by
   apply (((hasFDerivAt_id v).const_smul (b a)).const_add (e (f a).val)).congr_of_eventuallyEq
   filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with w hw
   exact coord w hw a ha
 refine ⟨hd,?_⟩
 intro hne
 rw [hd.fderiv]
 intro z
 refine ⟨(b a)⁻¹ • z,?_⟩
 simp [smul_smul,hne]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R980
