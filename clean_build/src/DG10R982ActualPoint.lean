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
open DG10R980
open KnotHolonomy.Dots.SharedGeometry
theorem actual_smooth_point_supported_parameter
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (q:Sphere2) :
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 ∃P:CapFilledCarrier x d n,∃r:ℝ,0<r ∧
 ∃F:E4→C(Sphere2,ActualCapInterior x d n hn),
 ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) IC ∞ (fun z:E4×Sphere2=>(F z.1 z.2).val)
   (ball (0:E4) r ×ˢ univ) ∧
 ∀v,‖v‖<r→
  (∃Q:f.Homotopy (F v),IsCompact (range Q)) ∧
  (extChartAt IC P (F v q).val=extChartAt IC P (f q).val+v) ∧
  (∀z:E4,HasFDerivAt (fun w:E4=>extChartAt IC P (F w q).val-z)
     (ContinuousLinearMap.id ℝ E4) v) := by
 classical
 letI := capMetric x d n hn
 letI := capFilledChartedSpace x d n hn
 dsimp only
 intro hfs
 obtain ⟨r,h,T,δ,b,hδ,hpos,hone,hbs,hbr,hzero,hKU,hrob,_⟩ := actualSphere_chart_compatible_bumps x d n hn f
 obtain ⟨p,hpq⟩ := hone q
 have hq:q∈ball p.val (4*h p.val) := by
   by_contra hq
   have hk:q∉closedBall p.val (3*h p.val):=fun hk=>hq (hKU p hk)
   have h0:=hzero p q hk
   rw [hpq] at h0
   exact one_ne_zero h0
 have hf:∀a∈ball p.val (4*h p.val),
    (f a).val∈(extChartAt (modelWithCornersEuclideanHalfSpace 4) (f p).val).source ∧
    extChartAt (modelWithCornersEuclideanHalfSpace 4) (f p).val (f a).val∈
      ball (extChartAt (modelWithCornersEuclideanHalfSpace 4) (f p).val (f p).val) (r p/2) := by
   intro a ha
   exact (hrob p).2.2 a ha (f a).val (by simpa using hδ)
 obtain ⟨F,hjoint,H,hcoord,hderiv⟩ := actual_joint_smooth_parameter_family x d n hn f (f p).val
   (ball p.val (4*h p.val)) (closedBall p.val (3*h p.val)) isOpen_ball isClosed_closedBall
   (hKU p) (b p) (hbr p) (hzero p) (hbs p) (r p) hfs hf (hrob p).1 (hrob p).2.1
 refine ⟨(f p).val,r p/2,half_pos (hpos p).1,F,hjoint,?_⟩
 intro v hv
 obtain ⟨Q,hcomp,_,_⟩:=H v hv
 refine ⟨⟨Q,hcomp⟩,?_,?_⟩
 · simpa only [hpq,one_smul] using hcoord v hv q hq
 · intro z
   simpa only [hpq,one_smul] using (hderiv v hv q hq).1.sub_const z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R982
