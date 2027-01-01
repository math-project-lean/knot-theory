import DG11R1009CenteredBall
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1009
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10C993 DG10R992
open DG11R996
/-- Continuity of the literal physical normal on the SAME preassigned
closed coordinate ball; no continuity of an off-chart default is assumed. -/
theorem actual_normal_continuous_closedBall
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (e:OpenPartialHomeomorph (Sphere2×Sphere2) E4) (Q:CapFilledCarrier x d n)
 (c:E4) (r:ℝ) :
 letI := capFilledChartedSpace x d n hn
 closedBall c r⊆e.target →
 (∀u∈closedBall c r,(f (e.symm u).1).val∈(extChartAt IC Q).source ∧
  (g (e.symm u).2).val∈(extChartAt IC Q).source) →
 ContinuousOn (fun y=>extChartAt IC Q (g (e.symm y).2).val-
   extChartAt IC Q (f (e.symm y).1).val) (closedBall c r) := by
 letI := capFilledChartedSpace x d n hn
 letI := capFilledIsManifold x d n hn
 intro ht hb
 have he:ContinuousOn e.symm (closedBall c r):=e.symm.continuousOn.mono ht
 have hf:ContinuousOn (fun y=>(f (e.symm y).1).val) (closedBall c r):=
   (continuous_subtype_val.comp f.continuous).comp_continuousOn he.fst
 have hg:ContinuousOn (fun y=>(g (e.symm y).2).val) (closedBall c r):=
   (continuous_subtype_val.comp g.continuous).comp_continuousOn he.snd
 have hQ:ContinuousOn (extChartAt IC Q) (extChartAt IC Q).source:=by
   simpa only [extChartAt_source] using
     (contMDiffOn_extChartAt («I»:=IC) (n:=∞) (x:=Q)).continuousOn
 exact (hQ.comp hg (fun u hu=>(hb u hu).2)).sub
   (hQ.comp hf (fun u hu=>(hb u hu).1))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1009
