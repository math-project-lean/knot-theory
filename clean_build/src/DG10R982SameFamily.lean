import DG10R982ActualPoint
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
def ActualJointPointControl
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (q:Sphere2) : Prop :=
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 ∃P:CapFilledCarrier x d n,∃r:ℝ,0<r ∧
 ∃F:E4→C(Sphere2,ActualCapInterior x d n hn),
 ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) IC ∞ (fun z:E4×Sphere2=>(F z.1 z.2).val)
   (ball (0:E4) r ×ˢ univ) ∧
 ∀v,‖v‖<r→
  (∃Q:f.Homotopy (F v),IsCompact (range Q)) ∧
  (extChartAt IC P (F v q).val=extChartAt IC P (f q).val+v) ∧
  (∀z:E4,HasFDerivAt (fun w:E4=>extChartAt IC P (F w q).val-z)
     (ContinuousLinearMap.id ℝ E4) v)
open DG08961 MP01Port MP01Physical
theorem actual_original_family_joint_controls
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) :
 ∃g:Fin (p+1)→Fin 2→C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 (∀j i,smoothPhysicalClass x d p (g j i)=actualAdjacentMembrane x d p j i) ∧
 ∀j i q,ActualJointPointControl x d (p+1) (Nat.zero_lt_succ p) (g j i) q := by
 classical
 obtain ⟨g,hg,hclass,_⟩ := actual_original_family_covered x d p w hw h
 exact ⟨g,hclass,fun j i q=>actual_smooth_point_supported_parameter x d (p+1) (Nat.zero_lt_succ p) (g j i) q (hg j i)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R982
