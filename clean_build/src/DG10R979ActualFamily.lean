import DG10R979FiniteCover
import DG08OriginalSmoothFamily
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

def ActualRobustCover
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) : Prop :=
 letI := capMetric x d n hn
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 ∃r h:Sphere2→ℝ, ∃T:Finset Sphere2, ∃δ:ℝ,
  0<δ ∧ (∀p,0<r p ∧ 0<h p) ∧
  univ ⊆ ⋃p∈T, ball p (h p) ∧
  ∀p∈T,
   closedBall (extChartAt IC (f p).val (f p).val) (r p) ⊆ (extChartAt IC (f p).val).target ∧
   (∀z∈closedBall (extChartAt IC (f p).val (f p).val) (r p),
      (extChartAt IC (f p).val).symm z ∉ actualBoundary x d n hn) ∧
   ∀a∈ball p (4*h p),∀z:CapFilledCarrier x d n,dist z (f a).val<δ →
     z∈(extChartAt IC (f p).val).source ∧
     extChartAt IC (f p).val z ∈ ball (extChartAt IC (f p).val (f p).val) (r p/2)

open DG08961 MP01Port MP01Physical
theorem actual_original_family_covered
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) :
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 ∃g:Fin (p+1)→Fin 2→C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 (∀j i,ContMDiff (𝓡 2) (modelWithCornersEuclideanHalfSpace 4) ∞ (fun z=>(g j i z).val)) ∧
 (∀j i,smoothPhysicalClass x d p (g j i)=actualAdjacentMembrane x d p j i) ∧
 ∀j i,ActualRobustCover x d (p+1) (Nat.zero_lt_succ p) (g j i) := by
 classical
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 choose g Q hg hcomp hfix hclass using (fun j i=>DG08.actual.originalSmooth x d p w hw h j i)
 exact ⟨g,hg,hclass,fun j i=>actualSphere_finite_robust_cover x d (p+1) (Nat.zero_lt_succ p) (g j i)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
