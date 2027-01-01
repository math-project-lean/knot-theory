import DG10R992ActualGlobalFinite
import DG10R992Execute
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

variable (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
variable [Fact (0<n)]
local instance pairChart : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
 capFilledChartedSpace x d n (Fact.out : 0<n)

omit [Fact (0<n)] in
theorem terminal_state_actual_finite
 {f0 g:C(Sphere2,ActualCapInterior x d n hn)} {N:ℕ}
 (D:Schedule x d n hn f0 g N) (s:State x d n hn D N)
 (hcover:∀z:Sphere2×Sphere2,z∉D.Sep→∃i:Fin N,z∈(D.e i).source ∧ D.e i z∈D.C i) :
 {z:Sphere2×Sphere2 | (s.f z.1).val=(g z.2).val}.Finite := by
 apply actual_full_chartwise_collision_finite x d n hn s.f g s.smooth D.hg
 intro z hz
 have hsep:z∉D.Sep:=fun h=>s.sep z h hz
 obtain ⟨i,he,hC⟩:=hcover z hsep
 have hread:(D.e i).symm (D.e i z)=z:=(D.e i).left_inv he
 obtain ⟨Q,hqf,hqg,hdet⟩:=s.regular i i.isLt (D.e i z) hC (by simpa only [hread] using hz)
 refine ⟨D.e i,he,D.hα i,D.hβ i,Q,?_,?_,hdet⟩
 · simpa only [hread,extChartAt_source] using hqf
 · simpa only [hread,extChartAt_source] using hqg

theorem actual_pair_finite_perturbation
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (hf:ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val))
 (hg:ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val)) :
 ∃F:C(Sphere2,ActualCapInterior x d n hn),
 ContMDiff (𝓡 2) IC ∞ (fun a=>(F a).val) ∧ Nonempty (f.Homotopy F) ∧
 {z:Sphere2×Sphere2 | (F z.1).val=(g z.2).val}.Finite := by
 obtain ⟨N,D,⟨s⟩,hcover⟩:=actual_finite_edit_induction x d n hn f g hf hg
 exact ⟨s.f,s.smooth,s.homotopy,terminal_state_actual_finite x d n hn D s hcover⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
