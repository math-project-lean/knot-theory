import DG10R992Advance
import DG10R992ActualData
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
local instance executeChart : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
 capFilledChartedSpace x d n (Fact.out : 0<n)

theorem execute_schedule
 {f0 g:C(Sphere2,ActualCapInterior x d n hn)} {N:ℕ}
 (D:Schedule x d n hn f0 g N) : Nonempty (State x d n hn D N) := by
 have build:∀k:ℕ,k≤N→Nonempty (State x d n hn D k) := by
   intro k
   induction k with
   | zero => intro _; exact ⟨initialState x d n hn D⟩
   | succ k ih =>
     intro hk
     obtain ⟨s⟩:=ih (by omega)
     exact advance_state x d n hn D s (by omega)
 exact build N le_rfl

theorem actual_finite_edit_induction
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (hf:ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val))
 (hg:ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val)) :
 ∃N:ℕ,∃D:Schedule x d n hn f g N,Nonempty (State x d n hn D N) ∧
 ∀z:Sphere2×Sphere2,z∉D.Sep→∃i:Fin N,z∈(D.e i).source ∧ D.e i z∈D.C i := by
 obtain ⟨N,D,hcover⟩:=actual_schedule_data x d n hn f g hf hg
 exact ⟨N,D,execute_schedule x d n hn D,hcover⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
