import DG10975OriginalSphereBumps
import DG10975ActualCapSeparation
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry DG09965
theorem restored_actual_sphere_bump (m:ℕ) (K U:Fin m→Set Sphere2)
    (hK:∀j,IsClosed (K j)) (hU:∀j,IsOpen (U j)) (hKU:∀j,K j⊆U j)
    (q:Sphere2) (hq:q∈⋃ j,K j) :
    ∃b:Fin m→Sphere2→ℝ, (∀j,ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (b j)) ∧
    ∀w:Coord 4,∃v:Fin m→Coord 4, parameterLinear (fun j=>b j q) v=w := by
  obtain ⟨b,s,_,_,_,h⟩ := originalSphere_finite_bumps m K U hK hU hKU
  exact ⟨b,s,h q hq⟩
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
theorem restored_actual_pair_separation
    (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
    (f g:C(Sphere2,ActualCapInterior x d n hn)) (K:Set (Sphere2×Sphere2))
    (hK:IsCompact K) (hne:∀z∈K,(f z.1).val≠(g z.2).val) :
    letI := capMetric x d n hn
    ∃δ:ℝ,0<δ ∧ ∀h:Sphere2→CapFilledCarrier x d n,
      (∀z∈K,dist (h z.1) (f z.1).val<δ) → ∀z∈K,h z.1≠(g z.2).val := by
  letI := capMetric x d n hn
  obtain ⟨δ,hδ,H⟩ := actualCap_compact_pair_open x d n hn f g K hK hne
  exact ⟨δ,hδ,fun h hh => H h (fun p=>(g p).val) hh (fun _ _ => by simpa using hδ)⟩
#print axioms restored_actual_sphere_bump
#print axioms restored_actual_pair_separation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
