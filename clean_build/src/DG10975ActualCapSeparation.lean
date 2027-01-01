import DG10975CompactOffDiagonal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry
/-- Uniform off-diagonal openness in the SAME actual cap metric for two
actual sphere maps. A real compact subset of the source product is kept;
this does not assume or assert transversality of the remaining zero set. -/
theorem actualCap_compact_pair_open
    (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
    (f g:C(Sphere2,ActualCapInterior x d n hn))
    (K:Set (Sphere2×Sphere2)) (hK:IsCompact K)
    (hne:∀z∈K,(f z.1).val≠(g z.2).val) :
    letI := capMetric x d n hn
    ∃δ:ℝ,0<δ ∧ ∀f' g':Sphere2→CapFilledCarrier x d n,
      (∀z∈K,dist (f' z.1) (f z.1).val<δ) →
      (∀z∈K,dist (g' z.2) (g z.2).val<δ) →
      ∀z∈K,f' z.1≠g' z.2 := by
  letI := capMetric x d n hn
  obtain ⟨δ,hδ,hopen⟩ := compact_offDiagonal_open K hK
    (fun z=> (f z.1).val) (fun z=>(g z.2).val)
    ((continuous_subtype_val.comp (f.continuous.comp continuous_fst)).continuousOn)
    ((continuous_subtype_val.comp (g.continuous.comp continuous_snd)).continuousOn) hne
  exact ⟨δ,hδ,fun f' g' hf hg => hopen (fun z=>f' z.1) (fun z=>g' z.2) hf hg⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
