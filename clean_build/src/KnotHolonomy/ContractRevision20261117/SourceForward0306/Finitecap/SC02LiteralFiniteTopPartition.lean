import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02ExactCompactTopDegree
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)

/-- The finite charts are obtained from the actual form support, not passed
as a SOURCE datum; the smooth weights sum to one on this complete support. -/
theorem actualCompactTop_has_finiteChartPartition
    (a : actualCompactNativeTopForms x d n hn) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ∃ (t : Finset M) (w : SmoothPartitionOfUnity t I4 M (actualTopFormSupport x d n hn a.val)),
       w.IsSubordinate (fun i : t => (chartAt E4 i.val).source) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  letI := capInterior_t2Space x d n hn
  letI := capInterior_secondCountable x d n hn
  letI := ChartedSpace.locallyCompactSpace E4 M
  let K := actualTopFormSupport x d n hn a.val
  have hK : IsCompact K := a.property
  have hclosed : IsClosed K := isClosed_closure
  have hcov : K ⊆ ⋃ a : M, (chartAt E4 a).source :=
    fun p _ => mem_iUnion.mpr ⟨p,mem_chart_source E4 p⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover _ (fun a : M => (chartAt E4 a).open_source) hcov
  refine ⟨t,?_⟩
  apply SmoothPartitionOfUnity.exists_isSubordinate I4 hclosed
    (fun i : t => (chartAt E4 i.val).source) (fun i => (chartAt E4 i.val).open_source)
  intro p hp
  obtain ⟨q,hq⟩ := mem_iUnion.mp (ht hp)
  obtain ⟨hq,hp⟩ := mem_iUnion.mp hq
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,hp⟩

#print axioms actualCompactTop_has_finiteChartPartition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
