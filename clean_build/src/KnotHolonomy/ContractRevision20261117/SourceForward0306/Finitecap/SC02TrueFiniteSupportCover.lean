import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02ActualCalibratedInteriorTransfers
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

/-- A finite native chart partition over a specified set of actual points.
The centers are arbitrary points in the original chart generating family. -/
structure FiniteChartTracePartition {X : Type*} [TopologicalSpace X]
    (chart : X → OpenPartialHomeomorph X E4) (K : Set X) (ι : Type*) where
  center : ι → X
  weights : ι → X → ℝ
  continuous (i : ι) : Continuous (weights i)
  sumsToOne (p : X) (hp : p ∈ K) : ∑ᶠ i, weights i p = 1
  subordinate (i : ι) : tsupport (weights i) ⊆ (chart (center i)).source

abbrev NativeTracePartition (K : Set M) (ι : Type*) :=
  FiniteChartTracePartition (sc02Chart x d n hn) K ι

theorem exists_nativeTracePartition (K : Set M) (hK : IsCompact K) (hCl : IsClosed K) :
    ∃ t : Finset M, Nonempty (NativeTracePartition x d n hn K t) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  letI := capInterior_t2Space x d n hn
  letI := capInterior_secondCountable x d n hn
  letI := ChartedSpace.locallyCompactSpace E4 M
  have hcov : K ⊆ ⋃ a : M, (chartAt E4 a).source :=
    fun p _ => mem_iUnion.mpr ⟨p,mem_chart_source E4 p⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover _ (fun a : M => (chartAt E4 a).open_source) hcov
  have hcov' : K ⊆ ⋃ i : t, (chartAt E4 i.val).source := by
    intro p hp
    obtain ⟨q,hq⟩ := mem_iUnion.mp (ht hp)
    obtain ⟨hq,hp⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,hp⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate I4 hCl
    (fun i : t => (chartAt E4 i.val).source) (fun i => (chartAt E4 i.val).open_source) hcov'
  exact ⟨t,⟨⟨Subtype.val,fun i => w i,fun i => (w i).contMDiff.continuous,
    fun p hp => w.sum_eq_one hp,hw⟩⟩⟩

#print axioms exists_nativeTracePartition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
