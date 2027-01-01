import KnotHolonomy.FullContracts20261013.Completion
import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.Paracompact

/-!
Topological neighborhood selection on the SAME completed immersed-disk pair.
The ambient Hausdorff, second-countability and manifold charts, and closedness
of the actual embedded surface, are fields of the GIVEN Completion.Geometry.

The neighborhoods below are open sets. No tubular retraction, normal reduction,
normal connection, cutoff, metric, or reference connection is constructed here.
In particular, the selected smaller set is not asserted to equal an existing
Raw.normalReduction.neighborhood, and no existing Raw value is modified.

The last theorem only specializes this topological result to an actual family
of adapted charts that covers the actual surface. Supplying a compatible global
family in the GIVEN-G/E joint construction remains a separate geometric task.
This is an unqualified source draft; native execution is reserved for the root.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Topology
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

namespace KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood

variable {K : Representative} {d : ImmersedDisk K}

/-- Local compactness comes from the original finite-dimensional ambient charts. -/
theorem ambient_locallyCompact (G : Completion.Geometry d) :
    LocallyCompactSpace (Completion.Ambient d) := by
  letI := G.ambientCharts
  exact ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient d)

/-- The same ambient is sigma compact; no compactness of the completed surface
or of its cylindrical ends is asserted. -/
theorem ambient_sigmaCompact (G : Completion.Geometry d) :
    SigmaCompactSpace (Completion.Ambient d) := by
  letI := G.ambientSecondCountable
  letI := ambient_locallyCompact G
  infer_instance

/-- Paracompactness on the original topological quotient. -/
theorem ambient_paracompact (G : Completion.Geometry d) :
    ParacompactSpace (Completion.Ambient d) := by
  letI := G.ambientT2
  letI := ambient_locallyCompact G
  letI := ambient_sigmaCompact G
  infer_instance

/-- Normality follows from the original ambient topology, with no new field
or desired geometric output added to Completion.Geometry. -/
theorem ambient_normal (G : Completion.Geometry d) :
    NormalSpace (Completion.Ambient d) := by
  letI := G.ambientT2
  letI := ambient_paracompact G
  infer_instance

/-- The completed surface map is the original embedding with its original
closed image. No compact-source argument is used for the infinite completion. -/
theorem surfaceMap_isClosedEmbedding (G : Completion.Geometry d) :
    IsClosedEmbedding (Completion.surfaceMap d) := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  exact ⟨G.surfaceEmbedding.isEmbedding, G.surfaceClosed⟩

/-- A smaller open neighborhood whose closure lies in the supplied actual open
neighborhood. The conclusion is only about the same original surface and sets. -/
theorem exists_open_surface_neighborhood_closure_subset
    (G : Completion.Geometry d)
    (U : TopologicalSpace.Opens (Completion.Ambient d))
    (hU : range (Completion.surfaceMap d) ⊆ (U : Set (Completion.Ambient d))) :
    ∃ R : TopologicalSpace.Opens (Completion.Ambient d),
      range (Completion.surfaceMap d) ⊆ (R : Set (Completion.Ambient d)) ∧
      closure (R : Set (Completion.Ambient d)) ⊆ (U : Set (Completion.Ambient d)) := by
  letI := ambient_normal G
  obtain ⟨R, hRo, hSR, hRU⟩ :=
    normal_exists_closure_subset G.surfaceClosed U.isOpen hU
  exact ⟨⟨R, hRo⟩, hSR, hRU⟩

/-- Two nested open neighborhoods are available on the same ambient topology.
They do not yet carry tubular, radial, bundle, or connection data. -/
theorem exists_nested_open_surface_neighborhoods
    (G : Completion.Geometry d)
    (U : TopologicalSpace.Opens (Completion.Ambient d))
    (hU : range (Completion.surfaceMap d) ⊆ (U : Set (Completion.Ambient d))) :
    ∃ R₀ R₁ : TopologicalSpace.Opens (Completion.Ambient d),
      range (Completion.surfaceMap d) ⊆ (R₀ : Set (Completion.Ambient d)) ∧
      closure (R₀ : Set (Completion.Ambient d)) ⊆ (R₁ : Set (Completion.Ambient d)) ∧
      closure (R₁ : Set (Completion.Ambient d)) ⊆ (U : Set (Completion.Ambient d)) := by
  obtain ⟨R₁, hS₁, h₁U⟩ :=
    exists_open_surface_neighborhood_closure_subset G U hU
  obtain ⟨R₀, hS₀, h₀₁⟩ :=
    exists_open_surface_neighborhood_closure_subset G R₁ hS₁
  exact ⟨R₀, R₁, hS₀, h₀₁, h₁U⟩

/-- For a supplied actual adapted-chart family covering the surface, an open
neighborhood has closure in its ACTUAL target union. This does not construct the
family, its metric/connection compatibility, or an existing reduction's support. -/
theorem exists_open_surface_neighborhood_closure_subset_chart_union
    (G : Completion.Geometry d)
    (C : Completion.Surface d → ASDGeometry.AdaptedNormalChart G)
    (hC : ∀ p : Completion.Surface d,
      Completion.surfaceMap d p ∈ (C p).chart.target) :
    ∃ R : TopologicalSpace.Opens (Completion.Ambient d),
      range (Completion.surfaceMap d) ⊆ (R : Set (Completion.Ambient d)) ∧
      closure (R : Set (Completion.Ambient d)) ⊆
        ⋃ p : Completion.Surface d, (C p).chart.target := by
  let U : TopologicalSpace.Opens (Completion.Ambient d) :=
    ⟨⋃ p : Completion.Surface d, (C p).chart.target,
      isOpen_iUnion (fun p => (C p).chart.open_target)⟩
  have hU : range (Completion.surfaceMap d) ⊆ (U : Set (Completion.Ambient d)) := by
    rintro _ ⟨p, rfl⟩
    exact mem_iUnion_of_mem p (hC p)
  exact exists_open_surface_neighborhood_closure_subset G U hU

end KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
