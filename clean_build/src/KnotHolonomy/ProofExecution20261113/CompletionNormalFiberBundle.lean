import KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTrivialization
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Data.Set.Restrict
import Mathlib.Topology.Algebra.Module.Equiv

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.CompletionNormalFiberBundle

run_cmd do let e ← IO.getStderr; e.putStrLn "B135:BEGIN:NOT_PASS"; e.flush

theorem normalTotalMk_chart_formula :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (CompletionNormalQuotientTrivialization.quotientTrivialization d p) ∘ (Bundle.TotalSpace.mk p : CompletionNormalQuotientTransport.CompletedNormalFiber d p → CompletionNormalQuotientTopology.NormalTotal d) =
    (Prod.mk p : Model 2 → Completion.Surface d × Model 2) ∘
      (CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
        (CompletionNormalQuotientLocalFactory.localBaseSet_self d p) : CompletionNormalQuotientTransport.CompletedNormalFiber d p → Model 2) := by
  intro K d p
  funext q
  exact CompletionNormalQuotientTrivialization.quotientTrivialization_fiber d p p
    (CompletionNormalQuotientLocalFactory.localBaseSet_self d p) q

theorem normalTotalMk_isInducing :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  IsInducing (Bundle.TotalSpace.mk p : CompletionNormalQuotientTransport.CompletedNormalFiber d p → CompletionNormalQuotientTopology.NormalTotal d) := by
  intro K d p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  let e := CompletionNormalQuotientTrivialization.quotientTrivialization d p
  let hp := CompletionNormalQuotientLocalFactory.localBaseSet_self d p
  let i := (Bundle.TotalSpace.mk p :
    CompletionNormalQuotientTransport.CompletedNormalFiber d p →
    CompletionNormalQuotientTopology.NormalTotal d)
  have he : ∀ q, i q ∈ e.source := by
    intro q
    rw [e.source_eq]
    change p ∈ e.baseSet
    rw [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet d p]
    exact hp
  have hc : IsInducing (e ∘ i) := by
    rw [normalTotalMk_chart_formula d p]
    exact (isInducing_prodMkRight p).comp
      (CompletionNormalQuotientLocalFactory.localFiberEquiv d p p hp).toHomeomorph.isInducing
  have hr : IsInducing (e.source.domRestrict e ∘ e.source.codRestrict i he) := by
    rw [domRestrict_comp_codRestrict he]
    exact hc
  have hi : Continuous (e.source.codRestrict i he) :=
    (CompletionNormalQuotientTopology.normalTotalMk_continuous d p).codRestrict he
  have hg : Continuous (e.source.domRestrict e) :=
    continuousOn_iff_continuous_domRestrict.mp e.continuousOn
  exact Topology.IsInducing.of_codRestrict he
    (Topology.IsInducing.of_comp hi hg hr)

run_cmd do let e ← IO.getStderr; e.putStrLn "B135:INDUCING:NOT_PASS"; e.flush

instance normalFiberBundle :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  FiberBundle (Model 2) (CompletionNormalQuotientTransport.CompletedNormalFiber d) :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ({
    totalSpaceMk_isInducing' := normalTotalMk_isInducing d
    trivializationAtlas' := Set.range (CompletionNormalQuotientTrivialization.quotientTrivialization d)
    trivializationAt' := CompletionNormalQuotientTrivialization.quotientTrivialization d
    mem_baseSet_trivializationAt' := fun p => by
      simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using
        (CompletionNormalQuotientLocalFactory.localBaseSet_self d p)
    trivialization_mem_atlas' := fun p => ⟨p,rfl⟩
  } : FiberBundle (Model 2) (CompletionNormalQuotientTransport.CompletedNormalFiber d))

run_cmd do let e ← IO.getStderr; e.putStrLn "B135:RECORD:NOT_PASS"; e.flush

theorem normalFiberBundle_full_value :
  @normalFiberBundle = (fun (K : Representative) (d : ImmersedDisk K) =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ({
    totalSpaceMk_isInducing' := normalTotalMk_isInducing d
    trivializationAtlas' := Set.range (CompletionNormalQuotientTrivialization.quotientTrivialization d)
    trivializationAt' := CompletionNormalQuotientTrivialization.quotientTrivialization d
    mem_baseSet_trivializationAt' := fun p => by
      simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using
        (CompletionNormalQuotientLocalFactory.localBaseSet_self d p)
    trivialization_mem_atlas' := fun p => ⟨p,rfl⟩
  } : FiberBundle (Model 2) (CompletionNormalQuotientTransport.CompletedNormalFiber d))) := by
  rfl

theorem normalTrivializationAt_full_value :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := normalFiberBundle d;
  (fun p : Completion.Surface d =>
    FiberBundle.trivializationAt (Model 2) (CompletionNormalQuotientTransport.CompletedNormalFiber d) p) =
    CompletionNormalQuotientTrivialization.quotientTrivialization d := by
  intro K d
  rfl

theorem normalTrivializationAtlas_full_value :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := normalFiberBundle d;
  FiberBundle.trivializationAtlas (Model 2) (CompletionNormalQuotientTransport.CompletedNormalFiber d) =
    Set.range (CompletionNormalQuotientTrivialization.quotientTrivialization d) := by
  intro K d
  rfl

instance quotientTrivialization_memAtlas :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := normalFiberBundle d;
  MemTrivializationAtlas (CompletionNormalQuotientTrivialization.quotientTrivialization d a) :=
  fun {K} d a =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := normalFiberBundle d;
  ⟨⟨a,rfl⟩⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B135:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionNormalFiberBundle
