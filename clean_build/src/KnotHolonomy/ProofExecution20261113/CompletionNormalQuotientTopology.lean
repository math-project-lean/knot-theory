import KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTransport
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Draft only: the fixed coinduced topology and actual immersion-chart input.
The unfinished chart proof intentionally fails. No local bundle atlas is asserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTransport
namespace KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTopology

run_cmd do let e ← IO.getStderr; e.putStrLn "B127:BEGIN:NOT_PASS"; e.flush

def normalBaseMap : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ContMDiffMap (𝓡 2) (𝓡 4) (Completion.Surface d) (Completion.Ambient d) ∞ :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ⟨Completion.surfaceMap d, G.surfaceEmbedding.contMDiff⟩

abbrev AmbientFiber : ∀ {K : Representative} (d : ImmersedDisk K),
    Completion.Surface d → Type :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    (normalBaseMap d : Completion.Surface d → Completion.Ambient d) *ᵖ (TangentSpace (𝓡 4))

abbrev AmbientTotal : ∀ {K : Representative} (d : ImmersedDisk K), Type :=
  fun {K} d => Bundle.TotalSpace (Model 4) (AmbientFiber d)

abbrev NormalTotal : ∀ {K : Representative} (d : ImmersedDisk K), Type :=
  fun {K} d => Bundle.TotalSpace (Model 2) (CompletedNormalFiber d)

def normalQuotientMap : ∀ {K : Representative} (d : ImmersedDisk K),
    AmbientTotal d → NormalTotal d :=
  fun {K} d v =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ⟨v.proj, (completedTangentImage d v.proj).mkQ v.snd⟩

instance normalTotalTopology {K : Representative} (d : ImmersedDisk K) :
    TopologicalSpace (NormalTotal d) :=
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  TopologicalSpace.coinduced (normalQuotientMap d) inferInstance

theorem normalTotalTopology_full_value :
    @normalTotalTopology = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      TopologicalSpace.coinduced (normalQuotientMap d)
        (inferInstance : TopologicalSpace (AmbientTotal d))) := rfl

theorem normalQuotientMap_surjective {K : Representative} (d : ImmersedDisk K) :
    Function.Surjective (normalQuotientMap d) := by
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  rintro ⟨p, v⟩
  obtain ⟨w, rfl⟩ := (completedTangentImage d p).mkQ_surjective v
  exact ⟨⟨p, w⟩, rfl⟩

theorem normalQuotientMap_isQuotientMap {K : Representative} (d : ImmersedDisk K) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    IsQuotientMap (normalQuotientMap d) := by
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact ⟨⟨rfl⟩, normalQuotientMap_surjective d⟩

theorem normalQuotientMap_continuous {K : Representative} (d : ImmersedDisk K) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    Continuous (normalQuotientMap d) := continuous_coinduced_rng

theorem normalTotal_proj_continuous {K : Representative} (d : ImmersedDisk K) :
    Continuous (Bundle.TotalSpace.proj : NormalTotal d → Completion.Surface d) := by
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  apply continuous_coinduced_dom.mpr
  exact FiberBundle.continuous_proj (Model 4) (AmbientFiber d)

theorem normalTotalMk_continuous {K : Representative} (d : ImmersedDisk K)
    (p : Completion.Surface d) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    Continuous (Bundle.TotalSpace.mk p : CompletedNormalFiber d p → NormalTotal d) := by
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  apply (completedTangentImage d p).isQuotientMap_mkQ.continuous_iff.mpr
  exact (normalQuotientMap_continuous d).comp
    (FiberBundle.continuous_totalSpaceMk (Model 4) (AmbientFiber d) p)

theorem fixedRankTwoImmersionChart {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    IsImmersionAtOfComplement (Model 2) (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) a := by
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let h := (G.surfaceEmbedding.isImmersion).isImmersionAt a
  let h0 := h.isImmersionAtOfComplement_complement
  let E := h0.equiv
  letI : FiniteDimensional ℝ (Model 2 × h.complement) := E.symm.toLinearEquiv.finiteDimensional
  letI : FiniteDimensional ℝ h.complement :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ (Model 2) h.complement)
      (LinearMap.inr_injective)
  have hdim := E.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hdim
  have h2 : Module.finrank ℝ (Model 2) = 2 := by
    simpa [Model] using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have h4 : Module.finrank ℝ (Model 4) = 4 := by
    simpa [Model] using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  rw [h2, h4] at hdim
  have hF : Module.finrank ℝ h.complement = Module.finrank ℝ (Model 2) := by
    rw [h2]
    omega
  let c : h.complement ≃L[ℝ] Model 2 := ContinuousLinearEquiv.ofFinrankEq hF
  exact (IsImmersionAtOfComplement.congr_F c).mp h0

run_cmd do let e ← IO.getStderr; e.putStrLn "B127:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTopology
