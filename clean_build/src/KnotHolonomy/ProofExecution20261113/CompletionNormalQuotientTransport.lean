import KnotHolonomy.ProofExecution20261113.CompletionGeometryAssembly
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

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
namespace KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTransport

def compactTangentImage :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
  Submodule ℝ (TangentSpace (𝓡∂ 4) (globalProperTransform d p)) :=
  fun {K} d p =>
  LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap

def completedTangentImage :
  ∀ {K : Representative} (d : ImmersedDisk K) (s : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  Submodule ℝ (TangentSpace (𝓡 4) (Completion.surfaceMap d s)) :=
  fun {K} d s =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  LinearMap.range (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) s).toLinearMap

abbrev CompactNormalFiber :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
  Type :=
  fun {K} d p =>
  (TangentSpace (𝓡∂ 4) (globalProperTransform d p)) ⧸ compactTangentImage d p

abbrev CompletedNormalFiber :
  ∀ {K : Representative} (d : ImmersedDisk K) (s : Completion.Surface d),
  Type :=
  fun {K} d s =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (TangentSpace (𝓡 4) (Completion.surfaceMap d s)) ⧸ completedTangentImage d s

def coreAmbientDerivative :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (TangentSpace (𝓡∂ 4) (globalProperTransform d p)) →L[ℝ] (TangentSpace (𝓡 4) (Completion.surfaceMap d (Completion.surfaceCore d p))) :=
  fun {K} d p =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (globalProperTransform d p)

theorem coreAmbientDerivative_bijective :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
  Function.Bijective (coreAmbientDerivative d p) := by
  intro K d p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hi : Function.Injective (coreAmbientDerivative d p) := by
    exact G.ambientCore_immersion.mfderiv_injective (by simp) (globalProperTransform d p)
  have hd : Module.finrank ℝ (TangentSpace (𝓡∂ 4) (globalProperTransform d p)) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (Completion.surfaceMap d (Completion.surfaceCore d p))) := by
    rfl
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def coreAmbientLinearEquiv :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (TangentSpace (𝓡∂ 4) (globalProperTransform d p)) ≃ₗ[ℝ] (TangentSpace (𝓡 4) (Completion.surfaceMap d (Completion.surfaceCore d p))) :=
  fun {K} d p =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  LinearEquiv.ofBijective (coreAmbientDerivative d p).toLinearMap
    (coreAmbientDerivative_bijective d p)

theorem coreRangeMap :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (compactTangentImage d p).map
    ((coreAmbientLinearEquiv d p) : (TangentSpace (𝓡∂ 4) (globalProperTransform d p)) →ₗ[ℝ] (TangentSpace (𝓡 4) (Completion.surfaceMap d (Completion.surfaceCore d p)))) =
    completedTangentImage d (Completion.surfaceCore d p) := by
  intro K d p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let B := mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
  have hi : Function.Injective B := by
    exact G.surfaceCore_immersion.mfderiv_injective (by simp) p
  have hd : Module.finrank ℝ (TangentSpace (𝓡∂ 2) p) =
      Module.finrank ℝ (TangentSpace (𝓡 2) (Completion.surfaceCore d p)) := by rfl
  have hb : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  have hs : (Completion.surfaceMap d) ∘ (Completion.surfaceCore d) =
      (Completion.ambientCore d) ∘ (globalProperTransform d) := by
    funext x
    exact Completion.surfaceMap_core d x
  have h1 := mfderiv_comp p ((G.surfaceEmbedding.contMDiff (Completion.surfaceCore d p)).mdifferentiableAt (by simp)) ((G.surfaceCore_smooth p).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp p ((G.ambientCore_smooth (globalProperTransform d p)).mdifferentiableAt (by simp)) (((globalProperTransform_isSmoothEmbedding d).contMDiff p).mdifferentiableAt (by simp))
  rw [hs] at h1
  have hsq := h2.symm.trans h1
  ext y
  constructor
  · intro hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases hx with ⟨w, rfl⟩
    change ∃ z, (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) (Completion.surfaceCore d p)) z = _
    refine ⟨B w, ?_⟩
    exact (congrArg (fun f => f w) hsq).symm
  · intro hy
    rcases hy with ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hb z
    apply Submodule.mem_map.mpr
    refine ⟨_, ⟨w, rfl⟩, ?_⟩
    exact congrArg (fun f => f w) hsq

def coreNormalTransport :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
  CompactNormalFiber d p ≃L[ℝ]
    CompletedNormalFiber d (Completion.surfaceCore d p) :=
  fun {K} d p =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI : IsClosed (compactTangentImage d p : Set (TangentSpace (𝓡∂ 4) (globalProperTransform d p))) :=
    (compactTangentImage d p).closed_of_finiteDimensional;
  letI : IsClosed (completedTangentImage d (Completion.surfaceCore d p) : Set (TangentSpace (𝓡 4) (Completion.surfaceMap d (Completion.surfaceCore d p)))) :=
    (completedTangentImage d (Completion.surfaceCore d p)).closed_of_finiteDimensional;
  (Submodule.Quotient.equiv (compactTangentImage d p) (completedTangentImage d (Completion.surfaceCore d p))
    (coreAmbientLinearEquiv d p) (coreRangeMap d p)).toContinuousLinearEquiv

theorem coreNormalTransport_full_value :
  @coreNormalTransport = (fun (K : Representative) (d : ImmersedDisk K) (p : PuncturedSource d) =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI : IsClosed (compactTangentImage d p : Set (TangentSpace (𝓡∂ 4) (globalProperTransform d p))) :=
    (compactTangentImage d p).closed_of_finiteDimensional;
  letI : IsClosed (completedTangentImage d (Completion.surfaceCore d p) : Set (TangentSpace (𝓡 4) (Completion.surfaceMap d (Completion.surfaceCore d p)))) :=
    (completedTangentImage d (Completion.surfaceCore d p)).closed_of_finiteDimensional;
  (Submodule.Quotient.equiv (compactTangentImage d p) (completedTangentImage d (Completion.surfaceCore d p))
    (coreAmbientLinearEquiv d p) (coreRangeMap d p)).toContinuousLinearEquiv) := by
  rfl

theorem coreNormalTransport_mkQ :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
    coreNormalTransport d p ((compactTangentImage d p).mkQ v) =
      (completedTangentImage d (Completion.surfaceCore d p)).mkQ (coreAmbientDerivative d p v) := by
  intros
  rfl

theorem coreNormalTransport_mkQ_function :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (coreNormalTransport d p).toLinearEquiv.toLinearMap.comp (compactTangentImage d p).mkQ =
    (completedTangentImage d (Completion.surfaceCore d p)).mkQ.comp (coreAmbientDerivative d p).toLinearMap := by
  intro K d p
  ext v
  exact coreNormalTransport_mkQ d p v

end KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTransport
