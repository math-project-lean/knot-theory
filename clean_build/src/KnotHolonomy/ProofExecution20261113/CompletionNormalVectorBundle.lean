import KnotHolonomy.ProofExecution20261113.CompletionNormalFiberBundle
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Defs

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
namespace KnotHolonomy.ProofExecution20261113.CompletionNormalVectorBundle
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientTrivialization.quotientTrivialization_isLinear
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

run_cmd do let e ← IO.getStderr; e.putStrLn "B138:BEGIN:NOT_PASS"; e.flush

def columnAssembly :
  (Fin 2 → Model 2) ≃L[ℝ] ((Model 2) →L[ℝ] (Model 2)) :=
  (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).trans
    (LinearMap.toContinuousLinearMap :
      ((Model 2) →ₗ[ℝ] (Model 2)) ≃ₗ[ℝ] ((Model 2) →L[ℝ] (Model 2)))).toContinuousLinearEquiv

theorem columnAssembly_full_value :
  columnAssembly = (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).trans
    (LinearMap.toContinuousLinearMap :
      ((Model 2) →ₗ[ℝ] (Model 2)) ≃ₗ[ℝ] ((Model 2) →L[ℝ] (Model 2)))).toContinuousLinearEquiv := rfl

theorem columnAssembly_reconstruct :
  ∀ A : (Model 2) →L[ℝ] (Model 2),
  columnAssembly (fun i => A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = A := by
  intro A
  apply ContinuousLinearMap.ext
  intro v
  change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).symm A.toLinearMap)) v = A v
  exact congrArg (fun f : (Model 2) →ₗ[ℝ] (Model 2) => f v)
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).apply_symm_apply A.toLinearMap)

run_cmd do let e ← IO.getStderr; e.putStrLn "B138:columnAssembly_reconstruct:NOT_PASS"; e.flush

def rawTransition :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (Model 2) →L[ℝ] (Model 2) :=
  fun {K} d a b p =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (CompletionNormalQuotientLocalFactory.localProjection d b p).comp (CompletionNormalQuotientLocalFactory.localLift d a p)

theorem rawTransition_full_value :
  @rawTransition = (fun (K : Representative) (d : ImmersedDisk K)
    (a b p : Completion.Surface d) =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (CompletionNormalQuotientLocalFactory.localProjection d b p).comp (CompletionNormalQuotientLocalFactory.localLift d a p)) := rfl

theorem rawTransition_apply_smoothOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ v : Model 2,
    ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2) ∞
      (fun p => rawTransition d a b p v) (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ CompletionNormalQuotientLocalFactory.localBaseSet d b) := by
  intro K d a b
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro v
  have hl : ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞
      (fun p => CompletionNormalQuotientLocalFactory.localLiftTotal d a (p, v))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ CompletionNormalQuotientLocalFactory.localBaseSet d b) :=
    (CompletionNormalQuotientLocalRegularity.localLiftTotal_smoothOn d a).comp
      (contMDiff_id.prodMk (contMDiff_const (c := v))).contMDiffOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  exact (contMDiff_snd.comp_contMDiffOn
    (CompletionNormalQuotientLocalRegularity.localProjectionTotal_smoothOn d b)).comp hl (fun _ hp => hp.2)

theorem rawTransition_smoothOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContMDiffOn (𝓡 2) 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
    (rawTransition d a b) (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ CompletionNormalQuotientLocalFactory.localBaseSet d b) := by
  intro K d a b
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  have hc : ContMDiffOn (𝓡 2) 𝓘(ℝ, Fin 2 → Model 2) ∞
      (fun p i => rawTransition d a b p ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ CompletionNormalQuotientLocalFactory.localBaseSet d b) :=
    contMDiffOn_pi_space.mpr fun i => rawTransition_apply_smoothOn d a b
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)
  exact (columnAssembly.toContinuousLinearMap.contMDiff.comp_contMDiffOn hc).congr
    (fun p _ => (columnAssembly_reconstruct (rawTransition d a b p)).symm)

run_cmd do let e ← IO.getStderr; e.putStrLn "B138:rawTransition_smoothOn:NOT_PASS"; e.flush

theorem actualCoordChange_on_overlap :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ hp : p ∈ ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).baseSet ∩ (CompletionNormalQuotientTrivialization.quotientTrivialization d b).baseSet),
    ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).coordChangeL ℝ (CompletionNormalQuotientTrivialization.quotientTrivialization d b) p).toContinuousLinearMap = rawTransition d a b p := by
  intro K d a b p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp
  apply ContinuousLinearMap.ext
  intro v
  change (CompletionNormalQuotientTrivialization.quotientTrivialization d a).coordChangeL ℝ
    (CompletionNormalQuotientTrivialization.quotientTrivialization d b) p v = rawTransition d a b p v
  rw [Bundle.Trivialization.coordChangeL_apply' (R := ℝ)
    (CompletionNormalQuotientTrivialization.quotientTrivialization d a)
    (CompletionNormalQuotientTrivialization.quotientTrivialization d b) hp]
  rw [CompletionNormalQuotientTrivialization.quotientTrivialization_inverse_fun d a]
  change (CompletionNormalQuotientTrivialization.quotientTrivialization d b
    (CompletionNormalQuotientTopology.normalQuotientMap d
      (CompletionNormalQuotientLocalFactory.localLiftTotal d a (p, v)))).2 = _
  exact congrArg Prod.snd (CompletionNormalQuotientTrivialization.quotientTrivialization_quotient_square d b
    (CompletionNormalQuotientLocalFactory.localLiftTotal d a (p, v))
      (by simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet,
        CompletionNormalQuotientLocalFactory.localLiftTotal] using hp.2))

theorem actualCoordChange_outside_overlap :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ hp : p ∉ ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).baseSet ∩ (CompletionNormalQuotientTrivialization.quotientTrivialization d b).baseSet),
    ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).coordChangeL ℝ (CompletionNormalQuotientTrivialization.quotientTrivialization d b) p).toContinuousLinearMap = ContinuousLinearMap.id ℝ (Model 2) := by
  intro K d a b p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp
  apply ContinuousLinearMap.ext
  intro v
  simp [Bundle.Trivialization.coordChangeL, hp]

theorem actualCoordChange_full_formula :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (fun p : Completion.Surface d => ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).coordChangeL ℝ (CompletionNormalQuotientTrivialization.quotientTrivialization d b) p).toContinuousLinearMap) =
    (fun p : Completion.Surface d =>
      if p ∈ (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ CompletionNormalQuotientLocalFactory.localBaseSet d b) then rawTransition d a b p
      else ContinuousLinearMap.id ℝ (Model 2)) := by
  intro K d a b
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  funext p
  by_cases hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ CompletionNormalQuotientLocalFactory.localBaseSet d b
  · rw [if_pos hp]
    apply actualCoordChange_on_overlap
    simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hp
  · rw [if_neg hp]
    apply actualCoordChange_outside_overlap
    simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hp

theorem actualCoordChange_smoothOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContMDiffOn (𝓡 2) 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
    (fun p : Completion.Surface d => ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).coordChangeL ℝ (CompletionNormalQuotientTrivialization.quotientTrivialization d b) p).toContinuousLinearMap)
    ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).baseSet ∩ (CompletionNormalQuotientTrivialization.quotientTrivialization d b).baseSet) := by
  intro K d a b
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  rw [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet d a,
    CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet d b]
  exact (rawTransition_smoothOn d a b).congr (fun p hp =>
    actualCoordChange_on_overlap d a b p (by
      simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hp))

run_cmd do let e ← IO.getStderr; e.putStrLn "B138:actualCoordChange_smoothOn:NOT_PASS"; e.flush

instance normalVectorBundle :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  VectorBundle ℝ (Model 2) (CompletionNormalQuotientTransport.CompletedNormalFiber d) :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  ({
    trivialization_linear' := by
      intro e he
      obtain ⟨a,rfl⟩ := (show e ∈ Set.range
        (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
          MemTrivializationAtlas.out (e := e))
      exact CompletionNormalQuotientTrivialization.quotientTrivialization_isLinear d a
    continuousOn_coordChange' := by
      intro e e' he he'
      obtain ⟨a,rfl⟩ := (show e ∈ Set.range
        (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
          MemTrivializationAtlas.out (e := e))
      obtain ⟨b,rfl⟩ := (show e' ∈ Set.range
        (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
          MemTrivializationAtlas.out (e := e'))
      exact (actualCoordChange_smoothOn d a b).continuousOn
  } : VectorBundle ℝ (Model 2)
    (CompletionNormalQuotientTransport.CompletedNormalFiber d))

run_cmd do let e ← IO.getStderr; e.putStrLn "B138:normalVectorBundle:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionNormalVectorBundle
attribute [local instance] Classical.propDecidable
attribute [local instance] KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTrivialization.quotientTrivialization_isLinear
attribute [local instance] KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalRegularity.ambientFiberBundle
