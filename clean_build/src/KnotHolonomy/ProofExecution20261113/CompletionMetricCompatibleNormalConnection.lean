import KnotHolonomy.ProofExecution20261113.CompletionRelativeNormalConnection
import KnotHolonomy.ProofExecution20261113.CompletionRelativeNormalMetric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/- B157 whole-interface candidate. No elaboration, strict audit, or qualification claimed.
   The scalar SO(2)/aN readout bridge remains open. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.CompletionMetricCompatibleNormalConnection
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

run_cmd do let e ← IO.getStderr; e.putStrLn "B157:BEGIN:NOT_PASS"; e.flush

def normalFlat :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
∀ s : Completion.Surface d, Q s →L[ℝ] Q s →L[ℝ] ℝ :=
  fun {K} d => CompletionRelativeNormalMetric.relativeInnerCLM d

theorem normalFlat_full_value :
  @normalFlat = (fun (K : Representative) (d : ImmersedDisk K) =>
    CompletionRelativeNormalMetric.relativeInnerCLM d) := rfl

theorem normalFlat_bijective :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
∀ s : Completion.Surface d, Function.Bijective (normalFlat d s) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
      Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  have hi : Function.Injective (normalFlat d s) := by
    intro u v huv
    have hv := (normalFlat d s).map_sub u v
    rw [huv, sub_self] at hv
    have hzero : u - v = 0 := by
      by_contra hn
      have hp := CompletionRelativeNormalMetric.relativeInner_positive d s (u - v) hn
      have hz := congrArg (fun f : Q s →L[ℝ] ℝ => f (u - v)) hv
      simp only [ContinuousLinearMap.zero_apply] at hz
      rw [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply] at hz
      linarith
    exact sub_eq_zero.mp hzero
  refine ⟨hi, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi
  calc
    Module.finrank ℝ (Q s) = Module.finrank ℝ (Module.Dual ℝ (Q s)) :=
      (Subspace.dual_finrank_eq).symm
    _ = Module.finrank ℝ (Q s →L[ℝ] ℝ) :=
      (LinearMap.toContinuousLinearMap : (Q s →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Q s →L[ℝ] ℝ)).finrank_eq

def normalFlatEquiv :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
∀ s : Completion.Surface d, Q s ≃L[ℝ] (Q s →L[ℝ] ℝ) :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  fun s =>
    letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
      Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
      (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
    (LinearEquiv.ofBijective (normalFlat d s).toLinearMap
      (normalFlat_bijective d s)).toContinuousLinearEquiv

def normalSharp :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
∀ s : Completion.Surface d, (Q s →L[ℝ] ℝ) →L[ℝ] Q s :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  fun s => (normalFlatEquiv d s).symm.toContinuousLinearMap



theorem normalFlatEquiv_full_value :
  @normalFlatEquiv = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun s =>
      letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
        (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
      (LinearEquiv.ofBijective (normalFlat d s).toLinearMap
        (normalFlat_bijective d s)).toContinuousLinearEquiv) := rfl

theorem normalSharp_full_value :
  @normalSharp = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun s => (normalFlatEquiv d s).symm.toContinuousLinearMap) := rfl
theorem normalSharp_left_inverse :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
∀ (s : Completion.Surface d) (v : Q s), normalSharp d s (normalFlat d s v) = v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro s v
  simpa [normalSharp, normalFlatEquiv] using (normalFlatEquiv d s).symm_apply_apply v

theorem normalSharp_right_inverse :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
∀ (s : Completion.Surface d) (l : Q s →L[ℝ] ℝ), normalFlat d s (normalSharp d s l) = l := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro s l
  change (normalFlat d s) ((LinearEquiv.ofBijective (normalFlat d s).toLinearMap
    (normalFlat_bijective d s)).symm l) = l
  exact (LinearEquiv.ofBijective (normalFlat d s).toLinearMap
    (normalFlat_bijective d s)).apply_symm_apply l

def metricDerivativeAux :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
(∀ s : Completion.Surface d, Q s) → (∀ s : Completion.Surface d, Q s) →
∀ s : Completion.Surface d, TangentSpace (𝓡 2) s →L[ℝ] ℝ :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  fun sigma tau s =>
    mvfderiv (𝓡 2) (fun z => normalFlat d z (sigma z) (tau z)) s -
      (normalFlat d s (tau s)).comp
        (CompletionRelativeNormalConnection.relativeNormalConnection d sigma s) -
      (normalFlat d s (sigma s)).comp
        (CompletionRelativeNormalConnection.relativeNormalConnection d tau s)

theorem metricDerivativeAux_full_value :
  @metricDerivativeAux = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun sigma tau s =>
      mvfderiv (𝓡 2) (fun z => normalFlat d z (sigma z) (tau z)) s -
      (normalFlat d s (tau s)).comp
        (CompletionRelativeNormalConnection.relativeNormalConnection d sigma s) -
      (normalFlat d s (sigma s)).comp
        (CompletionRelativeNormalConnection.relativeNormalConnection d tau s)) := rfl
private theorem normalFlat_pair_mdifferentiableAt :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (s : Completion.Surface d) (sigma tau : ∀ z : Completion.Surface d, Q z),
  MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) s →
  MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (tau z)) s →
  MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ)
    (fun z => normalFlat d z (sigma z) (tau z)) s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro s sigma tau hs ht
  have hm := (CompletionRelativeNormalMetric.relativeInnerCLM_smooth d).mdifferentiableAt (x := s) (by simp)
  have happ := hm.clm_bundle_apply₂ hs ht
  simp only [mdifferentiableAt_totalSpace] at happ
  exact happ.2

theorem metricDerivativeAux_tensorial_left :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ s : Completion.Surface d, ∀ (tau : ∀ z : Completion.Surface d, Q z),
  MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (tau z)) s →
  TensorialAt (𝓡 2) (Model 2) (metricDerivativeAux d · tau s) s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro s tau htau
  constructor
  · intro f sigma hf hsigma
    ext X
    simp [metricDerivativeAux, normalFlat, smul_eq_mul, mvfderiv_fun_mul hf
      (normalFlat_pair_mdifferentiableAt d s sigma tau hsigma htau),
      (CompletionRelativeNormalConnection.relativeNormalConnection d).isCovariantDerivativeOn.leibniz
        hsigma hf, CompletionRelativeNormalMetric.relativeInnerCLM_apply,
      CompletionRelativeNormalMetric.relativeInner_symmetric,
      CompletionRelativeNormalMetric.relativeInner_smul_left,
      CompletionRelativeNormalMetric.relativeInner_add_left]
    have heq : (fun z => CompletionRelativeNormalMetric.relativeInner d z (tau z) (f z • sigma z)) =
        (fun z => f z * CompletionRelativeNormalMetric.relativeInner d z (tau z) (sigma z)) := by
      funext z
      rw [CompletionRelativeNormalMetric.relativeInner_symmetric,
        CompletionRelativeNormalMetric.relativeInner_smul_left,
        CompletionRelativeNormalMetric.relativeInner_symmetric]
    rw [heq, mvfderiv_fun_mul hf (by simpa [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply] using
      normalFlat_pair_mdifferentiableAt d s tau sigma htau hsigma)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · intro sigma sigma' hsigma hsigma'
    ext X
    simp [metricDerivativeAux, normalFlat, mvfderiv_fun_add
      (normalFlat_pair_mdifferentiableAt d s sigma tau hsigma htau)
      (normalFlat_pair_mdifferentiableAt d s sigma' tau hsigma' htau),
      (CompletionRelativeNormalConnection.relativeNormalConnection d).isCovariantDerivativeOn.add
        hsigma hsigma', CompletionRelativeNormalMetric.relativeInnerCLM_apply,
      CompletionRelativeNormalMetric.relativeInner_symmetric,
      CompletionRelativeNormalMetric.relativeInner_add_left]
    have heq : (fun z => CompletionRelativeNormalMetric.relativeInner d z (tau z) (sigma z + sigma' z)) =
        (fun z => CompletionRelativeNormalMetric.relativeInner d z (tau z) (sigma z) +
          CompletionRelativeNormalMetric.relativeInner d z (tau z) (sigma' z)) := by
      funext z
      rw [CompletionRelativeNormalMetric.relativeInner_symmetric d z (tau z) (sigma z + sigma' z),
        CompletionRelativeNormalMetric.relativeInner_add_left,
        CompletionRelativeNormalMetric.relativeInner_symmetric d z (sigma z) (tau z),
        CompletionRelativeNormalMetric.relativeInner_symmetric d z (sigma' z) (tau z)]
    rw [heq, mvfderiv_fun_add
      (by simpa [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply] using normalFlat_pair_mdifferentiableAt d s tau sigma htau hsigma)
      (by simpa [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply] using normalFlat_pair_mdifferentiableAt d s tau sigma' htau hsigma')]
    simp only [ContinuousLinearMap.add_apply]
    abel

theorem metricDerivativeAux_tensorial_right :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ s : Completion.Surface d, ∀ (sigma : ∀ z : Completion.Surface d, Q z),
  MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) s →
  TensorialAt (𝓡 2) (Model 2) (metricDerivativeAux d sigma · s) s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro s sigma hsigma
  constructor
  · intro f tau hf htau
    ext X
    simp [metricDerivativeAux, normalFlat, smul_eq_mul, mvfderiv_fun_mul hf
      (normalFlat_pair_mdifferentiableAt d s sigma tau hsigma htau),
      (CompletionRelativeNormalConnection.relativeNormalConnection d).isCovariantDerivativeOn.leibniz
        htau hf, CompletionRelativeNormalMetric.relativeInnerCLM_apply,
      CompletionRelativeNormalMetric.relativeInner_symmetric,
      CompletionRelativeNormalMetric.relativeInner_smul_left,
      CompletionRelativeNormalMetric.relativeInner_add_left]
    have heq : (fun z => CompletionRelativeNormalMetric.relativeInner d z (sigma z) (f z • tau z)) =
        (fun z => f z * CompletionRelativeNormalMetric.relativeInner d z (sigma z) (tau z)) := by
      funext z
      rw [CompletionRelativeNormalMetric.relativeInner_symmetric,
        CompletionRelativeNormalMetric.relativeInner_smul_left,
        CompletionRelativeNormalMetric.relativeInner_symmetric]
    rw [heq, mvfderiv_fun_mul hf (by simpa [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply] using
      normalFlat_pair_mdifferentiableAt d s sigma tau hsigma htau)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · intro tau tau' htau htau'
    ext X
    simp [metricDerivativeAux, normalFlat, mvfderiv_fun_add
      (normalFlat_pair_mdifferentiableAt d s sigma tau hsigma htau)
      (normalFlat_pair_mdifferentiableAt d s sigma tau' hsigma htau'),
      (CompletionRelativeNormalConnection.relativeNormalConnection d).isCovariantDerivativeOn.add
        htau htau', CompletionRelativeNormalMetric.relativeInnerCLM_apply,
      CompletionRelativeNormalMetric.relativeInner_symmetric,
      CompletionRelativeNormalMetric.relativeInner_add_left]
    have heq : (fun z => CompletionRelativeNormalMetric.relativeInner d z (sigma z) (tau z + tau' z)) =
        (fun z => CompletionRelativeNormalMetric.relativeInner d z (sigma z) (tau z) +
          CompletionRelativeNormalMetric.relativeInner d z (sigma z) (tau' z)) := by
      funext z
      rw [CompletionRelativeNormalMetric.relativeInner_symmetric d z (sigma z) (tau z + tau' z),
        CompletionRelativeNormalMetric.relativeInner_add_left,
        CompletionRelativeNormalMetric.relativeInner_symmetric d z (tau z) (sigma z),
        CompletionRelativeNormalMetric.relativeInner_symmetric d z (tau' z) (sigma z)]
    rw [heq, mvfderiv_fun_add
      (by simpa [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply] using normalFlat_pair_mdifferentiableAt d s sigma tau hsigma htau)
      (by simpa [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply] using normalFlat_pair_mdifferentiableAt d s sigma tau' hsigma htau')]
    simp only [ContinuousLinearMap.add_apply]
    abel

def metricDerivative :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ s : Completion.Surface d, Q s →L[ℝ] Q s →L[ℝ] (TangentSpace (𝓡 2) s →L[ℝ] ℝ) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro s
  exact TensorialAt.mkHom₂ (metricDerivativeAux d · · s) s
    (metricDerivativeAux_tensorial_left d s) (metricDerivativeAux_tensorial_right d s)

theorem metricDerivative_apply :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (s : Completion.Surface d) (sigma tau : ∀ z : Completion.Surface d, Q z),
  MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) s →
  MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (tau z)) s →
  ∀ X : TangentSpace (𝓡 2) s,
    metricDerivative d s (sigma s) (tau s) X =
      mvfderiv (𝓡 2) (fun z => normalFlat d z (sigma z) (tau z)) s X -
      normalFlat d s (CompletionRelativeNormalConnection.relativeNormalConnection d sigma s X) (tau s) -
      normalFlat d s (sigma s) (CompletionRelativeNormalConnection.relativeNormalConnection d tau s X) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro s sigma tau hs ht X
  simp only [metricDerivative, id_eq]
  rw [TensorialAt.mkHom₂_apply _ _ hs ht]
  simp only [metricDerivativeAux, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply]
  rw [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    CompletionRelativeNormalMetric.relativeInner_symmetric]
  rfl

theorem metricDerivative_symmetric :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (s : Completion.Surface d) (u v : Q s) (X : TangentSpace (𝓡 2) s),
  metricDerivative d s u v X = metricDerivative d s v u X := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro s u v X
  let sigma := FiberBundle.extend (Model 2) u
  let tau := FiberBundle.extend (Model 2) v
  have hs := FiberBundle.mdifferentiableAt_extend (𝓡 2) (Model 2) u
  have ht := FiberBundle.mdifferentiableAt_extend (𝓡 2) (Model 2) v
  have huv := metricDerivative_apply d s sigma tau hs ht X
  have hvu := metricDerivative_apply d s tau sigma ht hs X
  have hfun : (fun z => normalFlat d z (sigma z) (tau z)) =
      (fun z => normalFlat d z (tau z) (sigma z)) := by
    funext z
    simp only [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply]
    exact CompletionRelativeNormalMetric.relativeInner_symmetric d z _ _
  rw [hfun] at huv
  simp only [sigma, tau, FiberBundle.extend_apply_self] at huv hvu
  simp only [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    CompletionRelativeNormalMetric.relativeInner_symmetric] at huv hvu
  linarith

private theorem normalCorrection_bilinear :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ s : Completion.Surface d,
letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
  Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
IsBilinearMap ℝ (fun v X => (1/2:ℝ) • normalSharp d s
  (({
      toFun := fun w : Q s => metricDerivative d s v w X
      map_add' := by intros; simp only [map_add, add_apply]
      map_smul' := by intros; simp only [map_smul, smul_apply, RingHom.id_apply]
    } : Q s →ₗ[ℝ] ℝ).toContinuousLinearMap)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s
  letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  constructor
  · intro u v X
    simp only [← smul_add, ← map_add]
    congr 1
    apply congrArg (normalSharp d s)
    ext w
    change metricDerivative d s (u + v) w X =
      metricDerivative d s u w X + metricDerivative d s v w X
    simp
  · intro r u X
    simp only [smul_comm r (1/2:ℝ), ← smul_smul, ← map_smul]
    congr 1
    ext w
    change (1/2:ℝ) * metricDerivative d s (r • u) w X =
      (1/2:ℝ) * (r * metricDerivative d s u w X)
    simp only [map_smul, smul_apply, RingHom.id_apply, smul_eq_mul]
  · intro u X Y
    simp only [← smul_add, ← map_add]
    congr 1
    apply congrArg (normalSharp d s)
    ext w
    change metricDerivative d s u w (X + Y) =
      metricDerivative d s u w X + metricDerivative d s u w Y
    simp
  · intro r u X
    simp only [smul_comm r (1/2:ℝ), ← smul_smul, ← map_smul]
    congr 1
    ext w
    change (1/2:ℝ) * metricDerivative d s u w (r • X) =
      (1/2:ℝ) * (r * metricDerivative d s u w X)
    simp only [map_smul, smul_apply, RingHom.id_apply, smul_eq_mul]

def normalCorrection :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ s : Completion.Surface d, Q s →L[ℝ] TangentSpace (𝓡 2) s →L[ℝ] Q s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s
  letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  exact (normalCorrection_bilinear d s).toContinuousBilinearMap

theorem normalCorrection_apply :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (s : Completion.Surface d) (v : Q s) (X : TangentSpace (𝓡 2) s),
letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
  Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
  normalCorrection d s v X = (fun v X => (1/2:ℝ) • normalSharp d s
  (({
      toFun := fun w : Q s => metricDerivative d s v w X
      map_add' := by intros; simp only [map_add, add_apply]
      map_smul' := by intros; simp only [map_smul, smul_apply, RingHom.id_apply]
    } : Q s →ₗ[ℝ] ℝ).toContinuousLinearMap)) v X := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s v X
  letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  rfl

theorem normalCorrection_metric_pairing :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (s : Completion.Surface d) (u v : Q s) (X : TangentSpace (𝓡 2) s),
  normalFlat d s (normalCorrection d s u X) v = (1/2:ℝ) * metricDerivative d s u v X := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s u v X
  rw [normalCorrection_apply]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    normalSharp_right_inverse] <;> rfl

def metricNormalConnection :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
CovariantDerivative (𝓡 2) (Model 2) Q :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  (CompletionRelativeNormalConnection.relativeNormalConnection d).addOneForm (normalCorrection d)

theorem metricNormalConnection_compatible :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (s : Completion.Surface d) (sigma tau : ∀ z : Completion.Surface d, Q z),
  MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) s →
  MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (tau z)) s →
  ∀ X : TangentSpace (𝓡 2) s,
    mvfderiv (𝓡 2) (fun z => normalFlat d z (sigma z) (tau z)) s X =
      normalFlat d s (metricNormalConnection d sigma s X) (tau s) +
      normalFlat d s (sigma s) (metricNormalConnection d tau s X) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s sigma tau hs ht X
  have hd := metricDerivative_apply d s sigma tau hs ht X
  have hc1 := normalCorrection_metric_pairing d s (sigma s) (tau s) X
  have hc2 := normalCorrection_metric_pairing d s (tau s) (sigma s) X
  have hsym := metricDerivative_symmetric d s (sigma s) (tau s) X
  simp only [metricNormalConnection, CovariantDerivative.addOneForm,
    ContinuousLinearMap.add_apply, map_add, ContinuousLinearMap.add_apply]
  rw [show normalFlat d s (sigma s) (normalCorrection d s (tau s) X) =
      normalFlat d s (normalCorrection d s (tau s) X) (sigma s) by
        simp only [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply,
          CompletionRelativeNormalMetric.relativeInner_symmetric]]
  rw [hc1, hc2, ← hsym]
  linarith

theorem metricDerivative_full_value :
  @metricDerivative = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
    letI := CompletionNormalFiberBundle.normalFiberBundle d
    letI := CompletionNormalVectorBundle.normalVectorBundle d
    letI := CompletionRelativeNormalConnection.normalSmoothBundle d
    fun s => TensorialAt.mkHom₂ (metricDerivativeAux d · · s) s
      (metricDerivativeAux_tensorial_left d s) (metricDerivativeAux_tensorial_right d s)) := rfl

theorem normalCorrection_full_value :
  @normalCorrection = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
    letI := CompletionNormalFiberBundle.normalFiberBundle d
    letI := CompletionNormalVectorBundle.normalVectorBundle d
    fun s =>
      letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
        (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
      (normalCorrection_bilinear d s).toContinuousBilinearMap) := rfl

theorem metricNormalConnection_full_value :
  @metricNormalConnection = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
    letI := CompletionNormalFiberBundle.normalFiberBundle d
    letI := CompletionNormalVectorBundle.normalVectorBundle d
    (CompletionRelativeNormalConnection.relativeNormalConnection d).addOneForm
      (normalCorrection d)) := rfl

private theorem metricNormalConnection_end_of_zero :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (side : Bool) (p : Circle × Completion.PositiveTime),
  normalCorrection d (CompletionNativeEndNormalMetric.endSurface d side p) = 0 →
  ∀ sigma : ∀ z : Completion.Surface d, Q z,
    metricNormalConnection d sigma (CompletionNativeEndNormalMetric.endSurface d side p) =
    CompletionRelativeNormalConnection.relativeNormalConnection d sigma
      (CompletionNativeEndNormalMetric.endSurface d side p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro side p hz sigma
  simp only [metricNormalConnection, CovariantDerivative.addOneForm, hz,
    ContinuousLinearMap.zero_apply, add_zero]

private theorem metricNormalConnection_smooth_of_correction_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] (Model 2 →L[ℝ] Model 2))) ∞
  (fun s => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] (Model 2 →L[ℝ] Model 2)) s
    (normalCorrection d s)) →
CovariantDerivative.ContMDiffCovariantDerivative (metricNormalConnection d) ∞ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro hA
  constructor
  constructor
  intro sigma hs
  have hs' := hs.of_le (by simp : (∞ : ℕ∞ω) ≤ ∞ + 1)
  have hAs := hA.contMDiffOn.clm_bundle_apply hs'
  have hbase := (CompletionRelativeNormalConnection.relativeNormalConnection_smooth d).contMDiff.contMDiff hs
  have hsum := hbase.add_section hAs
  simpa [metricNormalConnection, CovariantDerivative.addOneForm] using hsum

private theorem cutoffFrame_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (a : Completion.Surface d) (v : Model 2),
ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
  (fun s => Bundle.TotalSpace.mk' (Model 2) s
    ((CompletionNormalMetricBackground.normalPartition d a s) •
      ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).symmL ℝ s v))) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro a v
  let U := CompletionNormalQuotientLocalFactory.localBaseSet d a
  let e := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  let rho := CompletionNormalMetricBackground.normalPartition d a
  have he : ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun s => Bundle.TotalSpace.mk' (Model 2) s (e.symmL ℝ s v)) U := by
    intro s hs
    have hs' : s ∈ e.baseSet := by
      simpa [e, U, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hs
    have hm : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2 →L[ℝ] Model 2)) ∞
        (fun z => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] Model 2) z (e.symmL ℝ z)) s :=
      e.contMDiffAt_symmL hs'
    have hv : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
        (fun z => Bundle.TotalSpace.mk' (Model 2)
          (E := fun _ : Completion.Surface d => Model 2) z v) s := by
      rw [Bundle.contMDiffAt_section]
      exact contMDiffAt_const
    exact (hm.clm_bundle_apply hv).contMDiffWithinAt
  have hrho : ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞ rho U := rho.contMDiff.contMDiffOn
  have hsupport : tsupport rho ⊆ U := CompletionNormalMetricBackground.normalPartition_subordinate d a
  exact hrho.smul_section_of_tsupport
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a) hsupport he

private theorem sharp_coordinate_inverse
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : V ≃L[ℝ] W) (flat : V ≃L[ℝ] (V →L[ℝ] ℝ)) :
    let D := C.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    let H := C.symm.trans (flat.trans D)
    ContinuousLinearMap.inverse H.toContinuousLinearMap =
      C.toContinuousLinearMap.comp (flat.symm.toContinuousLinearMap.comp D.symm.toContinuousLinearMap) := by
  dsimp only
  rw [ContinuousLinearMap.inverse_equiv]
  ext l
  simp [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearMap.comp_apply]

private theorem endSurface_derivative_surjective :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (side : Bool) (p : Circle × Completion.PositiveTime),
  Function.Surjective (mfderiv Completion.surfaceEndModel (𝓡 2)
    (CompletionNativeEndNormalMetric.endSurface d side) p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  have hi : Function.Injective (mfderiv Completion.surfaceEndModel (𝓡 2)
      (CompletionNativeEndNormalMetric.endSurface d side) p) := by
    cases side with
    | false => exact G.innerOpenSurfaceEnd_immersion.mfderiv_injective (by simp) p
    | true => exact G.outerOpenSurfaceEnd_immersion.mfderiv_injective (by simp) p
  have hd : Module.finrank ℝ (TangentSpace Completion.surfaceEndModel p) =
      Module.finrank ℝ (TangentSpace (𝓡 2)
        (CompletionNativeEndNormalMetric.endSurface d side p)) := by
    change Module.finrank ℝ (Model 1 × ℝ) = Module.finrank ℝ (Model 2)
    simp [Model, Module.finrank_prod, finrank_euclideanSpace_fin]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi

private theorem endSectionReadout_mdifferentiableAt :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (side : Bool) (p : Circle × Completion.PositiveTime) (sigma : ∀ z : Completion.Surface d, Q z),
  MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z))
    (CompletionNativeEndNormalMetric.endSurface d side p) →
  MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ,Model 2)
    (fun z => (CompletionNativeEndNormalMetric.endNormalFrame d side z).symm
      (sigma (CompletionNativeEndNormalMetric.endSurface d side z))) p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro side p sigma hsigma
  let a := CompletionNativeEndNormalMetric.endSurface d side p
  let U := CompletionNormalQuotientLocalFactory.localBaseSet d a
  have ha : a ∈ U := CompletionNormalQuotientLocalFactory.localBaseSet_self d a
  have hend := (CompletionNativeEndNormalMetric.endSurface_smooth d side).mdifferentiableAt (x := p) (by simp)
  have hopen : IsOpen ((CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' U) :=
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).preimage
      (CompletionNativeEndNormalMetric.endSurface_smooth d side).continuous
  have hp : p ∈ (CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' U := ha
  have hinv := ((CompletionNativeEndNormalMetric.chartEndInverse_smoothOn d side a).contMDiffAt
    (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hcoord := CompletionRelativeNormalConnection.chartSectionReadout_mdifferentiableAt d a a sigma ha hsigma
  have hread := hcoord.comp p hend
  have hprod := hinv.clm_apply hread
  apply hprod.congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hp] with z hz
  symm
  change CompletionNativeEndNormalMetric.chartEndInverse d side a z
      (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a
        (CompletionNativeEndNormalMetric.endSurface d side z)
        (sigma (CompletionNativeEndNormalMetric.endSurface d side z))) = _
  have hz' : CompletionNativeEndNormalMetric.endSurface d side z ∈
      CompletionNormalQuotientLocalFactory.localBaseSet d a := hz
  rw [CompletionNormalQuotientTrivialization.localQuotientCoordinate, dif_pos hz',
    CompletionNativeEndNormalMetric.chartEndInverse]
  dsimp only
  rw [CompletionNativeEndNormalMetric.chartEndLift_actual d side a z hz',
    ContinuousLinearMap.inverse_equiv]
  simp [CompletionNativeEndNormalMetric.chartEndFrame]

private theorem end_mvfderiv_fixed_bilinear
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (b : A × B → C) (hb : IsBoundedBilinearMap ℝ b)
    (f : (Circle × Completion.PositiveTime) → A) (g : (Circle × Completion.PositiveTime) → B)
    (q : Circle × Completion.PositiveTime)
    (hf : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, A) f q)
    (hg : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, B) g q)
    (v : TangentSpace Completion.surfaceEndModel q) :
    mvfderiv Completion.surfaceEndModel (fun x => b (f x, g x)) q v =
      b (f q, mvfderiv Completion.surfaceEndModel g q v) +
      b (mvfderiv Completion.surfaceEndModel f q v, g q) := by
  let p : (Circle × Completion.PositiveTime) → A × B := fun x => (f x, g x)
  have hp : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, A × B) p q := by
    apply (mdifferentiableAt_prod_module_iff p).2
    exact ⟨by simpa [p, Function.comp_def] using hf, by simpa [p, Function.comp_def] using hg⟩
  have hfst := mvfderiv_comp_apply q
    ((ContinuousLinearMap.fst ℝ A B).differentiableAt.mdifferentiableAt) hp v
  have hsnd := mvfderiv_comp_apply q
    ((ContinuousLinearMap.snd ℝ A B).differentiableAt.mdifferentiableAt) hp v
  have hfst' : (NormedSpace.fromTangentSpace (p q)
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ, A × B) p q v)).1 = mvfderiv Completion.surfaceEndModel f q v := by
    simpa [p, mvfderiv_eq_fderiv, Function.comp_def, ContinuousLinearMap.comp_apply, fderiv_fst] using hfst.symm
  have hsnd' : (NormedSpace.fromTangentSpace (p q)
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ, A × B) p q v)).2 = mvfderiv Completion.surfaceEndModel g q v := by
    simpa [p, mvfderiv_eq_fderiv, Function.comp_def, ContinuousLinearMap.comp_apply, fderiv_snd] using hsnd.symm
  have hpvalue : NormedSpace.fromTangentSpace (p q)
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ, A × B) p q v) =
      (mvfderiv Completion.surfaceEndModel f q v, mvfderiv Completion.surfaceEndModel g q v) :=
    Prod.ext hfst' hsnd'
  have hcomp := mvfderiv_comp_apply q ((hb.differentiableAt (p q)).mdifferentiableAt) hp v
  rw [mvfderiv_eq_fderiv, hb.fderiv] at hcomp
  simpa [p, Function.comp_def, ContinuousLinearMap.comp_apply, hpvalue,
    IsBoundedBilinearMap.deriv_apply] using hcomp

private theorem end_mvfderiv_inner
    (f g : (Circle × Completion.PositiveTime) → Model 2)
    (q : Circle × Completion.PositiveTime)
    (hf : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ,Model 2) f q)
    (hg : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ,Model 2) g q)
    (v : TangentSpace Completion.surfaceEndModel q) :
    mvfderiv Completion.surfaceEndModel (fun x => inner ℝ (f x) (g x)) q v =
      inner ℝ (mvfderiv Completion.surfaceEndModel f q v) (g q) +
      inner ℝ (f q) (mvfderiv Completion.surfaceEndModel g q v) := by
  simpa [add_comm] using end_mvfderiv_fixed_bilinear
    (fun t : Model 2 × Model 2 => inner ℝ t.1 t.2)
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Model 2)) f g q hf hg v

private theorem metricDerivative_end_zero :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (side : Bool) (p : Circle × Completion.PositiveTime)
  (u v : Q (CompletionNativeEndNormalMetric.endSurface d side p))
  (X : TangentSpace (𝓡 2) (CompletionNativeEndNormalMetric.endSurface d side p)),
  metricDerivative d (CompletionNativeEndNormalMetric.endSurface d side p) u v X = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro side p u v X
  let q := CompletionNativeEndNormalMetric.endSurface d side p
  let sigma := FiberBundle.extend (Model 2) u
  let tau := FiberBundle.extend (Model 2) v
  have hs := FiberBundle.mdifferentiableAt_extend (𝓡 2) (Model 2) u
  have ht := FiberBundle.mdifferentiableAt_extend (𝓡 2) (Model 2) v
  obtain ⟨Y, hY⟩ := endSurface_derivative_surjective d side p X
  let f := fun z => (CompletionNativeEndNormalMetric.endNormalFrame d side z).symm
    (sigma (CompletionNativeEndNormalMetric.endSurface d side z))
  let g := fun z => (CompletionNativeEndNormalMetric.endNormalFrame d side z).symm
    (tau (CompletionNativeEndNormalMetric.endSurface d side z))
  let H := fun z => normalFlat d z (sigma z) (tau z)
  have hf := endSectionReadout_mdifferentiableAt d side p sigma hs
  have hg := endSectionReadout_mdifferentiableAt d side p tau ht
  have hH := normalFlat_pair_mdifferentiableAt d q sigma tau hs ht
  have hend := (CompletionNativeEndNormalMetric.endSurface_smooth d side).mdifferentiableAt (x := p) (by simp)
  have hfun : H ∘ CompletionNativeEndNormalMetric.endSurface d side =
      fun z => inner ℝ (f z) (g z) := by
    funext z
    simp only [Function.comp_apply, H, f, g, normalFlat,
      CompletionRelativeNormalMetric.relativeInnerCLM_apply,
      CompletionRelativeNormalMetric.relativeInner_end,
      CompletionNativeEndNormalMetric.endFiberInner]
  have hchain := mvfderiv_comp_apply p hH hend Y
  change mvfderiv Completion.surfaceEndModel
    (H ∘ CompletionNativeEndNormalMetric.endSurface d side) p Y =
    mvfderiv (𝓡 2) H q
      (mfderiv Completion.surfaceEndModel (𝓡 2)
        (CompletionNativeEndNormalMetric.endSurface d side) p Y) at hchain
  rw [hfun] at hchain
  rw [end_mvfderiv_inner f g p hf hg Y] at hchain
  have hconnS := CompletionRelativeNormalConnection.relativeNormalConnection_end_formula d side p sigma hs Y
  have hconnT := CompletionRelativeNormalConnection.relativeNormalConnection_end_formula d side p tau ht Y
  have hdef := metricDerivative_apply d q sigma tau hs ht X
  rw [← hY] at hdef
  rw [hconnS, hconnT] at hdef
  dsimp only [q] at hdef
  simp only [normalFlat, CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    CompletionRelativeNormalMetric.relativeInner_end,
    CompletionNativeEndNormalMetric.endFiberInner,
    ContinuousLinearEquiv.symm_apply_apply] at hdef
  simp only [sigma, tau, FiberBundle.extend_apply_self] at hdef
  change @inner ℝ (Model 2) _ (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) f p Y) (g p) +
      @inner ℝ (Model 2) _ (f p) (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) g p Y) =
    mvfderiv (𝓡 2) H q (mfderiv Completion.surfaceEndModel (𝓡 2)
      (CompletionNativeEndNormalMetric.endSurface d side) p Y) at hchain
  have he1 := (CompletionNativeEndNormalMetric.endNormalFrame d side p).symm_apply_apply
    (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) f p Y)
  have he2 := (CompletionNativeEndNormalMetric.endNormalFrame d side p).symm_apply_apply
    (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) g p Y)
  dsimp only [f, sigma] at he1
  dsimp only [g, tau] at he2
  rw [he1, he2] at hdef
  simp only [H, f, g, sigma, tau, q, normalFlat,
    CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    FiberBundle.extend_apply_self] at hchain
  rw [← hY]
  linarith

theorem normalCorrection_end_zero :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (side : Bool) (p : Circle × Completion.PositiveTime),
  normalCorrection d (CompletionNativeEndNormalMetric.endSurface d side p) = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro side p
  letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d
      (CompletionNativeEndNormalMetric.endSurface d side p) :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d
      (CompletionNativeEndNormalMetric.endSurface d side p)))) :=
    (CompletionNormalQuotientTransport.completedTangentImage d
      (CompletionNativeEndNormalMetric.endSurface d side p)).closed_of_finiteDimensional
  ext u X
  rw [normalCorrection_apply]
  have hz : (({
      toFun := fun w => metricDerivative d (CompletionNativeEndNormalMetric.endSurface d side p) u w X
      map_add' := by intros; simp only [map_add, add_apply]
      map_smul' := by intros; simp only [map_smul, smul_apply, RingHom.id_apply]
    } : _ →ₗ[ℝ] ℝ).toContinuousLinearMap) = 0 := by
    ext w
    exact metricDerivative_end_zero d side p u w X
  simp [hz]

theorem metricNormalConnection_end :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (side : Bool) (p : Circle × Completion.PositiveTime)
  (sigma : ∀ z : Completion.Surface d, Q z),
  metricNormalConnection d sigma (CompletionNativeEndNormalMetric.endSurface d side p) =
    CompletionRelativeNormalConnection.relativeNormalConnection d sigma
      (CompletionNativeEndNormalMetric.endSurface d side p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro side p sigma
  exact metricNormalConnection_end_of_zero d side p (normalCorrection_end_zero d side p) sigma


private theorem normalSharp_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, (Model 2 →L[ℝ] ℝ) →L[ℝ] Model 2)) ∞
  (fun s => Bundle.TotalSpace.mk' ((Model 2 →L[ℝ] ℝ) →L[ℝ] Model 2) s (normalSharp d s)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro a
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let D := fun z : Completion.Surface d => Q z →L[ℝ] ℝ
  let H := fun z : Completion.Surface d => ContinuousLinearMap.inCoordinates
    (Model 2) Q (Model 2 →L[ℝ] ℝ) D a z a z (normalFlat d z)
  let S := fun z : Completion.Surface d => ContinuousLinearMap.inCoordinates
    (Model 2 →L[ℝ] ℝ) D (Model 2) Q a z a z (normalSharp d z)
  have hH : ContMDiffAt (𝓡 2) 𝓘(ℝ, Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) ∞ H a := by
    have h := (CompletionRelativeNormalMetric.relativeInnerCLM_smooth d).contMDiffAt (x := a)
    rw [contMDiffAt_hom_bundle] at h
    simpa [H, D, normalFlat] using h.2
  let U := CompletionNormalQuotientLocalFactory.localBaseSet d a
  have ha : a ∈ U := CompletionNormalQuotientLocalFactory.localBaseSet_self d a
  have hU : U ∈ 𝓝 a := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).mem_nhds ha
  have hq (z : Completion.Surface d) (hz : z ∈ U) :
      z ∈ (trivializationAt (Model 2) Q a).baseSet := by
    change z ∈ (CompletionNormalQuotientTrivialization.quotientTrivialization d a).baseSet
    simpa [U, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hz
  have hd (z : Completion.Surface d) (hz : z ∈ U) :
      z ∈ (trivializationAt (Model 2 →L[ℝ] ℝ) D a).baseSet := by
    change z ∈ ((trivializationAt (Model 2) Q a).continuousLinearMap (RingHom.id ℝ)
      (trivializationAt ℝ (Bundle.Trivial (Completion.Surface d) ℝ) a)).baseSet
    simp [hq z hz]
  let C := (trivializationAt (Model 2) Q a).continuousLinearEquivAt ℝ a (hq a ha)
  let E := (trivializationAt (Model 2 →L[ℝ] ℝ) D a).continuousLinearEquivAt ℝ a (hd a ha)
  let A := C.symm.trans ((normalFlatEquiv d a).trans E)
  have hA : H a = A.toContinuousLinearMap := by
    dsimp only [H]
    rw [ContinuousLinearMap.inCoordinates_eq (hq a ha) (hd a ha)]
    ext v
    rfl
  have hinv : ContMDiffAt (𝓡 2) 𝓘(ℝ, (Model 2 →L[ℝ] ℝ) →L[ℝ] Model 2) ∞
      (fun z => ContinuousLinearMap.inverse (H z)) a := by
    have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (H a) := by
      rw [hA]
      exact contDiffAt_map_inverse A
    exact hi.comp_contMDiffAt hH
  have heq : S =ᶠ[𝓝 a] (fun z => ContinuousLinearMap.inverse (H z)) := by
    filter_upwards [hU] with z hz
    let Cz := (trivializationAt (Model 2) Q a).continuousLinearEquivAt ℝ z (hq z hz)
    let Ez := (trivializationAt (Model 2 →L[ℝ] ℝ) D a).continuousLinearEquivAt ℝ z (hd z hz)
    let Az := Cz.symm.trans ((normalFlatEquiv d z).trans Ez)
    have hzH : H z = Az.toContinuousLinearMap := by
      dsimp only [H]
      rw [ContinuousLinearMap.inCoordinates_eq (hq z hz) (hd z hz)]
      ext v
      rfl
    rw [hzH, ContinuousLinearMap.inverse_equiv]
    dsimp only [S]
    rw [ContinuousLinearMap.inCoordinates_eq (hd z hz) (hq z hz)]
    ext l
    simp [Az, Cz, Ez, normalSharp, normalFlatEquiv,
      ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.trans_apply]
  rw [contMDiffAt_hom_bundle]
  exact ⟨contMDiffAt_id, hinv.congr_of_eventuallyEq heq⟩

private theorem metricDerivative_globalSection_coefficient_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (sigma tau : ∀ z : Completion.Surface d, Q z)
  (X : ∀ z : Completion.Surface d, TangentSpace (𝓡 2) z)
  (U : Set (Completion.Surface d)),
  ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) →
  ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (tau z)) →
  ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (X z)) U →
  ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
    (fun z => metricDerivative d z (sigma z) (tau z) (X z)) U := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro sigma tau X U hs ht hX
  have hm := CompletionRelativeNormalMetric.relativeInnerCLM_smooth d
  have hpairTotal := hm.clm_bundle_apply₂ hs ht
  have hpair : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun z => normalFlat d z (sigma z) (tau z)) := by
    intro z
    have h := hpairTotal z
    rw [Bundle.contMDiffAt_section] at h
    simpa [normalFlat] using h
  have htangent := hpair.contMDiff_tangentMap (m := ∞) (by simp)
  have hD := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ) (n := ∞)).comp htangent
  have hDX := hD.comp_contMDiffOn hX
  have hconnS := (CompletionRelativeNormalConnection.relativeNormalConnection_smooth d).contMDiff.contMDiff
    (by simpa using hs.contMDiffOn)
  have hconnT := (CompletionRelativeNormalConnection.relativeNormalConnection_smooth d).contMDiff.contMDiff
    (by simpa using ht.contMDiffOn)
  have hS := (hconnS.mono (Set.subset_univ U)).clm_bundle_apply hX
  have hT := (hconnT.mono (Set.subset_univ U)).clm_bundle_apply hX
  have hfirst := hm.contMDiffOn.clm_bundle_apply₂ hS ht.contMDiffOn
  have hsecond := hm.contMDiffOn.clm_bundle_apply₂ hs.contMDiffOn hT
  have hfirst' : ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun z => normalFlat d z (CompletionRelativeNormalConnection.relativeNormalConnection d sigma z (X z)) (tau z)) U := by
    intro z hz
    have h := hfirst z hz
    rw [Bundle.contMDiffWithinAt_section] at h
    simpa [normalFlat] using h
  have hsecond' : ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun z => normalFlat d z (sigma z) (CompletionRelativeNormalConnection.relativeNormalConnection d tau z (X z))) U := by
    intro z hz
    have h := hsecond z hz
    rw [Bundle.contMDiffWithinAt_section] at h
    simpa [normalFlat] using h
  have hsum := hDX.sub hfirst' |>.sub hsecond'
  apply hsum.congr
  intro z hz
  exact metricDerivative_apply d z sigma tau (hs.mdifferentiableAt (by simp))
    (ht.mdifferentiableAt (by simp)) (X z)

private def finiteColumns (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : (Fin 2 → W) ≃L[ℝ] (Model 2 →L[ℝ] W) :=
  (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).trans
    (LinearMap.toContinuousLinearMap :
      (Model 2 →ₗ[ℝ] W) ≃ₗ[ℝ] (Model 2 →L[ℝ] W))).toContinuousLinearEquiv

private theorem finiteColumns_reconstruct {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (A : Model 2 →L[ℝ] W) :
    finiteColumns W (fun i => A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = A := by
  apply ContinuousLinearMap.ext
  intro v
  change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).symm A.toLinearMap)) v = A v
  exact congrArg (fun f : Model 2 →ₗ[ℝ] W => f v)
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).apply_symm_apply A.toLinearMap)

private theorem metricDerivative_cutoffFrame_coefficients_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (a : Completion.Surface d) (u v : Model 2)
  (X : ∀ z : Completion.Surface d, TangentSpace (𝓡 2) z)
  (U : Set (Completion.Surface d)),
  ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
    (fun z => Bundle.TotalSpace.mk' (Model 2) z (X z)) U →
  ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
    (fun z => metricDerivative d z
      ((CompletionNormalMetricBackground.normalPartition d a z) •
        ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).symmL ℝ z u))
      ((CompletionNormalMetricBackground.normalPartition d a z) •
        ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).symmL ℝ z v)) (X z)) U := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro a u v X U hX
  exact metricDerivative_globalSection_coefficient_smooth d _ _ X U
    (cutoffFrame_smooth d a u) (cutoffFrame_smooth d a v) hX

private theorem metricDerivative_localFrame_coefficient_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (a x : Completion.Surface d) (u v w : Model 2),
  (CompletionNormalMetricBackground.normalPartition d a x) ≠ 0 →
  ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞
    (fun z => metricDerivative d z
      ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).symmL ℝ z u)
      ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).symmL ℝ z v)
      ((trivializationAt (Model 2) (TangentSpace (𝓡 2) : Completion.Surface d → Type) x).symmL ℝ z w)) x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro a x u v w hn
  let eT := trivializationAt (Model 2) (TangentSpace (𝓡 2) : Completion.Surface d → Type) x
  let X := fun z => eT.symmL ℝ z w
  let rho := CompletionNormalMetricBackground.normalPartition d a
  have hxT : x ∈ eT.baseSet := mem_baseSet_trivializationAt _ _ x
  have hX : ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (X z)) eT.baseSet := by
    intro z hz
    have hm : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2 →L[ℝ] Model 2)) ∞
        (fun t => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] Model 2) t (eT.symmL ℝ t)) z :=
      eT.contMDiffAt_symmL hz
    have hc : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
        (fun t => Bundle.TotalSpace.mk' (Model 2)
          (E := fun _ : Completion.Surface d => Model 2) t w) z := by
      rw [Bundle.contMDiffAt_section]
      exact contMDiffAt_const
    exact (hm.clm_bundle_apply hc).contMDiffWithinAt
  have hw := (metricDerivative_cutoffFrame_coefficients_smooth d a u v X eT.baseSet hX).contMDiffAt
    (eT.open_baseSet.mem_nhds hxT)
  have hr := rho.contMDiff.contMDiffAt (x := x)
  have hdiv := hw.div₀ (hr.mul hr) (mul_ne_zero hn hn)
  apply hdiv.congr_of_eventuallyEq
  have hopen : IsOpen {z : Completion.Surface d | rho z ≠ 0} :=
    isOpen_ne_fun rho.contMDiff.continuous continuous_const
  filter_upwards [hopen.mem_nhds hn] with z hz
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    RingHom.id_apply, Pi.div_apply, Pi.mul_apply]
  field_simp [hz]
  simp only [rho, X]
  ring

set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedAddCommGroup (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedSpace ℝ (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
private theorem finiteColumns3_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (x : Completion.Surface d) (C : Completion.Surface d → Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)),
  (∀ i j k : Fin 2, ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞
    (fun z => C z ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j)
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis k)) x) →
  ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) ∞ C x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro x C hcoeff
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hrow (i j : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2 →L[ℝ] ℝ) ∞
      (fun z => finiteColumns ℝ (fun k => C z (B i) (B j) (B k))) x :=
    (finiteColumns ℝ).toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_pi_space.mpr fun k => hcoeff i j k)
  have hmatrix (i : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) ∞
      (fun z => finiteColumns (Model 2 →L[ℝ] ℝ)
        (fun j => finiteColumns ℝ (fun k => C z (B i) (B j) (B k)))) x :=
    (finiteColumns (Model 2 →L[ℝ] ℝ)).toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_pi_space.mpr fun j => hrow i j)
  have hfull : ContMDiffAt (𝓡 2)
      𝓘(ℝ,Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) ∞
      (fun z => finiteColumns (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
        (fun i => finiteColumns (Model 2 →L[ℝ] ℝ)
          (fun j => finiteColumns ℝ (fun k => C z (B i) (B j) (B k))))) x :=
    (finiteColumns (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))).toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_pi_space.mpr fun i => hmatrix i)
  simpa only [B, finiteColumns_reconstruct] using hfull



private noncomputable def b157WTopology :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (σ := RingHom.id ℝ)
      (Model 2) T ℝ (Bundle.Trivial (Completion.Surface d) ℝ)

set_option synthInstance.maxHeartbeats 200000 in
private noncomputable def b157WFiber :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
FiberBundle (Model 2 →L[ℝ] ℝ) W := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  exact Bundle.ContinuousLinearMap.fiberBundle (σ := RingHom.id ℝ)
      (Model 2) T ℝ (Bundle.Trivial (Completion.Surface d) ℝ)

set_option synthInstance.maxHeartbeats 200000 in
private noncomputable def b157WVector :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d;
VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
  exact Bundle.ContinuousLinearMap.vectorBundle (σ := RingHom.id ℝ)
      (Model 2) T ℝ (Bundle.Trivial (Completion.Surface d) ℝ)

set_option synthInstance.maxHeartbeats 200000 in
private noncomputable def b157VTopology :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d;
TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] ℝ) W

set_option synthInstance.maxHeartbeats 200000 in
private noncomputable def b157VFiber :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d;
FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d
  exact Bundle.ContinuousLinearMap.fiberBundle (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] ℝ) W

set_option synthInstance.maxHeartbeats 200000 in
private noncomputable def b157VVector :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d;
letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d;
VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d
  letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d
  exact Bundle.ContinuousLinearMap.vectorBundle (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] ℝ) W

set_option synthInstance.maxHeartbeats 200000 in
private noncomputable def b157OuterTopology :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d;
letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d;
TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d
  letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V

set_option synthInstance.maxHeartbeats 200000 in
private noncomputable def b157OuterFiber :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d;
letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d;
FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d
  letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d
  exact Bundle.ContinuousLinearMap.fiberBundle (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V

set_option synthInstance.maxHeartbeats 200000 in
private noncomputable def b157OuterVector :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d;
letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d;
letI : FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z) := b157OuterFiber d;
VectorBundle ℝ (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d
  letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d
  letI : FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z) := b157OuterFiber d
  exact Bundle.ContinuousLinearMap.vectorBundle (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V

set_option synthInstance.maxHeartbeats 200000 in
private theorem metricDerivative_chart_apply :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d;
letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d;
letI : FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z) := b157OuterFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z) := b157OuterVector d;

letI := FiberBundle.chartedSpace (B := Completion.Surface d) (HB := Model 2)
  (F := Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (E := fun z => Q z →L[ℝ] V z);

∀ (B : ∀ z : Completion.Surface d, Q z →L[ℝ] V z)
  (a x z : Completion.Surface d) (u v w : Model 2),
let eQ := CompletionNormalQuotientTrivialization.quotientTrivialization d a;
let eT := trivializationAt (Model 2) T x;
let eR := trivializationAt ℝ (Bundle.Trivial (Completion.Surface d) ℝ) x;
let eD := eT.continuousLinearMap (RingHom.id ℝ) eR;
let eSecond := eQ.continuousLinearMap (RingHom.id ℝ) eD;
let eThird := eQ.continuousLinearMap (RingHom.id ℝ) eSecond;
z ∈ eQ.baseSet → z ∈ eT.baseSet →
  (eThird (Bundle.TotalSpace.mk' (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) z
    (B z))).2 u v w =
  B z (eQ.symmL ℝ z u) (eQ.symmL ℝ z v) (eT.symmL ℝ z w) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d
  letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d
  letI : FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z) := b157OuterFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z) := b157OuterVector d

  letI := FiberBundle.chartedSpace (B := Completion.Surface d) (HB := Model 2)
    (F := Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (E := fun z => Q z →L[ℝ] V z)
  dsimp only
  intro B a x z u v w
  let eQ := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  let eT := trivializationAt (Model 2) T x
  let eR := trivializationAt ℝ (Bundle.Trivial (Completion.Surface d) ℝ) x
  let eD := eT.continuousLinearMap (RingHom.id ℝ) eR
  let eSecond := eQ.continuousLinearMap (RingHom.id ℝ) eD
  let eThird := eQ.continuousLinearMap (RingHom.id ℝ) eSecond
  intro hzQ hzT
  change z ∈ (chartAt (Model 2) x).source at hzT
  simp only [eThird, eSecond, eD, eR,
    Bundle.Trivialization.continuousLinearMap_apply, ContinuousLinearMap.comp_apply]
  have hzSecond : z ∈ (eQ.continuousLinearMap (RingHom.id ℝ)
      (eT.continuousLinearMap (RingHom.id ℝ)
        (trivializationAt ℝ (Bundle.Trivial (Completion.Surface d) ℝ) x))).baseSet := by
    simp [eQ, eT, hzQ, hzT]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hzSecond]
  simp only [Bundle.Trivialization.continuousLinearMap_apply, ContinuousLinearMap.comp_apply]
  have hzD : z ∈ (eT.continuousLinearMap (RingHom.id ℝ)
      (trivializationAt ℝ (Bundle.Trivial (Completion.Surface d) ℝ) x)).baseSet := by
    simp [eT, hzT]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hzD]
  simp only [Bundle.Trivialization.continuousLinearMap_apply, ContinuousLinearMap.comp_apply,
    Trivial.fiberBundle_trivializationAt', Bundle.Trivialization.continuousLinearMapAt,
    Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
    Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl



set_option synthInstance.maxHeartbeats 200000 in
private theorem diagnostic_assembly_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d;
letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d;
letI : FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z) := b157OuterFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z) := b157OuterVector d;

letI := FiberBundle.chartedSpace (B := Completion.Surface d) (HB := Model 2)
  (F := Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (E := fun z => Q z →L[ℝ] V z);

∀ (D : ∀ z : Completion.Surface d, Q z →L[ℝ] Q z →L[ℝ] (T z →L[ℝ] ℝ)),
(∀ (a x : Completion.Surface d) (u v w : Model 2),
  (CompletionNormalMetricBackground.normalPartition d a x) ≠ 0 →
  ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞
    (fun z => D z
      ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).symmL ℝ z u)
      ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).symmL ℝ z v)
      ((trivializationAt (Model 2) (TangentSpace (𝓡 2) : Completion.Surface d → Type) x).symmL ℝ z w)) x) →
ContMDiff (𝓡 2)
  ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))) ∞
  (fun z => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) z
    (D z)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d
  letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d
  letI : FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z) := b157OuterFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z) := b157OuterVector d

  letI := FiberBundle.chartedSpace (B := Completion.Surface d) (HB := Model 2)
    (F := Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (E := fun z => Q z →L[ℝ] V z)
  dsimp only
  intro D hlocalAll x
  let rho := CompletionNormalMetricBackground.normalPartition d
  obtain ⟨a, ha⟩ := rho.exists_pos_of_mem (Set.mem_univ x)
  have hax : x ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a :=
    CompletionNormalMetricBackground.normalPartition_subordinate d a
      (subset_closure (mem_support.mpr (ne_of_gt ha)))
  let eQ := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  let eT := trivializationAt (Model 2) T x
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let U := eQ.baseSet ∩ (eT.baseSet ∩ {z | rho a z ≠ 0})
  have hxQ : x ∈ eQ.baseSet := by
    simpa [eQ, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hax
  have hxT : x ∈ eT.baseSet := mem_baseSet_trivializationAt (Model 2) T x
  have hUopen : IsOpen U := eQ.open_baseSet.inter (eT.open_baseSet.inter
    (isOpen_ne_fun (rho a).contMDiff.continuous (continuous_const : Continuous (fun _ : Completion.Surface d => (0:ℝ)))))
  have hxU : x ∈ U := ⟨hxQ, hxT, ne_of_gt ha⟩
  let eR := trivializationAt ℝ (Bundle.Trivial (Completion.Surface d) ℝ) x
  let eD := eT.continuousLinearMap (RingHom.id ℝ) eR
  let eSecond := eQ.continuousLinearMap (RingHom.id ℝ) eD
  let eThird := eQ.continuousLinearMap (RingHom.id ℝ) eSecond
  let C := fun z : Completion.Surface d =>
    (eThird (Bundle.TotalSpace.mk' (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) z
      (D z))).2
  have hcoeff (i j k : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun z => C z (B i) (B j) (B k)) x := by
    have hlocal := hlocalAll a x (B i) (B j) (B k) (ne_of_gt ha)
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [hUopen.mem_nhds hxU] with z hz
    have hzQ : z ∈ eQ.baseSet := hz.1
    have hzT : z ∈ eT.baseSet := hz.2.1
    simpa only [C, eThird, eSecond, eD, eR, eQ, eT] using
      (metricDerivative_chart_apply d (D) a x z (B i) (B j) (B k) hzQ hzT)

  have hfull := finiteColumns3_smooth d x C hcoeff
  have hxThird : x ∈ eThird.baseSet := by
    simp [eThird, eSecond, eD, eR, hxQ, hxT]
  apply (eThird.contMDiffAt_section_iff hxThird).2
  simpa only [C] using hfull



set_option synthInstance.maxHeartbeats 200000 in
private theorem metricDerivative_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
letI : ∀ s : Completion.Surface d, IsClosed
  (CompletionNormalQuotientTransport.completedTangentImage d s :
    Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
  (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional;
letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance;
letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance;
let T : Completion.Surface d → Type := TangentSpace (𝓡 2);
let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ;
let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z;
letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d;
letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d;
letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d;
letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d;
letI : FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z) := b157OuterFiber d;
letI : VectorBundle ℝ (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] V z) := b157OuterVector d;

letI := FiberBundle.chartedSpace (B := Completion.Surface d) (HB := Model 2)
  (F := Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (E := fun z => Q z →L[ℝ] V z);

ContMDiff (𝓡 2)
  ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))) ∞
  (fun z => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) z
    (metricDerivative d z)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d
  letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d
  letI : FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z) := b157OuterFiber d
  letI : VectorBundle ℝ (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z) := b157OuterVector d

  letI := FiberBundle.chartedSpace (B := Completion.Surface d) (HB := Model 2)
    (F := Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (E := fun z => Q z →L[ℝ] V z)
  dsimp only
  exact diagnostic_assembly_smooth d (metricDerivative d)
    (metricDerivative_localFrame_coefficient_smooth d)



set_option synthInstance.maxHeartbeats 200000 in
private theorem normalCorrection_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] (Model 2 →L[ℝ] Model 2))) ∞
  (fun s => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] (Model 2 →L[ℝ] Model 2)) s
    (normalCorrection d s)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  letI : ∀ s : Completion.Surface d, IsClosed
      (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) := fun s =>
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  letI : NormedAddCommGroup (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) := inferInstance
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let W : Completion.Surface d → Type := fun z => T z →L[ℝ] ℝ
  let V : Completion.Surface d → Type := fun z => Q z →L[ℝ] W z
  letI : ∀ z : Completion.Surface d, AddCommGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (W z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, Module ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, IsTopologicalAddGroup (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, ContinuousSMul ℝ (V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, AddCommGroup (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : ∀ z : Completion.Surface d, TopologicalSpace (Q z →L[ℝ] V z) := fun z => inferInstance
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (σ := RingHom.id ℝ)
      (Model 2) T ℝ (Bundle.Trivial (Completion.Surface d) ℝ)
  letI : FiberBundle (Model 2 →L[ℝ] ℝ) W :=
    Bundle.ContinuousLinearMap.fiberBundle (σ := RingHom.id ℝ)
      (Model 2) T ℝ (Bundle.Trivial (Completion.Surface d) ℝ)
  letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W :=
    Bundle.ContinuousLinearMap.vectorBundle (σ := RingHom.id ℝ)
      (Model 2) T ℝ (Bundle.Trivial (Completion.Surface d) ℝ)
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] ℝ) W
  letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V :=
    Bundle.ContinuousLinearMap.fiberBundle (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] ℝ) W
  letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V :=
    Bundle.ContinuousLinearMap.vectorBundle (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] ℝ) W
  letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V
  letI : FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z) :=
    Bundle.ContinuousLinearMap.fiberBundle (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V
  letI : VectorBundle ℝ (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
      (fun z => Q z →L[ℝ] V z) :=
    Bundle.ContinuousLinearMap.vectorBundle (σ := RingHom.id ℝ)
      (Model 2) Q (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V
  letI := FiberBundle.chartedSpace (B := Completion.Surface d) (HB := Model 2)
    (F := Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (E := fun z => Q z →L[ℝ] V z)
  dsimp only
  intro x
  let D := fun z : Completion.Surface d => Q z →L[ℝ] ℝ
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let C := fun z : Completion.Surface d => ContinuousLinearMap.inCoordinates
    (Model 2) Q (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ))
    (fun z => Q z →L[ℝ] T z →L[ℝ] ℝ) x z x z (metricDerivative d z)
  let S := fun z : Completion.Surface d => ContinuousLinearMap.inCoordinates
    (Model 2 →L[ℝ] ℝ) D (Model 2) Q x z x z (normalSharp d z)
  let A := fun z : Completion.Surface d => ContinuousLinearMap.inCoordinates
    (Model 2) Q (Model 2 →L[ℝ] Model 2)
    (fun z => T z →L[ℝ] Q z) x z x z (normalCorrection d z)
  have hC : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) ∞ C x := by
    letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] ℝ) W) := b157WTopology d
    letI : FiberBundle (Model 2 →L[ℝ] ℝ) W := b157WFiber d
    letI : VectorBundle ℝ (Model 2 →L[ℝ] ℝ) W := b157WVector d
    letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V) := b157VTopology d
    letI : FiberBundle (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VFiber d
    letI : VectorBundle ℝ (Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) V := b157VVector d
    letI : TopologicalSpace (Bundle.TotalSpace (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (fun z => Q z →L[ℝ] V z)) := b157OuterTopology d
    letI : FiberBundle (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (fun z => Q z →L[ℝ] V z) := b157OuterFiber d
    letI : VectorBundle ℝ (Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (fun z => Q z →L[ℝ] V z) := b157OuterVector d
    letI := FiberBundle.chartedSpace (B := Completion.Surface d) (HB := Model 2) (F := Model 2 →L[ℝ] Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ)) (E := fun z => Q z →L[ℝ] V z)
    have h := (metricDerivative_smooth d).contMDiffAt (x := x)
    unfold b157OuterTopology b157OuterFiber at h
    rw [contMDiffAt_hom_bundle] at h
    exact h.2
  have hS : ContMDiffAt (𝓡 2) 𝓘(ℝ,(Model 2 →L[ℝ] ℝ) →L[ℝ] Model 2) ∞ S x := by
    have h := (normalSharp_smooth d).contMDiffAt (x := x)
    rw [contMDiffAt_hom_bundle] at h
    exact h.2
  have hc (i j k : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun z => C z (B i) (B j) (B k)) x :=
    ((hC.clm_apply contMDiffAt_const).clm_apply contMDiffAt_const).clm_apply contMDiffAt_const
  have hd (i k : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ, Model 2 →L[ℝ] ℝ) ∞
      (fun z => finiteColumns ℝ (fun j => C z (B i) (B j) (B k))) x :=
    (finiteColumns ℝ).toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_pi_space.mpr fun j => hc i j k)
  have hv (i k : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2) ∞
      (fun z => (1/2:ℝ) • S z (finiteColumns ℝ (fun j => C z (B i) (B j) (B k)))) x :=
    ((1/2:ℝ) • ContinuousLinearMap.id ℝ (Model 2)).contDiff.comp_contMDiffAt
      (hS.clm_apply (hd i k))
  have hrow (i : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2 →L[ℝ] Model 2) ∞
      (fun z => finiteColumns (Model 2) (fun k =>
        (1/2:ℝ) • S z (finiteColumns ℝ (fun j => C z (B i) (B j) (B k))))) x :=
    (finiteColumns (Model 2)).toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_pi_space.mpr fun k => hv i k)
  have hfull : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2 →L[ℝ] Model 2 →L[ℝ] Model 2) ∞
      (fun z => finiteColumns (Model 2 →L[ℝ] Model 2) (fun i =>
        finiteColumns (Model 2) (fun k =>
          (1/2:ℝ) • S z (finiteColumns ℝ (fun j => C z (B i) (B j) (B k)))))) x :=
    (finiteColumns (Model 2 →L[ℝ] Model 2)).toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_pi_space.mpr fun i => hrow i)
  have heq : A =ᶠ[𝓝 x] (fun z => finiteColumns (Model 2 →L[ℝ] Model 2) (fun i =>
      finiteColumns (Model 2) (fun k =>
        (1/2:ℝ) • S z (finiteColumns ℝ (fun j => C z (B i) (B j) (B k)))))) := by
    have hQ := (trivializationAt (Model 2) Q x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (Model 2) Q x)
    have hT := (trivializationAt (Model 2) T x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (Model 2) T x)
    filter_upwards [hQ, hT] with z hzQ hzT
    have hzchart : z ∈ (chartAt (Model 2) x).source := by simpa [T] using hzT
    have hzA : z ∈ (trivializationAt (Model 2 →L[ℝ] Model 2) (fun z => T z →L[ℝ] Q z) x).baseSet := by
      change z ∈ (trivializationAt (Model 2) T x).baseSet ∩ (trivializationAt (Model 2) Q x).baseSet
      exact ⟨hzT, hzQ⟩
    have hzC : z ∈ (trivializationAt (Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ) (fun z => Q z →L[ℝ] T z →L[ℝ] ℝ) x).baseSet := by
      change z ∈ (trivializationAt (Model 2) Q x).baseSet ∩ ((trivializationAt (Model 2) T x).baseSet ∩ Set.univ)
      exact ⟨hzQ, hzT, Set.mem_univ _⟩
    apply ContinuousLinearMap.coe_injective
    apply B.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply B.ext
    intro k
    let U := (trivializationAt (Model 2) Q x).symmL ℝ z
    let X := (trivializationAt (Model 2) T x).symmL ℝ z (B k)
    let v := (trivializationAt (Model 2) Q x).symm z (B i)
    let L : Q z →L[ℝ] ℝ := ({ toFun := fun w : Q z => metricDerivative d z v w X, map_add' := by intros; simp only [map_add, add_apply], map_smul' := by intros; simp only [map_smul, smul_apply, RingHom.id_apply] } : Q z →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hcoord : (LinearMap.toContinuousLinearMap (B.constr ℝ
        (fun j => metricDerivative d z v ((trivializationAt (Model 2) Q x).symm z (B j)) X))) =
        L.comp U := by
      apply ContinuousLinearMap.coe_injective
      apply B.ext
      intro j
      simp [L, U, Trivialization.symmL_apply, hzQ]
    have hzD : z ∈ (trivializationAt (Model 2 →L[ℝ] ℝ) D x).baseSet := by
      change z ∈ (trivializationAt (Model 2) Q x).baseSet ∩ Set.univ
      exact ⟨hzQ, Set.mem_univ _⟩
    have hdual : (trivializationAt (Model 2 →L[ℝ] ℝ) D x).symm z (L.comp U) = L := by
      have hc : (trivializationAt (Model 2 →L[ℝ] ℝ) D x).continuousLinearMapAt ℝ z L = L.comp U := by
        ext w
        simp [hom_trivializationAt, Bundle.Trivialization.continuousLinearMap_apply,
          Trivialization.continuousLinearMapAt_apply, U, hzQ]
      have hi : (trivializationAt (Model 2 →L[ℝ] ℝ) D x).symmL ℝ z ((trivializationAt (Model 2 →L[ℝ] ℝ) D x).continuousLinearMapAt ℝ z L) = L :=
        (trivializationAt (Model 2 →L[ℝ] ℝ) D x).symmL_continuousLinearMapAt hzD L
      rw [hc, Trivialization.symmL_apply _ hzD] at hi
      exact hi
    simp [A, C, S, B, finiteColumns, ContinuousLinearMap.inCoordinates, hom_trivializationAt,
      Bundle.Trivialization.continuousLinearMap_apply, Trivialization.linearMapAt_apply,
      Trivialization.symmL_apply, hom_trivializationAt_baseSet, normalCorrection_apply,
      finiteColumns_reconstruct, hzQ, hzT, hzA, hzC,
      b157WTopology, b157WFiber, b157WVector, b157VTopology, b157VFiber, b157VVector]
    rw [show trivializationAt (Model 2 →L[ℝ] Model 2) (fun z => T z →L[ℝ] Q z) x =
      (trivializationAt (Model 2) T x).continuousLinearMap (RingHom.id ℝ)
        (trivializationAt (Model 2) Q x) from rfl]
    simp [hom_trivializationAt, Bundle.Trivialization.continuousLinearMap_apply,
      Trivialization.linearMapAt_apply, normalCorrection_apply, hzQ, hzT]
    simp [hzchart, normalCorrection_apply, Bundle.Pretrivialization.continuousLinearMap_symm_apply', hzQ, hzT]
    dsimp [B, X, v] at hcoord
    simp only [EuclideanSpace.basisFun_apply] at hcoord
    rw [hcoord]
    change (trivializationAt (Model 2) Q x ⟨z, normalCorrection d z
      ((trivializationAt (Model 2) Q x).symm z (EuclideanSpace.single i 1))
      ((trivializationAt (Model 2) T x).symmL ℝ z (EuclideanSpace.single k 1))⟩).2 =
      (2:ℝ)⁻¹ • (trivializationAt (Model 2) Q x ⟨z, normalSharp d z
        ((trivializationAt (Model 2 →L[ℝ] ℝ) D x).symm z (L.comp U))⟩).2
    rw [hdual, normalCorrection_apply]
    simpa only [L, v, X, B, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Trivialization.linearMapAt_apply, if_pos hzQ, RingHom.id_apply, one_div] using
      ((trivializationAt (Model 2) Q x).linearMapAt ℝ z).map_smul (1/2:ℝ) (normalSharp d z L)
  rw [contMDiffAt_hom_bundle]
  exact ⟨contMDiffAt_id, hfull.congr_of_eventuallyEq heq⟩

theorem metricNormalConnection_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
CovariantDerivative.ContMDiffCovariantDerivative (metricNormalConnection d) ∞ := by
  intro K d
  exact metricNormalConnection_smooth_of_correction_smooth d (normalCorrection_smooth d)

end KnotHolonomy.ProofExecution20261113.CompletionMetricCompatibleNormalConnection

-- Restore only the named dictionaries used by the original context for appended checks.
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle
open KnotHolonomy.ProofExecution20261113.CompletionMetricCompatibleNormalConnection
run_cmd do let e ← IO.getStderr; e.putStrLn "B157:SOURCE_EOF:NOT_PASS"; e.flush







