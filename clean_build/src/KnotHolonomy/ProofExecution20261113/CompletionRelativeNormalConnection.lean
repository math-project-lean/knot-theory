import KnotHolonomy.ProofExecution20261113.CompletionNormalMetricBackground
import KnotHolonomy.ProofExecution20261113.CompletionNormalMetricSeam
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/- B156 PARTIAL DRAFT: diagnostic-only actual138 subset; no canonical qualification.
   Remaining: local Leibniz and smoothness, background locally finite sum,
   seam connection, cutoff assembly, native end formula, remaining fixed Data/Props. -/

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
namespace KnotHolonomy.ProofExecution20261113.CompletionRelativeNormalConnection
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

run_cmd do let e ← IO.getStderr; e.putStrLn "B156:BEGIN:NOT_PASS"; e.flush

/- Current status: all fixed Data and Prop bodies are candidates; whole-file elaboration, strict audit and qualification are not complete. -/

def chartSectionReadout :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (a : Completion.Surface d) (sigma : ∀ s : Completion.Surface d, Q s), Completion.Surface d → Model 2 :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  fun a sigma s => CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s (sigma s)

def localFlatDerivative :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (a : Completion.Surface d) (sigma : ∀ s : Completion.Surface d, Q s) (s : Completion.Surface d), TangentSpace (𝓡 2) s →L[ℝ] Q s :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  fun a sigma s => (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s)).comp (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a sigma) s)

theorem localQuotientCoordinate_inverse_on :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a s : Completion.Surface d)
    (hs : s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a),
    (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s).inverse =
      (CompletionNormalQuotientLocalFactory.localFiberEquiv d a s hs).symm.toContinuousLinearMap := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a s hs
  rw [CompletionNormalQuotientTrivialization.localQuotientCoordinate, dif_pos hs]
  exact ContinuousLinearMap.inverse_equiv _

def normalSmoothBundle :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ContMDiffVectorBundle ∞ (Model 2)
    (CompletionNormalQuotientTransport.CompletedNormalFiber d) (𝓡 2) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  constructor
  intro e e' he he'
  obtain ⟨a, rfl⟩ := (show e ∈ Set.range
    (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
      MemTrivializationAtlas.out (e := e))
  obtain ⟨b, rfl⟩ := (show e' ∈ Set.range
    (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
      MemTrivializationAtlas.out (e := e'))
  exact CompletionNormalVectorBundle.actualCoordChange_smoothOn d a b

theorem chartSectionReadout_mdifferentiableAt :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (a s : Completion.Surface d) (sigma : ∀ z : Completion.Surface d, Q z),
    s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) s →
    MDifferentiableAt (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a sigma) s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := normalSmoothBundle d
  dsimp only
  intro a s sigma hs hσ
  let e := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  have he : s ∈ e.baseSet := by
    simpa [e, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hs
  have h := (e.mdifferentiableAt_section_iff (𝓡 2) sigma he).mp hσ
  change MDifferentiableAt (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a sigma) s at h
  exact h

theorem localFlat_add :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (a s : Completion.Surface d) (sigma tau : ∀ z : Completion.Surface d, Q z),
    s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) s →
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (tau z)) s →
    localFlatDerivative d a (sigma + tau) s =
      localFlatDerivative d a sigma s + localFlatDerivative d a tau s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro a s sigma tau hs hσ hτ
  have hσ' := chartSectionReadout_mdifferentiableAt d a s sigma hs hσ
  have hτ' := chartSectionReadout_mdifferentiableAt d a s tau hs hτ
  have hr : chartSectionReadout d a (sigma + tau) =
      chartSectionReadout d a sigma + chartSectionReadout d a tau := by
    funext z
    simp [chartSectionReadout, map_add]
  have hd := mvfderiv_add (I := 𝓡 2) hσ' hτ'
  ext X
  have he := congrArg (fun L : TangentSpace (𝓡 2) s →L[ℝ] Model 2 => L X) hd
  have hf := congrArg (ContinuousLinearMap.inverse
    (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s)) he
  rw [ContinuousLinearMap.add_apply, map_add] at hf
  change (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
    (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a sigma + chartSectionReadout d a tau) s X) =
    (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
      (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a sigma) s X) +
    (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
      (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a tau) s X) at hf
  change (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
    (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a (sigma + tau)) s X) =
    (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
      (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a sigma) s X) +
    (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
      (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a tau) s X)
  rw [hr]
  exact hf

theorem localFlat_leibniz :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (a s : Completion.Surface d) (sigma : ∀ z : Completion.Surface d, Q z)
    (g : Completion.Surface d → ℝ),
    s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) s →
    MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) g s →
    localFlatDerivative d a (g • sigma) s =
      g s • localFlatDerivative d a sigma s + (mvfderiv (𝓡 2) g s).smulRight (sigma s) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro a s sigma g hs hσ hg
  have hσ' := chartSectionReadout_mdifferentiableAt d a s sigma hs hσ
  have hr : chartSectionReadout d a (g • sigma) = g • chartSectionReadout d a sigma := by
    funext z
    simp [chartSectionReadout, map_smul]
  have hback : (ContinuousLinearMap.inverse
      (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
      (chartSectionReadout d a sigma s) = sigma s := by
    rw [localQuotientCoordinate_inverse_on d a s hs]
    simp [chartSectionReadout, CompletionNormalQuotientTrivialization.localQuotientCoordinate, hs]
  have hd := mvfderiv_smul (I := 𝓡 2) hg hσ'
  ext X
  have he := congrArg (fun L : TangentSpace (𝓡 2) s →L[ℝ] Model 2 => L X) hd
  have hf := congrArg (ContinuousLinearMap.inverse
    (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s)) he
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul] at hf
  change (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
    (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (g • chartSectionReadout d a sigma) s X) =
    g s • (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
      (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a sigma) s X) +
    (mvfderiv (𝓡 2) g s X) • (ContinuousLinearMap.inverse
      (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s)) (chartSectionReadout d a sigma s) at hf
  change (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
    (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a (g • sigma)) s X) =
    g s • (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s))
      (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a sigma) s X) +
    (mvfderiv (𝓡 2) g s X) • sigma s
  rw [hr, ← hback]
  exact hf

theorem localFlatDerivative_isCovariantDerivativeOn :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ∀ a : Completion.Surface d, IsCovariantDerivativeOn (Model 2) (localFlatDerivative d a) (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro a
  constructor
  · intro sigma tau s hσ hτ hs
    exact localFlat_add d a s sigma tau hs hσ hτ
  · intro sigma g s hσ hg hs
    exact localFlat_leibniz d a s sigma g hs hσ hg

run_cmd do let e ← IO.getStderr; e.putStrLn "B156:LOCAL_FLAT_CONNECTION:NOT_PASS"; e.flush

def backgroundFlatDerivative :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; (∀ s : Completion.Surface d, Q s) → ∀ s : Completion.Surface d, TangentSpace (𝓡 2) s →L[ℝ] Q s :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  fun sigma s => ∑ᶠ a : Completion.Surface d, (CompletionNormalMetricBackground.normalPartition d a s) • localFlatDerivative d a sigma s

theorem seamBaseDerivative_bijective :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (side : Bool) (p : Circle × Completion.SeamTime d), Function.Bijective (mfderiv Completion.surfaceEndModel (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side) p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro side p
  have hi : Function.Injective (mfderiv Completion.surfaceEndModel (𝓡 2)
      (CompletionNormalMetricSeam.seamSurface d side) p) := by
    cases side with
    | false => exact G.innerSurfaceSeam_immersion.mfderiv_injective (by simp) p
    | true => exact G.outerSurfaceSeam_immersion.mfderiv_injective (by simp) p
  have hd : Module.finrank ℝ (TangentSpace Completion.surfaceEndModel p) =
      Module.finrank ℝ (TangentSpace (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side p)) := by
    change Module.finrank ℝ (Model 1 × ℝ) = Module.finrank ℝ (Model 2)
    simp [Model, Module.finrank_prod, finrank_euclideanSpace_fin]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B156:SEAM_BASE_DERIVATIVE:NOT_PASS"; e.flush

def seamBaseDerivative :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (side : Bool) (p : Circle × Completion.SeamTime d), TangentSpace Completion.surfaceEndModel p ≃L[ℝ] TangentSpace (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side p) :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
fun side p => (LinearEquiv.ofBijective (mfderiv Completion.surfaceEndModel (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side) p).toLinearMap (seamBaseDerivative_bijective d side p)).toContinuousLinearEquiv

def seamSectionReadout :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (side : Bool) (sigma : ∀ s : Completion.Surface d, Q s), Circle × Completion.SeamTime d → Model 2 :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
fun side sigma p => (CompletionNormalMetricSeam.seamNormalFrame d side p).symm (sigma (CompletionNormalMetricSeam.seamSurface d side p))

def seamFlatDerivative :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; (∀ s : Completion.Surface d, Q s) → ∀ s : Completion.Surface d, TangentSpace (𝓡 2) s →L[ℝ] Q s :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  fun sigma s => if hs : s ∈ CompletionNormalMetricSeam.seamDomain d then let w := CompletionNormalMetricSeam.seamParameter d ⟨s,hs⟩; let e := CompletionNormalMetricSeam.seamParameter_spec d ⟨s,hs⟩; Eq.mp (congrArg (fun z : Completion.Surface d => TangentSpace (𝓡 2) z →L[ℝ] Q z) e) (((CompletionNormalMetricSeam.seamNormalFrame d w.1 w.2).toContinuousLinearMap.comp (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d w.1 sigma) w.2)).comp (seamBaseDerivative d w.1 w.2).symm.toContinuousLinearMap) else 0

def relativeFlatDerivative :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; (∀ s : Completion.Surface d, Q s) → ∀ s : Completion.Surface d, TangentSpace (𝓡 2) s →L[ℝ] Q s :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
fun sigma s => CompletionNormalMetricSeam.normalCutoff d s • seamFlatDerivative d sigma s + (1-CompletionNormalMetricSeam.normalCutoff d s) • backgroundFlatDerivative d sigma s

theorem chartSectionReadout_full_value :
  @chartSectionReadout = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    fun a sigma s => CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s (sigma s)) := by
  rfl

theorem localFlatDerivative_full_value :
  @localFlatDerivative = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    fun a sigma s => (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s)).comp (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a sigma) s)) := by
  rfl

theorem backgroundFlatDerivative_full_value :
  @backgroundFlatDerivative = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := G.surfaceT2
    letI := G.surfaceSecondCountable
    letI := CompletionNormalFiberBundle.normalFiberBundle d
    letI := CompletionNormalVectorBundle.normalVectorBundle d
    fun sigma s => ∑ᶠ a : Completion.Surface d, (CompletionNormalMetricBackground.normalPartition d a s) • localFlatDerivative d a sigma s) := by
  rfl

theorem seamBaseDerivative_full_value :
  @seamBaseDerivative = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    fun side p => (LinearEquiv.ofBijective (mfderiv Completion.surfaceEndModel (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side) p).toLinearMap (seamBaseDerivative_bijective d side p)).toContinuousLinearEquiv) := by
  rfl

theorem seamSectionReadout_full_value :
  @seamSectionReadout = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    fun side sigma p => (CompletionNormalMetricSeam.seamNormalFrame d side p).symm (sigma (CompletionNormalMetricSeam.seamSurface d side p))) := by
  rfl

theorem seamFlatDerivative_full_value :
  @seamFlatDerivative = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
    fun sigma s => if hs : s ∈ CompletionNormalMetricSeam.seamDomain d then let w := CompletionNormalMetricSeam.seamParameter d ⟨s,hs⟩; let e := CompletionNormalMetricSeam.seamParameter_spec d ⟨s,hs⟩; Eq.mp (congrArg (fun z : Completion.Surface d => TangentSpace (𝓡 2) z →L[ℝ] Q z) e) (((CompletionNormalMetricSeam.seamNormalFrame d w.1 w.2).toContinuousLinearMap.comp (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d w.1 sigma) w.2)).comp (seamBaseDerivative d w.1 w.2).symm.toContinuousLinearMap) else 0) := by
  rfl

theorem relativeFlatDerivative_full_value :
  @relativeFlatDerivative = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    fun sigma s => CompletionNormalMetricSeam.normalCutoff d s • seamFlatDerivative d sigma s + (1-CompletionNormalMetricSeam.normalCutoff d s) • backgroundFlatDerivative d sigma s) := by
  rfl

theorem backgroundFlat_add :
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
    backgroundFlatDerivative d (sigma + tau) s =
      backgroundFlatDerivative d sigma s + backgroundFlatDerivative d tau s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s sigma tau hσ hτ
  let ρ := CompletionNormalMetricBackground.normalPartition d
  have hfin (v : ∀ z : Completion.Surface d,
      CompletionNormalQuotientTransport.CompletedNormalFiber d z) :
      HasFiniteSupport (fun a : Completion.Surface d => ρ a s • localFlatDerivative d a v s) := by
    apply (ρ.locallyFinite.point_finite s).subset
    intro a ha
    change (ρ a) s ≠ 0
    intro hz
    apply ha
    ext X
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, hz, zero_smul, smul_zero]
  change (∑ᶠ a : Completion.Surface d, ρ a s • localFlatDerivative d a (sigma + tau) s) =
    (∑ᶠ a : Completion.Surface d, ρ a s • localFlatDerivative d a sigma s) +
    (∑ᶠ a : Completion.Surface d, ρ a s • localFlatDerivative d a tau s)
  rw [← finsum_add_distrib (hfin sigma) (hfin tau)]
  apply finsum_congr
  intro a
  by_cases hz : ρ a s = 0
  · apply ContinuousLinearMap.ext
    intro X
    simp [hz, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply]
  · have hs : s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a :=
      CompletionNormalMetricBackground.normalPartition_subordinate d a
        (subset_closure (mem_support.mpr hz))
    rw [localFlat_add d a s sigma tau hs hσ hτ, smul_add]

theorem backgroundFlat_leibniz :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (s : Completion.Surface d) (sigma : ∀ z : Completion.Surface d, Q z)
    (g : Completion.Surface d → ℝ),
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) s →
    MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) g s →
    backgroundFlatDerivative d (g • sigma) s =
      g s • backgroundFlatDerivative d sigma s + (mvfderiv (𝓡 2) g s).smulRight (sigma s) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s sigma g hσ hg
  let ρ := CompletionNormalMetricBackground.normalPartition d
  let D := (mvfderiv (𝓡 2) g s).smulRight (sigma s)
  have hleft : HasFiniteSupport (fun a : Completion.Surface d =>
      g s • (ρ a s • localFlatDerivative d a sigma s)) := by
    apply (ρ.locallyFinite.point_finite s).subset
    intro a ha
    change (ρ a) s ≠ 0
    intro hz
    apply ha
    ext X
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, hz, zero_smul, smul_zero]
  have hright : HasFiniteSupport (fun a : Completion.Surface d => ρ a s • D) := by
    apply (ρ.locallyFinite.point_finite s).subset
    intro a ha
    change (ρ a) s ≠ 0
    intro hz
    apply ha
    ext X
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, hz, zero_smul, smul_zero]
  change (∑ᶠ a : Completion.Surface d, ρ a s • localFlatDerivative d a (g • sigma) s) =
    g s • (∑ᶠ a : Completion.Surface d, ρ a s • localFlatDerivative d a sigma s) + D
  calc
    _ = ∑ᶠ a : Completion.Surface d,
        (g s • (ρ a s • localFlatDerivative d a sigma s) + ρ a s • D) := by
      apply finsum_congr
      intro a
      by_cases hz : ρ a s = 0
      · apply ContinuousLinearMap.ext
        intro X
        simp [hz, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply]
      · have hs : s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a :=
          CompletionNormalMetricBackground.normalPartition_subordinate d a
            (subset_closure (mem_support.mpr hz))
        rw [localFlat_leibniz d a s sigma g hs hσ hg, smul_add, smul_comm (ρ a s)]
    _ = (∑ᶠ a : Completion.Surface d, g s • (ρ a s • localFlatDerivative d a sigma s)) +
        (∑ᶠ a : Completion.Surface d, ρ a s • D) := finsum_add_distrib hleft hright
    _ = g s • (∑ᶠ a : Completion.Surface d, ρ a s • localFlatDerivative d a sigma s) +
        ((∑ᶠ a : Completion.Surface d, ρ a s) • D) := by
      rw [smul_finsum]
      congr 1
      exact (finsum_smul' (ρ.locallyFinite.point_finite s) D).symm
    _ = _ := by rw [ρ.sum_eq_one (mem_univ s)]; simp

theorem backgroundFlatDerivative_isCovariantDerivativeOn :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; IsCovariantDerivativeOn (Model 2) (backgroundFlatDerivative d) Set.univ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  constructor
  · intro sigma tau s hσ hτ hs
    exact backgroundFlat_add d s sigma tau hσ hτ
  · intro sigma g s hσ hg hs
    exact backgroundFlat_leibniz d s sigma g hσ hg

run_cmd do let e ← IO.getStderr; e.putStrLn "B156:BACKGROUND_GLOBAL_CONNECTION:NOT_PASS"; e.flush

theorem relativeFlatDerivative_seam_near_ends :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.closedEnds d),
    ∀ sigma : ∀ z : Completion.Surface d, Q z,
      relativeFlatDerivative d sigma s = seamFlatDerivative d sigma s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  filter_upwards [(CompletionNormalMetricSeam.normalCutoff_spec d).2.1] with s hs
  intro sigma
  apply ContinuousLinearMap.ext
  intro X
  simp [relativeFlatDerivative, hs, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]

theorem relativeFlatDerivative_background_off_seam :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.seamDomain d)ᶜ,
    ∀ sigma : ∀ z : Completion.Surface d, Q z,
      relativeFlatDerivative d sigma s = backgroundFlatDerivative d sigma s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  filter_upwards [(CompletionNormalMetricSeam.normalCutoff_spec d).1] with s hs
  intro sigma
  apply ContinuousLinearMap.ext
  intro X
  simp [relativeFlatDerivative, hs, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]

private theorem seamSurface_parameter_injective {K : Representative} (d : ImmersedDisk K) :
    Function.Injective (fun w : Bool × (Circle × Completion.SeamTime d) =>
      CompletionNormalMetricSeam.seamSurface d w.1 w.2) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  cases a <;> cases b
  · have hpq : p = q := (CompletionGeometryAssembly.geometryData d).innerSurfaceSeam_openEmbedding.injective h
    cases hpq; rfl
  · exact False.elim ((Set.disjoint_left.mp (CompletionNormalMetricSeam.seam_ranges_disjoint d)) ⟨q, rfl⟩ ⟨p, h⟩)
  · exact False.elim ((Set.disjoint_left.mp (CompletionNormalMetricSeam.seam_ranges_disjoint d)) ⟨p, rfl⟩ ⟨q, h.symm⟩)
  · have hpq : p = q := (CompletionGeometryAssembly.geometryData d).outerSurfaceSeam_openEmbedding.injective h
    cases hpq; rfl

private theorem seamParameter_actual {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (p : Circle × Completion.SeamTime d)
    (hs : CompletionNormalMetricSeam.seamSurface d side p ∈ CompletionNormalMetricSeam.seamDomain d) :
    CompletionNormalMetricSeam.seamParameter d ⟨CompletionNormalMetricSeam.seamSurface d side p, hs⟩ = (side, p) :=
  seamSurface_parameter_injective d (CompletionNormalMetricSeam.seamParameter_spec d ⟨_, hs⟩)

private theorem seamFlatDerivative_parameter :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (sigma : ∀ s : Completion.Surface d, Q s),
    seamFlatDerivative d sigma (CompletionNormalMetricSeam.seamSurface d side p) =
      (((CompletionNormalMetricSeam.seamNormalFrame d side p).toContinuousLinearMap.comp
        (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d side sigma) p)).comp
        (seamBaseDerivative d side p).symm.toContinuousLinearMap) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro side p sigma
  have hs : CompletionNormalMetricSeam.seamSurface d side p ∈ CompletionNormalMetricSeam.seamDomain d := by
    cases side <;> simp [CompletionNormalMetricSeam.seamSurface, CompletionNormalMetricSeam.seamDomain]
  have hw := seamParameter_actual d side p hs
  unfold seamFlatDerivative
  simp only [dif_pos hs]
  have hg : ∀ (w : Bool × (Circle × Completion.SeamTime d))
      (e : CompletionNormalMetricSeam.seamSurface d w.1 w.2 =
        CompletionNormalMetricSeam.seamSurface d side p), w = (side,p) →
      Eq.mp (congrArg (fun z : Completion.Surface d => TangentSpace (𝓡 2) z →L[ℝ]
        CompletionNormalQuotientTransport.CompletedNormalFiber d z) e)
        (((CompletionNormalMetricSeam.seamNormalFrame d w.1 w.2).toContinuousLinearMap.comp
          (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d w.1 sigma) w.2)).comp
          (seamBaseDerivative d w.1 w.2).symm.toContinuousLinearMap) =
      (((CompletionNormalMetricSeam.seamNormalFrame d side p).toContinuousLinearMap.comp
        (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d side sigma) p)).comp
        (seamBaseDerivative d side p).symm.toContinuousLinearMap) := by
    intro w e he
    subst w
    rfl
  exact hg _ (CompletionNormalMetricSeam.seamParameter_spec d ⟨_, hs⟩) hw

private theorem seamSectionReadout_chart :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  ∀ (side : Bool) (a : Completion.Surface d) (p : Circle × Completion.SeamTime d)
    (sigma : ∀ z : Completion.Surface d, Q z),
    CompletionNormalMetricSeam.seamSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    seamSectionReadout d side sigma p = CompletionNormalMetricSeam.chartSeamInverse d side a p
      (chartSectionReadout d a sigma (CompletionNormalMetricSeam.seamSurface d side p)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro side a p sigma hp
  change _ = (CompletionNormalMetricSeam.chartSeamLift d side a p).inverse _
  rw [CompletionNormalMetricSeam.chartSeamLift_actual d side a p hp,
    ContinuousLinearMap.inverse_equiv]
  simp [seamSectionReadout, chartSectionReadout,
    CompletionNormalQuotientTrivialization.localQuotientCoordinate, hp,
    CompletionNormalMetricSeam.chartSeamFrame]

private theorem seamSectionReadout_mdifferentiableAt :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (sigma : ∀ z : Completion.Surface d, Q z),
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z))
      (CompletionNormalMetricSeam.seamSurface d side p) →
    MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ,Model 2)
      (seamSectionReadout d side sigma) p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro side p sigma hσ
  let a := CompletionNormalMetricSeam.seamSurface d side p
  have hp : CompletionNormalMetricSeam.seamSurface d side p ∈
      CompletionNormalQuotientLocalFactory.localBaseSet d a := by
    exact CompletionNormalQuotientLocalFactory.localBaseSet_self d a
  have hopen : IsOpen ((CompletionNormalMetricSeam.seamSurface d side) ⁻¹'
      CompletionNormalQuotientLocalFactory.localBaseSet d a) :=
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).preimage
      (CompletionNormalMetricSeam.seamSurface_smooth d side).continuous
  have hframe := ((CompletionNormalMetricSeam.chartSeamInverse_smoothOn d side a).contMDiffAt
    (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hread := (chartSectionReadout_mdifferentiableAt d a _ sigma hp hσ).comp p
    ((CompletionNormalMetricSeam.seamSurface_smooth d side).mdifferentiableAt (by simp))
  apply (hframe.clm_apply hread).congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hp] with q hq
  exact seamSectionReadout_chart d side a q sigma hq

private theorem seamFlat_add_parameter :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (sigma tau : ∀ z : Completion.Surface d, Q z),
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) (CompletionNormalMetricSeam.seamSurface d side p) →
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (tau z)) (CompletionNormalMetricSeam.seamSurface d side p) →
    seamFlatDerivative d (sigma + tau) (CompletionNormalMetricSeam.seamSurface d side p) =
      seamFlatDerivative d sigma (CompletionNormalMetricSeam.seamSurface d side p) +
      seamFlatDerivative d tau (CompletionNormalMetricSeam.seamSurface d side p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro side p sigma tau hσ hτ
  have hσ' := seamSectionReadout_mdifferentiableAt d side p sigma hσ
  have hτ' := seamSectionReadout_mdifferentiableAt d side p tau hτ
  have hr : seamSectionReadout d side (sigma + tau) =
      seamSectionReadout d side sigma + seamSectionReadout d side tau := by
    funext z
    simp [seamSectionReadout, map_add]
  have hd := mvfderiv_add (I := Completion.surfaceEndModel) hσ' hτ'
  rw [seamFlatDerivative_parameter, seamFlatDerivative_parameter, seamFlatDerivative_parameter]
  ext X
  let Y := (seamBaseDerivative d side p).symm X
  have he := congrArg (fun L : TangentSpace Completion.surfaceEndModel p →L[ℝ] Model 2 => L Y) hd
  have hf := congrArg (CompletionNormalMetricSeam.seamNormalFrame d side p) he
  rw [ContinuousLinearMap.add_apply, map_add] at hf
  change CompletionNormalMetricSeam.seamNormalFrame d side p
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2)
        (seamSectionReadout d side sigma + seamSectionReadout d side tau) p Y) =
    CompletionNormalMetricSeam.seamNormalFrame d side p
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d side sigma) p Y) +
    CompletionNormalMetricSeam.seamNormalFrame d side p
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d side tau) p Y) at hf
  change CompletionNormalMetricSeam.seamNormalFrame d side p
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d side (sigma + tau)) p Y) =
    CompletionNormalMetricSeam.seamNormalFrame d side p
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d side sigma) p Y) +
    CompletionNormalMetricSeam.seamNormalFrame d side p
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d side tau) p Y)
  rw [hr]
  exact hf

private theorem seamFlat_leibniz_parameter :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (sigma : ∀ z : Completion.Surface d, Q z)
    (g : Completion.Surface d → ℝ),
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) (CompletionNormalMetricSeam.seamSurface d side p) →
    MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) g (CompletionNormalMetricSeam.seamSurface d side p) →
    seamFlatDerivative d (g • sigma) (CompletionNormalMetricSeam.seamSurface d side p) =
      g (CompletionNormalMetricSeam.seamSurface d side p) •
        seamFlatDerivative d sigma (CompletionNormalMetricSeam.seamSurface d side p) +
      (mvfderiv (𝓡 2) g (CompletionNormalMetricSeam.seamSurface d side p)).smulRight
        (sigma (CompletionNormalMetricSeam.seamSurface d side p)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro side p sigma g hσ hg
  let φ := CompletionNormalMetricSeam.seamSurface d side
  have hφ : MDifferentiableAt Completion.surfaceEndModel (𝓡 2) φ p :=
    (CompletionNormalMetricSeam.seamSurface_smooth d side).mdifferentiableAt (by simp)
  have hσ' := seamSectionReadout_mdifferentiableAt d side p sigma hσ
  have hr : seamSectionReadout d side (g • sigma) = (g ∘ φ) • seamSectionReadout d side sigma := by
    funext z
    simp [seamSectionReadout, φ, map_smul]
  have hd := mvfderiv_smul (I := Completion.surfaceEndModel) (hg.comp p hφ) hσ'
  rw [seamFlatDerivative_parameter, seamFlatDerivative_parameter]
  ext X
  let Y := (seamBaseDerivative d side p).symm X
  have hbase : mfderiv Completion.surfaceEndModel (𝓡 2) φ p Y = X := by
    exact (seamBaseDerivative d side p).apply_symm_apply X
  have hchain := mvfderiv_comp_apply p hg hφ Y
  rw [hbase] at hchain
  have he := congrArg (fun L : TangentSpace Completion.surfaceEndModel p →L[ℝ] Model 2 => L Y) hd
  have hf := congrArg (CompletionNormalMetricSeam.seamNormalFrame d side p) he
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul] at hf
  change CompletionNormalMetricSeam.seamNormalFrame d side p
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2)
        ((g ∘ φ) • seamSectionReadout d side sigma) p Y) =
    g (φ p) • CompletionNormalMetricSeam.seamNormalFrame d side p
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d side sigma) p Y) +
    (mvfderiv Completion.surfaceEndModel (g ∘ φ) p Y) •
      CompletionNormalMetricSeam.seamNormalFrame d side p (seamSectionReadout d side sigma p) at hf
  have hframe : CompletionNormalMetricSeam.seamNormalFrame d side p (seamSectionReadout d side sigma p) =
      sigma (φ p) := by simp [seamSectionReadout, φ]
  change CompletionNormalMetricSeam.seamNormalFrame d side p
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d side (g • sigma)) p Y) =
    g (φ p) • CompletionNormalMetricSeam.seamNormalFrame d side p
      (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (seamSectionReadout d side sigma) p Y) +
    (mvfderiv (𝓡 2) g (φ p) X) • sigma (φ p)
  rw [hr, ← hchain, ← hframe]
  exact hf

theorem seamFlatDerivative_isCovariantDerivativeOn :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; IsCovariantDerivativeOn (Model 2) (seamFlatDerivative d) (CompletionNormalMetricSeam.seamDomain d) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  constructor
  · intro sigma tau s hσ hτ hs
    obtain ⟨⟨side,p⟩, hp⟩ := CompletionNormalMetricSeam.seamParameter_exists d ⟨s,hs⟩
    dsimp only at hp
    subst s
    exact seamFlat_add_parameter d side p sigma tau hσ hτ
  · intro sigma g s hσ hg hs
    obtain ⟨⟨side,p⟩, hp⟩ := CompletionNormalMetricSeam.seamParameter_exists d ⟨s,hs⟩
    dsimp only at hp
    subst s
    exact seamFlat_leibniz_parameter d side p sigma g hσ hg

run_cmd do let e ← IO.getStderr; e.putStrLn "B156:SEAM_CONNECTION:NOT_PASS"; e.flush

theorem relativeFlatDerivative_isCovariantDerivativeOn :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; IsCovariantDerivativeOn (Model 2) (relativeFlatDerivative d) Set.univ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  have hseam := seamFlatDerivative_isCovariantDerivativeOn d
  have hback := backgroundFlatDerivative_isCovariantDerivativeOn d
  constructor
  · intro sigma tau s hσ hτ hs
    apply ContinuousLinearMap.ext
    intro X
    by_cases h : s ∈ CompletionNormalMetricSeam.seamDomain d
    · have h0 := congrArg (fun L => L X) (hseam.add hσ hτ h)
      have h1 := congrArg (fun L => L X) (hback.add hσ hτ hs)
      simp only [relativeFlatDerivative, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply] at *
      rw [h0, h1]
      all_goals module
    · have hz : CompletionNormalMetricSeam.normalCutoff d s = 0 :=
        subset_of_mem_nhdsSet (CompletionNormalMetricSeam.normalCutoff_spec d).1 h
      have h1 := congrArg (fun L => L X) (hback.add hσ hτ hs)
      simp only [relativeFlatDerivative, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hz,
        sub_zero, zero_smul, one_smul, zero_add] at *
      exact h1
  · intro sigma g s hσ hg hs
    apply ContinuousLinearMap.ext
    intro X
    by_cases h : s ∈ CompletionNormalMetricSeam.seamDomain d
    · have h0 := congrArg (fun L => L X) (hseam.leibniz hσ hg h)
      have h1 := congrArg (fun L => L X) (hback.leibniz hσ hg hs)
      simp only [relativeFlatDerivative, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply] at *
      rw [h0, h1]
      all_goals module
    · have hz : CompletionNormalMetricSeam.normalCutoff d s = 0 :=
        subset_of_mem_nhdsSet (CompletionNormalMetricSeam.normalCutoff_spec d).1 h
      have h1 := congrArg (fun L => L X) (hback.leibniz hσ hg hs)
      simp only [relativeFlatDerivative, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, hz, sub_zero, zero_smul, one_smul, zero_add] at *
      exact h1

run_cmd do let e ← IO.getStderr; e.putStrLn "B156:RELATIVE_COVARIANT_DERIVATIVE:NOT_PASS"; e.flush

def relativeNormalConnection :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; CovariantDerivative (𝓡 2) (Model 2) Q :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  { toFun := relativeFlatDerivative d, isCovariantDerivativeOnUniv := relativeFlatDerivative_isCovariantDerivativeOn d }

theorem relativeNormalConnection_full_value :
  @relativeNormalConnection = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := G.surfaceT2
    letI := G.surfaceSecondCountable
    letI := CompletionNormalFiberBundle.normalFiberBundle d
    letI := CompletionNormalVectorBundle.normalVectorBundle d
    { toFun := relativeFlatDerivative d, isCovariantDerivativeOnUniv := relativeFlatDerivative_isCovariantDerivativeOn d }) := by
  rfl

theorem relativeNormalConnection_apply :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ∀ (sigma : ∀ s : Completion.Surface d, Q s) (s : Completion.Surface d), relativeNormalConnection d sigma s = relativeFlatDerivative d sigma s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro sigma s
  rfl

theorem relativeNormalConnection_seam_near_ends :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.closedEnds d), ∀ sigma : ∀ z : Completion.Surface d, Q z, relativeNormalConnection d sigma s = seamFlatDerivative d sigma s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  exact relativeFlatDerivative_seam_near_ends d

private theorem surfaceTangentValue_smoothOn :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (f : Completion.Surface d → Model 2) (V : Set (Completion.Surface d)),
    IsOpen V → ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2) ∞ f V →
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, Model 2) ∞
      (fun v : TangentBundle (𝓡 2) (Completion.Surface d) => mvfderiv (𝓡 2) f v.proj v.snd)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) → Completion.Surface d) ⁻¹' V) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro f V hV hf
  have ht := hf.contMDiffOn_tangentMapWithin (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞) hV.uniqueMDiffOn
  have hv := contMDiff_snd_tangentBundle_modelSpace (Model 2) 𝓘(ℝ, Model 2) (n := ∞)
  apply (hv.comp_contMDiffOn ht).congr
  intro v hvV
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f v.proj))
      (mfderiv (𝓡 2) 𝓘(ℝ, Model 2) f v.proj v.snd) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f v.proj))
      (mfderivWithin (𝓡 2) 𝓘(ℝ, Model 2) f V v.proj v.snd)
  rw [mfderivWithin_of_mem_nhds (hV.mem_nhds hvV)]

private theorem localFlatDerivative_smoothOnOpen :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ∀ (a : Completion.Surface d) (V : Set (Completion.Surface d)), IsOpen V → ContMDiffCovariantDerivativeOn (Model 2) ∞ (localFlatDerivative d a) (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ V) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := normalSmoothBundle d
  dsimp only
  intro a V hV
  constructor
  intro sigma hσ
  let U := CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ V
  have hU : IsOpen U := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter hV
  let eQ := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  have hread : ContMDiffOn (𝓡 2) 𝓘(ℝ,Model 2) ∞ (chartSectionReadout d a sigma) U := by
    have hsub : U ⊆ eQ.baseSet := by
      simpa [eQ, U, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using (inter_subset_left : U ⊆ CompletionNormalQuotientLocalFactory.localBaseSet d a)
    have h := (eQ.contMDiffOn_section_iff hU hsub).mp (by simpa using hσ)
    exact h
  have hder := surfaceTangentValue_smoothOn d (chartSectionReadout d a sigma) U hU hread
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  let eT := trivializationAt (Model 2) (TangentSpace (𝓡 2) : Completion.Surface d → Type) x
  let eH := eT.continuousLinearMap (RingHom.id ℝ) eQ
  have hxT : x ∈ eT.baseSet := mem_baseSet_trivializationAt _ _ x
  have hxQ : x ∈ eQ.baseSet := by simpa [eQ, U, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hx.1
  have hxH : x ∈ eH.baseSet := by simpa [eH] using And.intro hxT hxQ
  apply (eH.contMDiffAt_section_iff hxH).2
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hcols : ContMDiffAt (𝓡 2) 𝓘(ℝ,Fin 2 → Model 2) ∞
      (fun z i => mvfderiv (𝓡 2) (chartSectionReadout d a sigma) z (eT.symmL ℝ z (B i))) x := by
    apply contMDiffAt_pi_space.mpr
    intro i
    have hframe : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
        (fun z => Bundle.TotalSpace.mk' (Model 2) z (eT.symmL ℝ z (B i))) x := by
      have hmap : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2))) ∞
          (fun z => Bundle.TotalSpace.mk' ((Model 2) →L[ℝ] (Model 2)) z (eT.symmL ℝ z)) x :=
        eT.contMDiffAt_symmL hxT
      have hconst : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
          (fun z => Bundle.TotalSpace.mk' (Model 2) (E := fun _ : Completion.Surface d => Model 2) z (B i)) x := by
        rw [Bundle.contMDiffAt_section]
        change ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2) ∞ (fun _ : Completion.Surface d => B i) x
        exact contMDiffAt_const
      exact hmap.clm_bundle_apply hconst
    let w : TangentBundle (𝓡 2) (Completion.Surface d) :=
      Bundle.TotalSpace.mk' (Model 2) x (eT.symmL ℝ x (B i))
    have hopenT : IsOpen ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
        Completion.Surface d) ⁻¹' U) := hU.preimage (FiberBundle.continuous_proj _ _)
    have hw : w ∈ ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
        Completion.Surface d) ⁻¹' U) := hx
    have hderAt := (hder w hw).contMDiffAt (hopenT.mem_nhds hw)
    exact hderAt.comp x hframe
  have hcoeff := CompletionNormalVectorBundle.columnAssembly.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hcols
  apply hcoeff.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx, eT.open_baseSet.mem_nhds hxT] with z hz hzT
  have hzQ : z ∈ eQ.baseSet := by
    simpa [eQ, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hz.1
  have hQ (u : CompletionNormalQuotientTransport.CompletedNormalFiber d z) :
      eQ.continuousLinearMapAt ℝ z u =
        CompletionNormalQuotientTrivialization.localQuotientCoordinate d a z u := by
    rw [eQ.continuousLinearMapAt_apply_of_mem ℝ hzQ]
    rfl
  have hrec : CompletionNormalVectorBundle.columnAssembly
      (fun i => mvfderiv (𝓡 2) (chartSectionReadout d a sigma) z (eT.symmL ℝ z (B i))) =
      (mvfderiv (𝓡 2) (chartSectionReadout d a sigma) z).comp (eT.symmL ℝ z) := by
    simpa [B, ContinuousLinearMap.comp_apply] using
      CompletionNormalVectorBundle.columnAssembly_reconstruct
        ((mvfderiv (𝓡 2) (chartSectionReadout d a sigma) z).comp (eT.symmL ℝ z))
  apply ContinuousLinearMap.ext
  intro v
  rw [Bundle.Trivialization.continuousLinearMap_apply]
  change eQ.continuousLinearMapAt ℝ z
      (localFlatDerivative d a sigma z (eT.symmL ℝ z v)) =
    CompletionNormalVectorBundle.columnAssembly
      (fun i => mvfderiv (𝓡 2) (chartSectionReadout d a sigma) z (eT.symmL ℝ z (B i))) v
  rw [hrec, hQ, localFlatDerivative]
  dsimp only
  rw [localQuotientCoordinate_inverse_on d a z hz.1]
  simp [CompletionNormalQuotientTrivialization.localQuotientCoordinate, hz.1,
    ContinuousLinearMap.comp_apply, mvfderiv, NormedSpace.fromTangentSpace, tangentSpaceCastModel]
  change (CompletionNormalQuotientLocalFactory.localFiberEquiv d a z hz.1)
      ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a z hz.1).symm
        (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (chartSectionReadout d a sigma) z (eT.symmL ℝ z v))) = _
  exact (CompletionNormalQuotientLocalFactory.localFiberEquiv d a z hz.1).apply_symm_apply _

theorem localFlatDerivative_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ∀ a : Completion.Surface d, ContMDiffCovariantDerivativeOn (Model 2) ∞ (localFlatDerivative d a) (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := normalSmoothBundle d
  dsimp only
  intro a
  simpa using localFlatDerivative_smoothOnOpen d a Set.univ isOpen_univ

private theorem backgroundFlatDerivative_smoothOnOpen :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ∀ V : Set (Completion.Surface d), IsOpen V → ContMDiffCovariantDerivativeOn (Model 2) ∞ (backgroundFlatDerivative d) V := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := normalSmoothBundle d
  dsimp only
  intro V hV
  constructor
  intro sigma hσ x hx
  apply ContMDiffAt.contMDiffWithinAt
  let ρ := CompletionNormalMetricBackground.normalPartition d
  let E := fun z : Completion.Surface d => TangentSpace (𝓡 2) z →L[ℝ]
    CompletionNormalQuotientTransport.CompletedNormalFiber d z
  let e := trivializationAt ((Model 2) →L[ℝ] (Model 2)) E x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  apply (e.contMDiffAt_section_iff he).2
  let coeff := fun a z => (e (Bundle.TotalSpace.mk' ((Model 2) →L[ℝ] (Model 2)) z
    (localFlatDerivative d a sigma z))).2
  have hsum : ContMDiffAt (𝓡 2) 𝓘(ℝ,(Model 2) →L[ℝ] (Model 2)) ∞
      (fun z => ∑ᶠ a : Completion.Surface d, ρ a z • coeff a z) x := by
    apply ρ.contMDiffAt_finsum
    intro a ha
    have hxa : x ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a :=
      CompletionNormalMetricBackground.normalPartition_subordinate d a ha
    have hUa := ((CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter hV).mem_nhds ⟨hxa,hx⟩
    have hsection := (localFlatDerivative_smoothOnOpen d a V hV).contMDiff (hσ.mono inter_subset_right)
    have hsectionAt := (hsection x ⟨hxa,hx⟩).contMDiffAt hUa
    exact (e.contMDiffAt_section_iff he).1 hsectionAt
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with z hz
  have hfin : HasFiniteSupport (fun a : Completion.Surface d =>
      ρ a z • localFlatDerivative d a sigma z) := by
    apply (ρ.locallyFinite.point_finite z).subset
    intro a ha
    change (ρ a) z ≠ 0
    intro hz0
    apply ha
    ext X
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, hz0, zero_smul, smul_zero]
  change (e (Bundle.TotalSpace.mk' ((Model 2) →L[ℝ] (Model 2)) z
      (∑ᶠ a : Completion.Surface d, ρ a z • localFlatDerivative d a sigma z))).2 = _
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hz]
  change (e.continuousLinearMapAt ℝ z).toAddMonoidHom
      (∑ᶠ a : Completion.Surface d, ρ a z • localFlatDerivative d a sigma z) = _
  rw [(e.continuousLinearMapAt ℝ z).toAddMonoidHom.map_finsum hfin]
  apply finsum_congr
  intro a
  change e.continuousLinearMapAt ℝ z (ρ a z • localFlatDerivative d a sigma z) = _
  rw [map_smul, e.continuousLinearMapAt_apply_of_mem ℝ hz]

theorem backgroundFlatDerivative_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ContMDiffCovariantDerivativeOn (Model 2) ∞ (backgroundFlatDerivative d) Set.univ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := normalSmoothBundle d
  dsimp only
  exact backgroundFlatDerivative_smoothOnOpen d Set.univ isOpen_univ

private theorem seamNormalFrame_positive :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
    Eq.mp (congrArg (fun z : Completion.Surface d => (Model 2) →L[ℝ] Q z)
      (CompletionNormalMetricSeam.seamSurface_positive d side p))
      (CompletionNormalMetricSeam.seamNormalFrame d side
        (p.1, CompletionNormalMetricSeam.positiveToSeam d p.2)).toContinuousLinearMap =
    (CompletionNativeEndNormalMetric.endNormalFrame d side p).toContinuousLinearMap := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro side p
  have hf : (CompletionNormalMetricSeam.seamNormalFrame d side
      (p.1, CompletionNormalMetricSeam.positiveToSeam d p.2)).toContinuousLinearMap =
      CompletionNormalMetricSeam.seamNormalLift d side
        (p.1, CompletionNormalMetricSeam.positiveToSeam d p.2) := by
    ext v
    exact CompletionNormalMetricSeam.seamNormalFrame_apply d side _ v
  have hg : (CompletionNativeEndNormalMetric.endNormalFrame d side p).toContinuousLinearMap =
      CompletionNativeEndNormalMetric.endNormalLift d side p := by
    ext v
    exact CompletionNativeEndNormalMetric.endNormalFrame_apply d side p v
  rw [hf, hg]
  exact CompletionNormalMetricSeam.seamNormalLift_positive d side p

private theorem positiveEnd_mem_closedEnds :
  ∀ {K : Representative} (d : ImmersedDisk K) (side : Bool) (p : Circle × Completion.PositiveTime),
    CompletionNativeEndNormalMetric.endSurface d side p ∈ CompletionNormalMetricSeam.closedEnds d := by
  intro K d side p
  cases side with
  | false =>
    exact ⟨(Completion.innerSourceBoundary d p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
  | true =>
    exact ⟨(Completion.outerSourceBoundary d p.1, Completion.positiveTimeToEndTime p.2), rfl⟩

private theorem relativeNormalConnection_end_eq_seam :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (sigma : ∀ z : Completion.Surface d, Q z),
    relativeNormalConnection d sigma (CompletionNativeEndNormalMetric.endSurface d side p) =
      seamFlatDerivative d sigma (CompletionNativeEndNormalMetric.endSurface d side p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro side p sigma
  exact subset_of_mem_nhdsSet (relativeNormalConnection_seam_near_ends d)
    (positiveEnd_mem_closedEnds d side p) sigma

private theorem seamSectionReadout_smoothAt :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (sigma : ∀ z : Completion.Surface d, Q z),
    ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z))
      (CompletionNormalMetricSeam.seamSurface d side p) →
    ContMDiffAt Completion.surfaceEndModel 𝓘(ℝ,Model 2) ∞
      (seamSectionReadout d side sigma) p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := normalSmoothBundle d
  dsimp only
  intro side p sigma hσ
  let a := CompletionNormalMetricSeam.seamSurface d side p
  let e := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  have hp : CompletionNormalMetricSeam.seamSurface d side p ∈
      CompletionNormalQuotientLocalFactory.localBaseSet d a :=
    CompletionNormalQuotientLocalFactory.localBaseSet_self d a
  have he : CompletionNormalMetricSeam.seamSurface d side p ∈ e.baseSet := by
    simpa [e, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hp
  have hopen : IsOpen ((CompletionNormalMetricSeam.seamSurface d side) ⁻¹'
      CompletionNormalQuotientLocalFactory.localBaseSet d a) :=
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).preimage
      (CompletionNormalMetricSeam.seamSurface_smooth d side).continuous
  have hframe := (CompletionNormalMetricSeam.chartSeamInverse_smoothOn d side a).contMDiffAt
    (hopen.mem_nhds hp)
  have hread := ((e.contMDiffAt_section_iff he).1 hσ).comp p
    (CompletionNormalMetricSeam.seamSurface_smooth d side).contMDiffAt
  apply (hframe.clm_apply hread).congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hp] with q hq
  exact seamSectionReadout_chart d side a q sigma hq

private theorem positiveSeamInclusion_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
    ContMDiff Completion.surfaceEndModel Completion.surfaceEndModel ∞
      (fun p : Circle × Completion.PositiveTime =>
        (p.1, CompletionNormalMetricSeam.positiveToSeam d p.2)) := by
  intro K d
  have ht : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (CompletionNormalMetricSeam.positiveToSeam d) := by
    apply (ContMDiff.subtypeVal_comp_iff (Completion.seamTimeOpen d) _).mp
    change ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (Subtype.val : Completion.PositiveTime → ℝ)
    exact contMDiff_subtype_val (U := Completion.positiveTimeOpen)
  exact contMDiff_fst.prodMk (ht.comp contMDiff_snd)

private theorem seamLocalInverseAt :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
    ∃ ψ : Completion.Surface d → Circle × Completion.SeamTime d,
      ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ ψ
        (CompletionNormalMetricSeam.seamSurface d side p) ∧
      ψ (CompletionNormalMetricSeam.seamSurface d side p) = p ∧
      (CompletionNormalMetricSeam.seamSurface d side ∘ ψ) =ᶠ[𝓝 (CompletionNormalMetricSeam.seamSurface d side p)] id := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro side p
  let φ := CompletionNormalMetricSeam.seamSurface d side
  have hopen : IsOpenEmbedding φ := by
    cases side <;> simp [φ, CompletionNormalMetricSeam.seamSurface,
      G.innerSurfaceSeam_openEmbedding, G.outerSurfaceSeam_openEmbedding]
  have himm : IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ φ := by
    cases side <;> simp [φ, CompletionNormalMetricSeam.seamSurface,
      G.innerSurfaceSeam_immersion, G.outerSurfaceSeam_immersion]
  letI : Nonempty (Circle × Completion.SeamTime d) := ⟨p⟩
  let e := hopen.toOpenPartialHomeomorph φ
  have hr : φ p ∈ Set.range φ := ⟨p, rfl⟩
  have htarget : φ p ∈ e.target := by simpa [e] using hr
  have hright : ∀ x ∈ Set.range φ, φ (e.symm x) = x :=
    fun _ hx => hopen.toOpenPartialHomeomorph_right_inv φ hx
  have hrightEventually : (φ ∘ e.symm) =ᶠ[𝓝 (φ p)] id := by
    filter_upwards [hopen.isOpen_range.mem_nhds hr] with x hx
    exact hright x hx
  have hinverse : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ e.symm (φ p) :=
    (ContMDiffAt.iff_comp_isImmersionAt (himm.isImmersionAt (e.symm (φ p)))).2
      ⟨e.continuousAt_symm htarget, contMDiffAt_id.congr_of_eventuallyEq hrightEventually⟩
  have hleft : e.symm (φ p) = p := hopen.injective (hright (φ p) hr)
  exact ⟨e.symm, hinverse, hleft, hrightEventually⟩

private theorem transportedFrame_inverse {S : Type*} (Q : S → Type*)
    [∀ s, AddCommGroup (Q s)] [∀ s, Module ℝ (Q s)]
    [∀ s, TopologicalSpace (Q s)] [∀ s, IsTopologicalAddGroup (Q s)]
    [∀ s, ContinuousSMul ℝ (Q s)] {s t : S} (e : s = t)
    (F : Model 2 ≃L[ℝ] Q s) (H : Model 2 ≃L[ℝ] Q t)
    (h : Eq.mp (congrArg (fun z => (Model 2) →L[ℝ] Q z) e) F.toContinuousLinearMap = H.toContinuousLinearMap)
    (u : Q t) :
    F.symm (Eq.mp (congrArg Q e.symm) u) = H.symm u := by
  cases e
  have hFH : F = H := by
    ext x
    exact congrArg (fun f : (Model 2) →L[ℝ] Q s => f x) h
  subst H
  rfl

private theorem dependentSection_transport {S : Type*} (Q : S → Type*)
    (sigma : ∀ z, Q z) {s t : S} (e : s = t) :
    Eq.mp (congrArg Q e.symm) (sigma t) = sigma s := by
  cases e
  rfl

private theorem seamReadout_positive :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  ∀ (side : Bool) (sigma : ∀ z : Completion.Surface d, Q z),
    (seamSectionReadout d side sigma ∘ (fun p : Circle × Completion.PositiveTime =>
      (p.1, CompletionNormalMetricSeam.positiveToSeam d p.2))) =
    (fun p => (CompletionNativeEndNormalMetric.endNormalFrame d side p).symm
      (sigma (CompletionNativeEndNormalMetric.endSurface d side p))) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro side sigma
  funext p
  let e := CompletionNormalMetricSeam.seamSurface_positive d side p
  have he : Eq.mp (congrArg (CompletionNormalQuotientTransport.CompletedNormalFiber d) e.symm)
      (sigma (CompletionNativeEndNormalMetric.endSurface d side p)) =
      sigma (CompletionNormalMetricSeam.seamSurface d side (p.1,
        CompletionNormalMetricSeam.positiveToSeam d p.2)) :=
    dependentSection_transport _ sigma e
  have h := transportedFrame_inverse (CompletionNormalQuotientTransport.CompletedNormalFiber d) e
    (CompletionNormalMetricSeam.seamNormalFrame d side (p.1, CompletionNormalMetricSeam.positiveToSeam d p.2))
    (CompletionNativeEndNormalMetric.endNormalFrame d side p) (seamNormalFrame_positive d side p)
    (sigma (CompletionNativeEndNormalMetric.endSurface d side p))
  rw [he] at h
  exact h

private theorem transportDependent_apply {S : Type*} (V W : S → Type*)
    (A : ∀ z, V z → W z) {s t : S} (e : s = t) (v : V s) :
    Eq.mp (congrArg W e) (A s v) = A t (Eq.mp (congrArg V e) v) := by
  cases e
  rfl

private theorem transportedFrame_apply {S : Type*} (Q : S → Type*)
    [∀ s, AddCommGroup (Q s)] [∀ s, Module ℝ (Q s)]
    [∀ s, TopologicalSpace (Q s)] [∀ s, IsTopologicalAddGroup (Q s)]
    [∀ s, ContinuousSMul ℝ (Q s)] {s t : S} (e : s = t)
    (F : Model 2 ≃L[ℝ] Q s) (H : Model 2 ≃L[ℝ] Q t)
    (h : Eq.mp (congrArg (fun z => (Model 2) →L[ℝ] Q z) e) F.toContinuousLinearMap = H.toContinuousLinearMap)
    (v : Model 2) : Eq.mp (congrArg Q e) (F v) = H v := by
  cases e
  exact congrArg (fun f : (Model 2) →L[ℝ] Q s => f v) h

private theorem transportFunctionValue {A S : Type*} (T : S → Type*) (p : A)
    (D : ∀ f : A → S, T (f p)) (f g : A → S) (h : f = g) :
    Eq.mp (congrArg T (congrFun h p)) (D f) = D g := by
  cases h
  rfl

theorem relativeNormalConnection_end_formula :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (sigma : ∀ s : Completion.Surface d, Q s), MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) (fun s => Bundle.TotalSpace.mk' (Model 2) s (sigma s)) (CompletionNativeEndNormalMetric.endSurface d side p) → ∀ X : TangentSpace Completion.surfaceEndModel p, relativeNormalConnection d sigma (CompletionNativeEndNormalMetric.endSurface d side p) (mfderiv Completion.surfaceEndModel (𝓡 2) (CompletionNativeEndNormalMetric.endSurface d side) p X) = CompletionNativeEndNormalMetric.endNormalFrame d side p (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) (fun z => (CompletionNativeEndNormalMetric.endNormalFrame d side z).symm (sigma (CompletionNativeEndNormalMetric.endSurface d side z))) p X) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro side p sigma hσ X
  let i := fun z : Circle × Completion.PositiveTime =>
    (z.1, CompletionNormalMetricSeam.positiveToSeam d z.2)
  let φ := CompletionNormalMetricSeam.seamSurface d side
  let f := seamSectionReadout d side sigma
  have hi : MDifferentiableAt Completion.surfaceEndModel Completion.surfaceEndModel i p :=
    (positiveSeamInclusion_smooth d).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt Completion.surfaceEndModel (𝓡 2) φ (i p) :=
    (CompletionNormalMetricSeam.seamSurface_smooth d side).mdifferentiableAt (by simp)
  have hsurface : φ ∘ i = CompletionNativeEndNormalMetric.endSurface d side := by
    funext z
    exact CompletionNormalMetricSeam.seamSurface_positive d side z
  have hσ' : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun s => Bundle.TotalSpace.mk' (Model 2) s (sigma s)) (φ (i p)) := by
    rw [show φ (i p) = CompletionNativeEndNormalMetric.endSurface d side p from
      CompletionNormalMetricSeam.seamSurface_positive d side p]
    exact hσ
  have hf : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ,Model 2) f (i p) :=
    seamSectionReadout_mdifferentiableAt d side (i p) sigma hσ'
  have hread : f ∘ i = (fun z => (CompletionNativeEndNormalMetric.endNormalFrame d side z).symm
      (sigma (CompletionNativeEndNormalMetric.endSurface d side z))) :=
    seamReadout_positive d side sigma
  have hD := mfderiv_comp_apply p hφ hi X
  have hR := mfderiv_comp_apply p hf hi X
  rw [hread] at hR
  have hframe := transportedFrame_apply (CompletionNormalQuotientTransport.CompletedNormalFiber d)
    (CompletionNormalMetricSeam.seamSurface_positive d side p)
    (CompletionNormalMetricSeam.seamNormalFrame d side (i p))
    (CompletionNativeEndNormalMetric.endNormalFrame d side p)
    (seamNormalFrame_positive d side p)
    (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) f (i p)
      (mfderiv Completion.surfaceEndModel Completion.surfaceEndModel i p X))
  let e := CompletionNormalMetricSeam.seamSurface_positive d side p
  let v := mfderiv Completion.surfaceEndModel (𝓡 2) φ (i p)
    (mfderiv Completion.surfaceEndModel Completion.surfaceEndModel i p X)
  have htransport := transportDependent_apply (TangentSpace (𝓡 2))
    (CompletionNormalQuotientTransport.CompletedNormalFiber d)
    (fun z => seamFlatDerivative d sigma z) e v
  have hlocal := seamFlatDerivative_parameter d side (i p) sigma
  have hinv : (seamBaseDerivative d side (i p)).symm v =
      mfderiv Completion.surfaceEndModel Completion.surfaceEndModel i p X := by
    change (seamBaseDerivative d side (i p)).symm
      ((seamBaseDerivative d side (i p)) (mfderiv Completion.surfaceEndModel Completion.surfaceEndModel i p X)) = _
    exact (seamBaseDerivative d side (i p)).symm_apply_apply _
  rw [hlocal] at htransport
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hinv] at htransport
  have hcastD : Eq.mp (congrArg (TangentSpace (𝓡 2)) e) v =
      mfderiv Completion.surfaceEndModel (𝓡 2)
        (CompletionNativeEndNormalMetric.endSurface d side) p X := by
    have hc := congrArg (fun w => Eq.mp (congrArg (TangentSpace (𝓡 2)) e) w) hD
    have ht := transportFunctionValue (TangentSpace (𝓡 2)) p
      (fun f => mfderiv Completion.surfaceEndModel (𝓡 2) f p X)
      (φ ∘ i) (CompletionNativeEndNormalMetric.endSurface d side) hsurface
    exact hc.symm.trans ht
  rw [hcastD] at htransport
  change Eq.mp (congrArg (CompletionNormalQuotientTransport.CompletedNormalFiber d) e)
      (CompletionNormalMetricSeam.seamNormalFrame d side (i p)
        (mfderiv Completion.surfaceEndModel 𝓘(ℝ,Model 2) f (i p)
          (mfderiv Completion.surfaceEndModel Completion.surfaceEndModel i p X))) = _ at htransport
  rw [relativeNormalConnection_end_eq_seam]
  rw [← htransport, hframe, hR]

run_cmd do let e ← IO.getStderr; e.putStrLn "B156:ACTUAL_END_FORMULA:NOT_PASS"; e.flush

private theorem seamLocalInverseOn :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
    ∃ ψ : Completion.Surface d → Circle × Completion.SeamTime d,
      ContMDiffOn (𝓡 2) Completion.surfaceEndModel ∞ ψ
        (Set.range (CompletionNormalMetricSeam.seamSurface d side)) ∧
      ψ (CompletionNormalMetricSeam.seamSurface d side p) = p ∧
      ∀ z ∈ Set.range (CompletionNormalMetricSeam.seamSurface d side),
        CompletionNormalMetricSeam.seamSurface d side (ψ z) = z := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro side p
  let φ := CompletionNormalMetricSeam.seamSurface d side
  have hopen : IsOpenEmbedding φ := by
    cases side <;> simp [φ, CompletionNormalMetricSeam.seamSurface,
      G.innerSurfaceSeam_openEmbedding, G.outerSurfaceSeam_openEmbedding]
  have himm : IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ φ := by
    cases side <;> simp [φ, CompletionNormalMetricSeam.seamSurface,
      G.innerSurfaceSeam_immersion, G.outerSurfaceSeam_immersion]
  letI : Nonempty (Circle × Completion.SeamTime d) := ⟨p⟩
  let e := hopen.toOpenPartialHomeomorph φ
  have hright : ∀ z ∈ Set.range φ, φ (e.symm z) = z :=
    fun _ hz => hopen.toOpenPartialHomeomorph_right_inv φ hz
  have hsmooth : ContMDiffOn (𝓡 2) Completion.surfaceEndModel ∞ e.symm (Set.range φ) := by
    intro z hz
    have htarget : z ∈ e.target := by simpa [e] using hz
    have hevent : (φ ∘ e.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [hopen.isOpen_range.mem_nhds hz] with w hw
      exact hright w hw
    have hψ : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ e.symm z :=
      (ContMDiffAt.iff_comp_isImmersionAt (himm.isImmersionAt (e.symm z))).2
        ⟨e.continuousAt_symm htarget, contMDiffAt_id.congr_of_eventuallyEq hevent⟩
    exact hψ.contMDiffWithinAt
  have hleft : e.symm (φ p) = p := hopen.injective (hright (φ p) ⟨p,rfl⟩)
  exact ⟨e.symm, hsmooth, hleft, hright⟩

private theorem seamLocalInverse_derivative :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (side : Bool) (p : Circle × Completion.SeamTime d)
    (ψ : Completion.Surface d → Circle × Completion.SeamTime d),
    MDifferentiableAt (𝓡 2) Completion.surfaceEndModel ψ
      (CompletionNormalMetricSeam.seamSurface d side p) →
    ψ (CompletionNormalMetricSeam.seamSurface d side p) = p →
    (CompletionNormalMetricSeam.seamSurface d side ∘ ψ) =ᶠ[𝓝 (CompletionNormalMetricSeam.seamSurface d side p)] id →
    mfderiv (𝓡 2) Completion.surfaceEndModel ψ
      (CompletionNormalMetricSeam.seamSurface d side p) =
      (seamBaseDerivative d side p).symm.toContinuousLinearMap := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro side p ψ hψ hp hr
  have hφ : MDifferentiableAt Completion.surfaceEndModel (𝓡 2)
      (CompletionNormalMetricSeam.seamSurface d side) p :=
    (CompletionNormalMetricSeam.seamSurface_smooth d side).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (CompletionNormalMetricSeam.seamSurface d side p) (by simpa [hp] using hφ) hψ
  have hid := hr.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 2)
  apply ContinuousLinearMap.ext
  intro X
  apply (seamBaseDerivative d side p).injective
  have hpder := mfderiv_comp_apply_of_eq (CompletionNormalMetricSeam.seamSurface d side p) hφ hψ hp X
  have hip := congrArg (fun L => L X) hid
  change (mfderiv Completion.surfaceEndModel (𝓡 2)
      (CompletionNormalMetricSeam.seamSurface d side) p)
      (mfderiv (𝓡 2) Completion.surfaceEndModel ψ
        (CompletionNormalMetricSeam.seamSurface d side p) X) =
    (seamBaseDerivative d side p) ((seamBaseDerivative d side p).symm X)
  rw [(seamBaseDerivative d side p).apply_symm_apply]
  have hfinal := hpder.symm.trans hip
  simp only [Function.comp_apply] at hfinal
  rw [hp] at hfinal
  simp only [mfderiv_id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hfinal
  change _ = X at hfinal
  exact hfinal

private theorem framePointwiseFactor {A B C D : Type*}
    (L : A → D) (F : C → D) (f : B → C) (j inv : A → B) (K : A → C)
    (hL : ∀ x, L x = F (f (inv x))) (hK : ∀ x, K x = f (j x))
    (hi : ∀ x, j x = inv x) (x : A) : L x = F (K x) := by
  exact (hL x).trans (congrArg F (((congrArg f (hi x)).symm).trans (hK x).symm))

private theorem seamFlatDerivative_localFrame :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
  ∀ (side : Bool) (p : Circle × Completion.SeamTime d)
    (sigma : ∀ z : Completion.Surface d, Q z)
    (ψ : Completion.Surface d → Circle × Completion.SeamTime d),
    MDifferentiableAt (𝓡 2) Completion.surfaceEndModel ψ
      (CompletionNormalMetricSeam.seamSurface d side p) →
    ψ (CompletionNormalMetricSeam.seamSurface d side p) = p →
    (CompletionNormalMetricSeam.seamSurface d side ∘ ψ) =ᶠ[𝓝 (CompletionNormalMetricSeam.seamSurface d side p)] id →
    MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ,Model 2)
      (seamSectionReadout d side sigma) p →
    ∀ X : TangentSpace (𝓡 2) (CompletionNormalMetricSeam.seamSurface d side p),
      seamFlatDerivative d sigma (CompletionNormalMetricSeam.seamSurface d side p) X =
        CompletionNormalMetricSeam.seamNormalFrame d side p
          (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (seamSectionReadout d side sigma ∘ ψ)
            (CompletionNormalMetricSeam.seamSurface d side p) X) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro side p sigma ψ hψ hp hr hread X
  let L := fun X => seamFlatDerivative d sigma (CompletionNormalMetricSeam.seamSurface d side p) X
  let F := CompletionNormalMetricSeam.seamNormalFrame d side p
  let f := mvfderiv Completion.surfaceEndModel (seamSectionReadout d side sigma) p
  let j := mfderiv (𝓡 2) Completion.surfaceEndModel ψ
    (CompletionNormalMetricSeam.seamSurface d side p)
  let inv := (seamBaseDerivative d side p).symm
  let K := mvfderiv (𝓡 2) (seamSectionReadout d side sigma ∘ ψ)
    (CompletionNormalMetricSeam.seamSurface d side p)
  have hL : ∀ Y, L Y = F (f (inv Y)) := by
    intro Y
    have hpoint := congrArg (fun M => M Y) (seamFlatDerivative_parameter d side p sigma)
    exact hpoint
  have hK : ∀ Y, K Y = f (j Y) := by
    intro Y
    exact mvfderiv_comp_apply_of_eq (CompletionNormalMetricSeam.seamSurface d side p) hread hψ hp Y
  have hi : ∀ Y, j Y = inv Y := by
    intro Y
    exact congrArg (fun M => M Y) (seamLocalInverse_derivative d side p ψ hψ hp hr)
  exact framePointwiseFactor L F f j inv K hL hK hi X


private theorem transportCoordinate_pointwise {S M : Type*} (T Q : S → Type*)
    {s t : S} (e : s = t) (L : ∀ z, T z → Q z) (A : ∀ z, T z → M)
    (C : ∀ z, Q z → M) (F : M → Q s) (B : M → M)
    (hL : ∀ x, L s x = F (A s x)) (hCF : ∀ m, C s (F m) = B m)
    (v : T t) : C t (L t v) = B (A t v) := by
  cases e
  rw [hL, hCF]

theorem seamFlatDerivative_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ContMDiffCovariantDerivativeOn (Model 2) ∞ (seamFlatDerivative d) (CompletionNormalMetricSeam.seamDomain d) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := normalSmoothBundle d
  dsimp only
  constructor
  intro sigma hσ x hx
  obtain ⟨⟨side,p⟩, hp⟩ := CompletionNormalMetricSeam.seamParameter_exists d ⟨x,hx⟩
  dsimp only at hp
  subst x
  let φ := CompletionNormalMetricSeam.seamSurface d side
  let U := Set.range φ
  have hopen : IsOpen U := by
    cases side <;> simp [U, φ, CompletionNormalMetricSeam.seamSurface,
      G.innerSurfaceSeam_openEmbedding.isOpen_range, G.outerSurfaceSeam_openEmbedding.isOpen_range]
  have hxU : φ p ∈ U := ⟨p,rfl⟩
  have hUdomain : U ⊆ CompletionNormalMetricSeam.seamDomain d := by
    cases side <;> simp [U, φ, CompletionNormalMetricSeam.seamSurface,
      CompletionNormalMetricSeam.seamDomain, Set.range_subset_iff]
  obtain ⟨ψ,hψ,hleft,hright⟩ := seamLocalInverseOn d side p
  let a := φ p
  let eQ := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  let eT := trivializationAt (Model 2) (TangentSpace (𝓡 2) : Completion.Surface d → Type) a
  let eH := eT.continuousLinearMap (RingHom.id ℝ) eQ
  have ha : a ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a :=
    CompletionNormalQuotientLocalFactory.localBaseSet_self d a
  have haQ : a ∈ eQ.baseSet := by
    simpa [eQ, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using ha
  have haT : a ∈ eT.baseSet := mem_baseSet_trivializationAt _ _ a
  have haH : a ∈ eH.baseSet := by simpa [eH] using And.intro haT haQ
  have hψAt : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ ψ a :=
    (hψ a hxU).contMDiffAt (hopen.mem_nhds hxU)
  have hσAt : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun z => Bundle.TotalSpace.mk' (Model 2) z (sigma z)) a := by
    exact ((hσ a hx).contMDiffAt ((CompletionNormalMetricSeam.seamDomain_open d).mem_nhds hx)).of_le (by simp)
  have hreadAt := seamSectionReadout_smoothAt d side p sigma hσAt
  have hreadAt' : ContMDiffAt Completion.surfaceEndModel 𝓘(ℝ,Model 2) ∞
      (seamSectionReadout d side sigma) (ψ a) := by simpa only [a, φ, hleft] using hreadAt
  have hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2) ∞ (seamSectionReadout d side sigma ∘ ψ) a :=
    hreadAt'.comp a hψAt
  have hder := hf.mfderiv_const (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hpre : IsOpen (φ ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) :=
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).preimage
      (CompletionNormalMetricSeam.seamSurface_smooth d side).continuous
  have hframe0 := (CompletionNormalMetricSeam.chartSeamLift_smoothOn d side a).contMDiffAt
    (hpre.mem_nhds ha)
  have hframeAt : ContMDiffAt Completion.surfaceEndModel 𝓘(ℝ,(Model 2) →L[ℝ] (Model 2)) ∞
      (CompletionNormalMetricSeam.chartSeamLift d side a) (ψ a) := by
    simpa only [a, φ, hleft] using hframe0
  have hframe := hframeAt.comp a hψAt
  have hcoeff := hframe.clm_comp hder
  apply ContMDiffAt.contMDiffWithinAt
  apply (eH.contMDiffAt_section_iff haH).2
  apply hcoeff.congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hxU,
      (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).mem_nhds ha,
      eT.open_baseSet.mem_nhds haT] with z hzU hzQ hzT
  have hψz : MDifferentiableAt (𝓡 2) Completion.surfaceEndModel ψ z :=
    ((hψ z hzU).contMDiffAt (hopen.mem_nhds hzU)).mdifferentiableAt (by simp)
  have hrightz : (φ ∘ ψ) =ᶠ[𝓝 z] id := by
    filter_upwards [hopen.mem_nhds hzU] with w hw
    exact hright w hw
  have hzEq : φ (ψ z) = z := hright z hzU
  have hσz : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun y => Bundle.TotalSpace.mk' (Model 2) y (sigma y)) z :=
    ((hσ z (hUdomain hzU)).contMDiffAt
      ((CompletionNormalMetricSeam.seamDomain_open d).mem_nhds (hUdomain hzU))).mdifferentiableAt (by simp)
  have hreadz : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ,Model 2)
      (seamSectionReadout d side sigma) (ψ z) := by
    apply seamSectionReadout_mdifferentiableAt d side (ψ z) sigma
    simpa [φ, hzEq] using hσz
  have hleftz : ψ (φ (ψ z)) = ψ z := by rw [hzEq]
  have hlocal := seamFlatDerivative_localFrame d side (ψ z) sigma ψ (by simpa [φ,hzEq] using hψz)
    hleftz (by simpa [φ,hzEq] using hrightz) hreadz
  have hzQ' : CompletionNormalMetricSeam.seamSurface d side (ψ z) ∈
      CompletionNormalQuotientLocalFactory.localBaseSet d a := by simpa [φ, hzEq] using hzQ
  have hframez := CompletionNormalMetricSeam.chartSeamLift_actual d side a (ψ z) hzQ'
  have hQ (u : CompletionNormalQuotientTransport.CompletedNormalFiber d z) :
      eQ.continuousLinearMapAt ℝ z u =
        CompletionNormalQuotientTrivialization.localQuotientCoordinate d a z u := by
    have hzQbase : z ∈ eQ.baseSet := by
      simpa [eQ, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hzQ
    rw [eQ.continuousLinearMapAt_apply_of_mem ℝ hzQbase]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  rw [Bundle.Trivialization.continuousLinearMap_apply]
  change eQ.continuousLinearMapAt ℝ z
      (seamFlatDerivative d sigma z (eT.symmL ℝ z v)) = _
  rw [hQ]
  have halgebra := transportCoordinate_pointwise
    (TangentSpace (𝓡 2)) (CompletionNormalQuotientTransport.CompletedNormalFiber d) hzEq
    (fun w => seamFlatDerivative d sigma w)
    (fun w X => mvfderiv (𝓡 2) (seamSectionReadout d side sigma ∘ ψ) w X)
    (fun w u => CompletionNormalQuotientTrivialization.localQuotientCoordinate d a w u)
    (CompletionNormalMetricSeam.seamNormalFrame d side (ψ z))
    (CompletionNormalMetricSeam.chartSeamLift d side a (ψ z))
    (by intro X; exact hlocal X)
    (by intro w; rw [hframez]; simp [φ, CompletionNormalMetricSeam.chartSeamFrame,
      CompletionNormalQuotientTrivialization.localQuotientCoordinate, hzQ'])
    (eT.symmL ℝ z v)
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, Function.comp_apply,
    id_eq, TangentBundle.continuousLinearMapAt_model_space, ContinuousLinearMap.comp_apply, one_apply]
  change _ = CompletionNormalMetricSeam.chartSeamLift d side a (ψ z)
    ((mvfderiv (𝓡 2) (seamSectionReadout d side sigma ∘ ψ) z) (eT.symmL ℝ z v))
  exact halgebra


theorem relativeNormalConnection_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; CovariantDerivative.ContMDiffCovariantDerivative (relativeNormalConnection d) ∞ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := normalSmoothBundle d
  dsimp only
  constructor
  constructor
  intro sigma hσ x hx
  by_cases h : x ∈ CompletionNormalMetricSeam.seamDomain d
  · let W := fun z : Completion.Surface d => TangentSpace (𝓡 2) z →L[ℝ]
      CompletionNormalQuotientTransport.CompletedNormalFiber d z
    let U := CompletionNormalMetricSeam.seamDomain d
    let χ := fun z : Completion.Surface d => CompletionNormalMetricSeam.normalCutoff d z
    let A : ∀ z, W z := fun z => seamFlatDerivative d sigma z
    let B : ∀ z, W z := fun z => backgroundFlatDerivative d sigma z
    have hχ : ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞ χ U :=
      (CompletionNormalMetricSeam.normalCutoff d).contMDiff.contMDiffOn
    have hsea := (seamFlatDerivative_smooth d).contMDiff (hσ.mono (subset_univ _))
    have hback := (backgroundFlatDerivative_smoothOnOpen d U
      (CompletionNormalMetricSeam.seamDomain_open d)).contMDiff (hσ.mono (subset_univ _))
    have hs := hsea x h
    have hb := hback x h
    apply ContMDiffAt.contMDiffWithinAt
    apply ContMDiffWithinAt.contMDiffAt _
      ((CompletionNormalMetricSeam.seamDomain_open d).mem_nhds h)
    change ContMDiffWithinAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2))) ∞
      (fun z => Bundle.TotalSpace.mk' ((Model 2) →L[ℝ] (Model 2)) (E := W) z
        (relativeFlatDerivative d sigma z)) U x
    rw [Bundle.contMDiffWithinAt_section] at hs hb ⊢
    let e := trivializationAt ((Model 2) →L[ℝ] (Model 2)) W x
    have hone : ContMDiffWithinAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun _ : Completion.Surface d => (1 : ℝ)) U x := contMDiffWithinAt_const
    have hm := ((hχ x h).smul hs).add ((hone.sub (hχ x h)).smul hb)
    refine hm.congr_of_eventuallyEq ?_ ?_
    · apply eventually_of_mem (U := e.baseSet ∩ U)
      · exact inter_mem (mem_nhdsWithin_of_mem_nhds (e.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ x))) self_mem_nhdsWithin
      · intro z hz
        simp only [relativeFlatDerivative]
        change (e ⟨z, χ z • A z + (1 - χ z) • B z⟩).2 = _
        rw [(e.linear ℝ hz.1).1, (e.linear ℝ hz.1).2,
          (e.linear ℝ hz.1).2]
        rfl
    · simp only [relativeFlatDerivative]
      change (e ⟨x, χ x • A x + (1 - χ x) • B x⟩).2 = _
      rw [(e.linear ℝ (mem_baseSet_trivializationAt _ _ x)).1,
        (e.linear ℝ (mem_baseSet_trivializationAt _ _ x)).2,
        (e.linear ℝ (mem_baseSet_trivializationAt _ _ x)).2]
      rfl
  · have hevent : ∀ᶠ z in 𝓝 x,
        ∀ sigma : ∀ y : Completion.Surface d,
          CompletionNormalQuotientTransport.CompletedNormalFiber d y,
        relativeFlatDerivative d sigma z = backgroundFlatDerivative d sigma z :=
      (eventually_nhdsSet_iff_forall.mp (relativeFlatDerivative_background_off_seam d)) x h
    have hback := (backgroundFlatDerivative_smooth d).contMDiff hσ
    have hbackAt := (hback x (mem_univ x)).contMDiffAt (by simp)
    apply ContMDiffAt.contMDiffWithinAt
    apply hbackAt.congr_of_eventuallyEq
    filter_upwards [hevent] with z hz
    change Bundle.TotalSpace.mk' ((Model 2) →L[ℝ] (Model 2)) (E := fun z => TangentSpace (𝓡 2) z →L[ℝ] CompletionNormalQuotientTransport.CompletedNormalFiber d z) z (relativeFlatDerivative d sigma z) =
      Bundle.TotalSpace.mk' ((Model 2) →L[ℝ] (Model 2)) (E := fun z => TangentSpace (𝓡 2) z →L[ℝ] CompletionNormalQuotientTransport.CompletedNormalFiber d z) z (backgroundFlatDerivative d sigma z)
    rw [hz sigma]


run_cmd do let e ← IO.getStderr; e.putStrLn "B156:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionRelativeNormalConnection
attribute [local instance] KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalRegularity.ambientFiberBundle

attribute [local instance] Classical.propDecidable
