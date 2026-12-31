import KnotHolonomy.ProofExecution20261113.CompletionInducedNormalAreaCore
import KnotHolonomy.ProofExecution20261113.CompletionNativeEndNormalMetric
import KnotHolonomy.ProofExecution20261113.CompletionNormalVectorBundle
import KnotHolonomy.ProofExecution20261113.CompletionRelativeNormalMetric
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- B165 NONNATIVE SUBSET DIAGNOSTIC ONLY: native determinant/spec excluded. -/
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
namespace KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle
run_cmd do let e ← IO.getStderr; e.putStrLn "B165:BEGIN:NOT_PASS"; e.flush

def gsResidual :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a p : Completion.Surface d), CompletionNormalQuotientTransport.CompletedNormalFiber d p :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a p =>
let h := CompletionRelativeNormalMetric.relativeInnerCLM d p;
let v0 := CompletionInducedNormalArea.rawNormalFrame d a 0 p; let v1 := CompletionInducedNormalArea.rawNormalFrame d a 1 p;
v1 - (h v0 v1 / h v0 v0) • v0

private theorem gsResidual_whole_value :
@gsResidual = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a p =>
let h := CompletionRelativeNormalMetric.relativeInnerCLM d p;
let v0 := CompletionInducedNormalArea.rawNormalFrame d a 0 p; let v1 := CompletionInducedNormalArea.rawNormalFrame d a 1 p;
v1 - (h v0 v1 / h v0 v0) • v0) := by rfl

def gsUnit0 :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a p : Completion.Surface d), CompletionNormalQuotientTransport.CompletedNormalFiber d p :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a p =>
let h := CompletionRelativeNormalMetric.relativeInnerCLM d p;
let v0 := CompletionInducedNormalArea.rawNormalFrame d a 0 p;
(Real.sqrt (h v0 v0))⁻¹ • v0

private theorem gsUnit0_whole_value :
@gsUnit0 = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a p =>
let h := CompletionRelativeNormalMetric.relativeInnerCLM d p;
let v0 := CompletionInducedNormalArea.rawNormalFrame d a 0 p;
(Real.sqrt (h v0 v0))⁻¹ • v0) := by rfl

def gsUnit1 :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a p : Completion.Surface d), CompletionNormalQuotientTransport.CompletedNormalFiber d p :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a p =>
let h := CompletionRelativeNormalMetric.relativeInnerCLM d p;
let r := gsResidual d a p;
(Real.sqrt (h r r))⁻¹ • r

private theorem gsUnit1_whole_value :
@gsUnit1 = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a p =>
let h := CompletionRelativeNormalMetric.relativeInnerCLM d p;
let r := gsResidual d a p;
(Real.sqrt (h r r))⁻¹ • r) := by rfl

def orientedNormalFrame :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a : Completion.Surface d) (i : Fin 2) (p : Completion.Surface d), CompletionNormalQuotientTransport.CompletedNormalFiber d p :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a i p =>
let w0 := gsUnit0 d a p; let w1 := gsUnit1 d a p;
if i = 0 then w0 else
 (if 0 < CompletionInducedNormalArea.normalArea d p w0 w1 then (1 : ℝ) else -1) • w1

private theorem orientedNormalFrame_whole_value :
@orientedNormalFrame = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a i p =>
let w0 := gsUnit0 d a p; let w1 := gsUnit1 d a p;
if i = 0 then w0 else
 (if 0 < CompletionInducedNormalArea.normalArea d p w0 w1 then (1 : ℝ) else -1) • w1) := by rfl

def surfaceChart :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ a : Completion.Surface d, OpenPartialHomeomorph (Model 2) (Completion.Surface d) :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a => (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).domChart.symm

private theorem surfaceChart_whole_value :
@surfaceChart = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a => (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).domChart.symm) := by rfl

def normalVector :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a p : Completion.Surface d), Model 2 →L[ℝ] CompletionNormalQuotientTransport.CompletedNormalFiber d p :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a p =>
 (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smulRight (orientedNormalFrame d a 0 p) +
 (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).smulRight (orientedNormalFrame d a 1 p)

private theorem normalVector_whole_value :
@normalVector = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a p =>
 (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smulRight (orientedNormalFrame d a 0 p) +
 (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).smulRight (orientedNormalFrame d a 1 p)) := by rfl

def normalCoordinates :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a p : Completion.Surface d), CompletionNormalQuotientTransport.CompletedNormalFiber d p →L[ℝ] Model 2 :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a p =>
 (CompletionRelativeNormalMetric.relativeInnerCLM d p (orientedNormalFrame d a 0 p)).smulRight
  (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
 (CompletionRelativeNormalMetric.relativeInnerCLM d p (orientedNormalFrame d a 1 p)).smulRight
  (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem normalCoordinates_whole_value :
@normalCoordinates = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a p =>
 (CompletionRelativeNormalMetric.relativeInnerCLM d p (orientedNormalFrame d a 0 p)).smulRight
  (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
 (CompletionRelativeNormalMetric.relativeInnerCLM d p (orientedNormalFrame d a 1 p)).smulRight
  (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by rfl

def frameTransition :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a b p : Completion.Surface d), Matrix (Fin 2) (Fin 2) ℝ :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a b p i j => CompletionRelativeNormalMetric.relativeInnerCLM d p
 (orientedNormalFrame d a i p) (orientedNormalFrame d b j p)

private theorem frameTransition_whole_value :
@frameTransition = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a b p i j => CompletionRelativeNormalMetric.relativeInnerCLM d p
 (orientedNormalFrame d a i p) (orientedNormalFrame d b j p)) := by rfl

def nativeTransition :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a : Completion.Surface d) (side : Bool), Circle × Completion.PositiveTime → Matrix (Fin 2) (Fin 2) ℝ :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a side p i j =>
 let s := CompletionNativeEndNormalMetric.endSurface d side p;
 CompletionRelativeNormalMetric.relativeInnerCLM d s
  (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i))
  (orientedNormalFrame d a j s)

private theorem nativeTransition_whole_value :
@nativeTransition = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a side p i j =>
 let s := CompletionNativeEndNormalMetric.endSurface d side p;
 CompletionRelativeNormalMetric.relativeInnerCLM d s
  (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i))
  (orientedNormalFrame d a j s)) := by rfl

private def normalSmoothBundle :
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

theorem surfaceChart_spec :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ a : Completion.Surface d,
 (surfaceChart d a).target = CompletionNormalQuotientLocalFactory.localBaseSet d a ∧
 a ∈ (surfaceChart d a).target ∧
 ContMDiffOn 𝓘(ℝ,Model 2) (𝓡 2) ∞ (surfaceChart d a) (surfaceChart d a).source ∧
 ContMDiffOn (𝓡 2) 𝓘(ℝ,Model 2) ∞ (surfaceChart d a).symm (surfaceChart d a).target := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact CompletionNormalQuotientLocalFactory.localBaseSet_self d a
  · exact contMDiffOn_symm_of_mem_maximalAtlas
      (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).domChart_mem_maximalAtlas
  · exact contMDiffOn_of_mem_maximalAtlas
      (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).domChart_mem_maximalAtlas

private theorem rawFrame_localFrame :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  letI := normalSmoothBundle d;
  ∀ (a : Completion.Surface d) (i : Fin 2) (p : Completion.Surface d),
    CompletionInducedNormalArea.rawNormalFrame d a i p =
      (CompletionNormalQuotientTrivialization.quotientTrivialization d a).localFrame
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i p := by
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
  intro a i p
  let e := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  letI := CompletionNormalFiberBundle.quotientTrivialization_memAtlas d a
  by_cases hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a
  · have he : p ∈ e.baseSet := by
      simpa [e, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hp
    rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ he]
    apply (e.linearEquivAt ℝ p he).injective
    have hh := (e.linearEquivAt ℝ p he).apply_symm_apply
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
    rw [Bundle.Trivialization.linearEquivAt_symm_apply,
      Bundle.Trivialization.linearEquivAt_apply] at hh
    rw [show e ⟨p, e.symm p (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩ =
      (p, CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp
        (e.symm p (EuclideanSpace.basisFun (Fin 2) ℝ i))) from
      CompletionNormalQuotientTrivialization.quotientTrivialization_fiber d a p hp _] at hh
    simpa [e, Bundle.Trivialization.basisAt, CompletionInducedNormalArea.rawNormalFrame,
      hp, CompletionNormalQuotientTrivialization.quotientTrivialization_fiber] using hh.symm
  · have he : p ∉ e.baseSet := by
      simpa [e, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hp
    change CompletionInducedNormalArea.rawNormalFrame d a i p =
      e.localFrame (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i p
    rw [Bundle.Trivialization.localFrame_apply_of_notMem _ _ he]
    simp [CompletionInducedNormalArea.rawNormalFrame, hp]

private theorem rawFrame_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (a : Completion.Surface d) (i : Fin 2),
    ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun p => Bundle.TotalSpace.mk' (Model 2) p
        (CompletionInducedNormalArea.rawNormalFrame d a i p))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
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
  intro a i
  letI := CompletionNormalFiberBundle.quotientTrivialization_memAtlas d a
  have h := (CompletionNormalQuotientTrivialization.quotientTrivialization d a).contMDiffOn_localFrame_baseSet
    (I := 𝓡 2) ∞ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i
  simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet,
    ← rawFrame_localFrame d a i] using h

private theorem rawFrame_gram_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (i j : Fin 2),
    ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun p => CompletionRelativeNormalMetric.relativeInnerCLM d p
        (CompletionInducedNormalArea.rawNormalFrame d a i p)
        (CompletionInducedNormalArea.rawNormalFrame d a j p))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a i j
  apply (CompletionRelativeNormalMetric.relativeInner_chart_smooth d a
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
    (EuclideanSpace.basisFun (Fin 2) ℝ j)).congr
  intro p hp
  simp [CompletionInducedNormalArea.rawNormalFrame, hp,
    CompletionNormalQuotientTrivialization.localQuotientCoordinate,
    ContinuousLinearMap.inverse_equiv, CompletionRelativeNormalMetric.relativeInnerCLM_apply]

private theorem orientedNormalFrame_outside :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∉ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    ∀ i : Fin 2, orientedNormalFrame d a i p = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp i
  simp [orientedNormalFrame, gsUnit0, gsUnit1, gsResidual,
    CompletionInducedNormalArea.rawNormalFrame, hp]

private theorem gs_positive_inputs :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    0 < CompletionRelativeNormalMetric.relativeInnerCLM d p
       (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
       (CompletionInducedNormalArea.rawNormalFrame d a 0 p) ∧
    0 < CompletionRelativeNormalMetric.relativeInnerCLM d p
       (gsResidual d a p) (gsResidual d a p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  have hi := (CompletionInducedNormalArea.rawNormalFrame_basis d a p hp).1
  have hv0 : CompletionInducedNormalArea.rawNormalFrame d a 0 p ≠ 0 := hi.ne_zero 0
  have hr : gsResidual d a p ≠ 0 := by
    intro hz
    have he := sub_eq_zero.mp (show
      CompletionInducedNormalArea.rawNormalFrame d a 1 p -
        (CompletionRelativeNormalMetric.relativeInnerCLM d p
          (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
          (CompletionInducedNormalArea.rawNormalFrame d a 1 p) /
         CompletionRelativeNormalMetric.relativeInnerCLM d p
          (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
          (CompletionInducedNormalArea.rawNormalFrame d a 0 p)) •
          CompletionInducedNormalArea.rawNormalFrame d a 0 p = 0 by
      simpa [gsResidual] using hz)
    have hc := hi.eq_of_smul_apply_eq_smul_apply 1
      (CompletionRelativeNormalMetric.relativeInnerCLM d p
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
        (CompletionInducedNormalArea.rawNormalFrame d a 1 p) /
       CompletionRelativeNormalMetric.relativeInnerCLM d p
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p)) 1 0 (by norm_num)
      (by simpa using he)
    norm_num at hc
  constructor
  · rw [CompletionRelativeNormalMetric.relativeInnerCLM_apply]
    exact CompletionRelativeNormalMetric.relativeInner_positive d p _ hv0
  · rw [CompletionRelativeNormalMetric.relativeInnerCLM_apply]
    exact CompletionRelativeNormalMetric.relativeInner_positive d p _ hr

private theorem gsResidual_self_expression :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    CompletionRelativeNormalMetric.relativeInnerCLM d p (gsResidual d a p) (gsResidual d a p) =
      CompletionRelativeNormalMetric.relativeInnerCLM d p
        (CompletionInducedNormalArea.rawNormalFrame d a 1 p)
        (CompletionInducedNormalArea.rawNormalFrame d a 1 p) -
      (CompletionRelativeNormalMetric.relativeInnerCLM d p
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
        (CompletionInducedNormalArea.rawNormalFrame d a 1 p))^2 /
      CompletionRelativeNormalMetric.relativeInnerCLM d p
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  have h0 := ne_of_gt (gs_positive_inputs d a p hp).1
  have hs : CompletionRelativeNormalMetric.relativeInnerCLM d p
        (CompletionInducedNormalArea.rawNormalFrame d a 1 p)
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p) =
      CompletionRelativeNormalMetric.relativeInnerCLM d p
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
        (CompletionInducedNormalArea.rawNormalFrame d a 1 p) := by
    simp only [CompletionRelativeNormalMetric.relativeInnerCLM_apply]
    exact CompletionRelativeNormalMetric.relativeInner_symmetric d p _ _
  simp only [gsResidual, map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hs]
  field_simp [h0]
  ring

private theorem rawArea_ne_zero :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    CompletionInducedNormalArea.normalArea d p
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
      (CompletionInducedNormalArea.rawNormalFrame d a 1 p) ≠ 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp hz
  have hb := CompletionInducedNormalArea.rawNormalFrame_basis d a p hp
  have hself : CompletionInducedNormalArea.normalArea d p
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p) = 0 := by
    have h := CompletionInducedNormalArea.normalArea_alternating d p
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
    linarith
  have hk : Submodule.span ℝ (Set.range (fun i : Fin 2 =>
      CompletionInducedNormalArea.rawNormalFrame d a i p)) ≤
      (CompletionInducedNormalArea.normalArea d p
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change CompletionInducedNormalArea.normalArea d p
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
      (CompletionInducedNormalArea.rawNormalFrame d a i p) = 0
    fin_cases i
    · exact hself
    · exact hz
  apply hb.1.ne_zero 0
  apply CompletionInducedNormalArea.normalArea_nondegenerate d p
  intro q
  apply hk
  rw [hb.2]
  trivial

private theorem gs_area_expression :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    CompletionInducedNormalArea.normalArea d p (gsUnit0 d a p) (gsUnit1 d a p) =
      (Real.sqrt (CompletionRelativeNormalMetric.relativeInnerCLM d p
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p)))⁻¹ *
      (Real.sqrt (CompletionRelativeNormalMetric.relativeInnerCLM d p
        (gsResidual d a p) (gsResidual d a p)))⁻¹ *
      CompletionInducedNormalArea.normalArea d p
        (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
        (CompletionInducedNormalArea.rawNormalFrame d a 1 p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p
  have hz : CompletionInducedNormalArea.normalArea d p
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p) = 0 := by
    have h := CompletionInducedNormalArea.normalArea_alternating d p
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
    linarith
  simp only [gsUnit0, gsUnit1, gsResidual, map_smul, map_sub,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, hz]
  ring

private theorem gs_area_ne_zero :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    CompletionInducedNormalArea.normalArea d p (gsUnit0 d a p) (gsUnit1 d a p) ≠ 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  rw [gs_area_expression]
  exact mul_ne_zero
    (mul_ne_zero (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (gs_positive_inputs d a p hp).1)))
      (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (gs_positive_inputs d a p hp).2))))
    (rawArea_ne_zero d a p hp)

private theorem orientedNormalFrame_area_positive :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    0 < CompletionInducedNormalArea.normalArea d p
      (orientedNormalFrame d a 0 p) (orientedNormalFrame d a 1 p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  have hn := gs_area_ne_zero d a p hp
  by_cases h : 0 < CompletionInducedNormalArea.normalArea d p (gsUnit0 d a p) (gsUnit1 d a p)
  · simpa [orientedNormalFrame, h] using h
  · have hl : CompletionInducedNormalArea.normalArea d p (gsUnit0 d a p) (gsUnit1 d a p) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h) hn
    simpa [orientedNormalFrame, h, map_smul] using neg_pos.mpr hl

private theorem orientedNormalFrame_ambient_positive :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    ∀ (t : Fin 2 → TangentSpace (𝓡 2) p), 0 < G.surfaceOrientation.topForm p t →
    ∀ (n : Fin 2 → TangentSpace (𝓡 4) (Completion.surfaceMap d p)),
    (∀ i, (CompletionNormalQuotientTransport.completedTangentImage d p).mkQ (n i) = orientedNormalFrame d a i p) →
    0 < G.ambientOrientation.topForm (Completion.surfaceMap d p)
      ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1), n 0, n 1] := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp t ht n hn
  have h := CompletionInducedNormalArea.normalArea_lift_formula d p t (ne_of_gt ht)
    (orientedNormalFrame d a 0 p) (orientedNormalFrame d a 1 p) (n 0) (n 1) (hn 0) (hn 1)
  have hpos := orientedNormalFrame_area_positive d a p hp
  rw [h] at hpos
  exact (div_pos_iff_of_pos_right ht).mp hpos

private theorem positiveInverseSqrt_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (U : Set (Completion.Surface d)) (g : Completion.Surface d → ℝ),
    ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞ g U →
    (∀ p ∈ U, 0 < g p) →
    ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun p => (Real.sqrt (g p))⁻¹) U := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro U g hg hpos p hp
  have hs : ContMDiffWithinAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun q => Real.sqrt (g q)) U p := by
    simpa only [Function.comp_def] using
      (Real.contDiffAt_sqrt (ne_of_gt (hpos p hp))).comp_contMDiffWithinAt (hg p hp)
  exact hs.inv₀ (ne_of_gt (Real.sqrt_pos.2 (hpos p hp)))

private theorem gsUnit0_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ a : Completion.Surface d,
    ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun p => Bundle.TotalSpace.mk' (Model 2) p (gsUnit0 d a p))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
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
  have ha := positiveInverseSqrt_smooth d _ _ (rawFrame_gram_smooth d a 0 0)
    (fun p hp => (gs_positive_inputs d a p hp).1)
  have hv := ha.smul_section (rawFrame_smooth d a 0)
  simpa [gsUnit0, Pi.smul_apply] using hv

private theorem gsResidual_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ a : Completion.Surface d,
    ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun p => Bundle.TotalSpace.mk' (Model 2) p (gsResidual d a p))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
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
  have hg := (rawFrame_gram_smooth d a 0 1).div₀ (rawFrame_gram_smooth d a 0 0)
    (fun p hp => ne_of_gt (gs_positive_inputs d a p hp).1)
  have hv := (rawFrame_smooth d a 1).sub_section (hg.smul_section (rawFrame_smooth d a 0))
  simpa [gsResidual, Pi.sub_apply, Pi.smul_apply] using hv

private theorem gsResidual_self_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ a : Completion.Surface d,
    ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun p => CompletionRelativeNormalMetric.relativeInnerCLM d p
        (gsResidual d a p) (gsResidual d a p))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a
  have hg := (rawFrame_gram_smooth d a 1 1).sub
    (((rawFrame_gram_smooth d a 0 1).pow 2).div₀ (rawFrame_gram_smooth d a 0 0)
      (fun p hp => ne_of_gt (gs_positive_inputs d a p hp).1))
  apply hg.congr
  intro p hp
  exact gsResidual_self_expression d a p hp

private theorem gsUnit1_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ a : Completion.Surface d,
    ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun p => Bundle.TotalSpace.mk' (Model 2) p (gsUnit1 d a p))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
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
  have hb := positiveInverseSqrt_smooth d _ _ (gsResidual_self_smooth d a)
    (fun p hp => (gs_positive_inputs d a p hp).2)
  have hv := hb.smul_section (gsResidual_smooth d a)
  simpa [gsUnit1, Pi.smul_apply] using hv

private theorem gsArea_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ a : Completion.Surface d,
    ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun p => CompletionInducedNormalArea.normalArea d p (gsUnit0 d a p) (gsUnit1 d a p))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a
  have ha := positiveInverseSqrt_smooth d _ _ (rawFrame_gram_smooth d a 0 0)
    (fun p hp => (gs_positive_inputs d a p hp).1)
  have hb := positiveInverseSqrt_smooth d _ _ (gsResidual_self_smooth d a)
    (fun p hp => (gs_positive_inputs d a p hp).2)
  have hc := CompletionInducedNormalArea.normalArea_raw_smooth d a 0 1
  apply ((ha.mul hb).mul hc).congr
  intro p hp
  exact gs_area_expression d a p

private theorem orientedNormalFrame_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (a : Completion.Surface d) (i : Fin 2),
    ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun p => Bundle.TotalSpace.mk' (Model 2) p (orientedNormalFrame d a i p))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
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
  intro a i
  fin_cases i
  · simpa [orientedNormalFrame] using gsUnit0_smooth d a
  · intro p hp
    have hU := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).mem_nhds hp
    have hA := (gsArea_smooth d a).contMDiffAt hU
    have h1 := (gsUnit1_smooth d a).contMDiffAt hU
    by_cases hs : 0 < CompletionInducedNormalArea.normalArea d p (gsUnit0 d a p) (gsUnit1 d a p)
    · have he := hA.continuousAt.eventually (Ioi_mem_nhds hs)
      apply (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [he] with q hq
      simp [orientedNormalFrame, hq]
    · have hn := gs_area_ne_zero d a p hp
      have hl : CompletionInducedNormalArea.normalArea d p (gsUnit0 d a p) (gsUnit1 d a p) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hs) hn
      have he := hA.continuousAt.eventually (Iio_mem_nhds hl)
      have hneg := h1.const_smul_section (a := (-1 : ℝ))
      apply (hneg.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [he] with q hq
      simp [orientedNormalFrame, not_lt_of_ge (le_of_lt hq)]

private theorem gsUnit0_self :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    CompletionRelativeNormalMetric.relativeInnerCLM d p
      (gsUnit0 d a p) (gsUnit0 d a p) = 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  have hg := (gs_positive_inputs d a p hp).1
  have hs : Real.sqrt (CompletionRelativeNormalMetric.relativeInnerCLM d p
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p)
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hg)
  have hs2 := Real.sq_sqrt (le_of_lt hg)
  simp only [gsUnit0, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [hs]
  nlinarith

private theorem gsUnit1_self :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    CompletionRelativeNormalMetric.relativeInnerCLM d p
      (gsUnit1 d a p) (gsUnit1 d a p) = 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  have hg := (gs_positive_inputs d a p hp).2
  have hs : Real.sqrt (CompletionRelativeNormalMetric.relativeInnerCLM d p
      (gsResidual d a p)
      (gsResidual d a p)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hg)
  have hs2 := Real.sq_sqrt (le_of_lt hg)
  simp only [gsUnit1, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [hs]
  nlinarith

private theorem gsResidual_orthogonal :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    CompletionRelativeNormalMetric.relativeInnerCLM d p
      (CompletionInducedNormalArea.rawNormalFrame d a 0 p) (gsResidual d a p) = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  have hg := (gs_positive_inputs d a p hp).1
  simp only [gsResidual, map_sub, map_smul, smul_eq_mul]
  field_simp [ne_of_gt hg]
  ring

private theorem gsUnit0_unit1_orthogonal :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    CompletionRelativeNormalMetric.relativeInnerCLM d p
      (gsUnit0 d a p) (gsUnit1 d a p) = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  simp only [gsUnit0, gsUnit1, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    gsResidual_orthogonal d a p hp, mul_zero]

private theorem orientedNormalFrame_orthonormal :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    ∀ i j : Fin 2, CompletionRelativeNormalMetric.relativeInnerCLM d p
      (orientedNormalFrame d a i p) (orientedNormalFrame d a j p) =
        if i = j then 1 else 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp i j
  have h00 := gsUnit0_self d a p hp
  have h11 := gsUnit1_self d a p hp
  have h01 := gsUnit0_unit1_orthogonal d a p hp
  have h10 : CompletionRelativeNormalMetric.relativeInnerCLM d p
      (gsUnit1 d a p) (gsUnit0 d a p) = 0 := by
    rw [CompletionRelativeNormalMetric.relativeInnerCLM_apply,
      CompletionRelativeNormalMetric.relativeInner_symmetric,
      ← CompletionRelativeNormalMetric.relativeInnerCLM_apply]
    exact h01
  fin_cases i <;> fin_cases j <;>
    simp only [orientedNormalFrame, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] <;>
    split_ifs <;> simp_all

private theorem orientedNormalFrame_span :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    Submodule.span ℝ (Set.range (fun i : Fin 2 => orientedNormalFrame d a i p)) = ⊤ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  have ho := orientedNormalFrame_orthonormal d a p hp
  have hi : LinearIndependent ℝ ![orientedNormalFrame d a 0 p, orientedNormalFrame d a 1 p] := by
    apply LinearIndependent.pair_iff.mpr
    intro x y hxy
    have hx := congrArg (CompletionRelativeNormalMetric.relativeInnerCLM d p (orientedNormalFrame d a 0 p)) hxy
    have hy := congrArg (CompletionRelativeNormalMetric.relativeInnerCLM d p (orientedNormalFrame d a 1 p)) hxy
    simp [map_add, map_smul, ho] at hx hy
    exact ⟨hx, hy⟩
  have hf : (fun i : Fin 2 => orientedNormalFrame d a i p) =
      ![orientedNormalFrame d a 0 p, orientedNormalFrame d a 1 p] := by
    funext i
    fin_cases i <;> rfl
  rw [hf]
  apply hi.span_eq_top_of_card_eq_finrank
  have hdim := (CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp).toLinearEquiv.finrank_eq
  simpa using hdim.symm

theorem orientedNormalFrame_spec :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ a : Completion.Surface d,
 (∀ i : Fin 2, ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
   (fun p => Bundle.TotalSpace.mk' (Model 2) p (orientedNormalFrame d a i p)) (CompletionNormalQuotientLocalFactory.localBaseSet d a)) ∧
 (∀ p, p ∉ CompletionNormalQuotientLocalFactory.localBaseSet d a → ∀ i : Fin 2, orientedNormalFrame d a i p = 0) ∧
 (∀ p, p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
  (Submodule.span ℝ (Set.range (fun i : Fin 2 => orientedNormalFrame d a i p)) = ⊤) ∧
  (∀ i j : Fin 2, CompletionRelativeNormalMetric.relativeInnerCLM d p (orientedNormalFrame d a i p) (orientedNormalFrame d a j p) = if i = j then 1 else 0) ∧
  (0 < CompletionInducedNormalArea.normalArea d p (orientedNormalFrame d a 0 p) (orientedNormalFrame d a 1 p)) ∧
  (∀ (t : Fin 2 → TangentSpace (𝓡 2) p), 0 < G.surfaceOrientation.topForm p t →
   ∀ (n : Fin 2 → TangentSpace (𝓡 4) (Completion.surfaceMap d p)),
   (∀ i, (CompletionNormalQuotientTransport.completedTangentImage d p).mkQ (n i) = orientedNormalFrame d a i p) →
   0 < G.ambientOrientation.topForm (Completion.surfaceMap d p)
    ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
      mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1), n 0, n 1])) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro a
  refine ⟨orientedNormalFrame_smooth d a, orientedNormalFrame_outside d a, ?_⟩
  intro p hp
  exact ⟨orientedNormalFrame_span d a p hp, orientedNormalFrame_orthonormal d a p hp,
    orientedNormalFrame_area_positive d a p hp, orientedNormalFrame_ambient_positive d a p hp⟩


private theorem normalVector_apply :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d) (u : Model 2),
    normalVector d a p u = u 0 • orientedNormalFrame d a 0 p +
      u 1 • orientedNormalFrame d a 1 p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p u
  simp [normalVector, innerSL_apply_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem normalCoordinates_apply :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d) (q : CompletionNormalQuotientTransport.CompletedNormalFiber d p),
    normalCoordinates d a p q =
      CompletionRelativeNormalMetric.relativeInnerCLM d p (orientedNormalFrame d a 0 p) q •
        EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      CompletionRelativeNormalMetric.relativeInnerCLM d p (orientedNormalFrame d a 1 p) q •
        EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p q
  simp [normalCoordinates]

private theorem normalCoordinates_frame :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a → ∀ i : Fin 2,
      normalCoordinates d a p (orientedNormalFrame d a i p) =
        EuclideanSpace.basisFun (Fin 2) ℝ i := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp i
  have ho := orientedNormalFrame_orthonormal d a p hp
  fin_cases i <;> simp [normalCoordinates_apply, ho]

private theorem normalVector_basis :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d) (i : Fin 2),
    normalVector d a p (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      orientedNormalFrame d a i p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p i
  fin_cases i <;> simp [normalVector_apply, EuclideanSpace.basisFun_apply]

private theorem normalVector_coordinates :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    ∀ q : CompletionNormalQuotientTransport.CompletedNormalFiber d p,
      normalVector d a p (normalCoordinates d a p q) = q := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp q
  have hspan := orientedNormalFrame_span d a p hp
  have hq : q ∈ Submodule.span ℝ (Set.range (fun i : Fin 2 => orientedNormalFrame d a i p)) := by
    rw [hspan]
    trivial
  induction hq using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [normalCoordinates_frame d a p hp i, normalVector_basis]
  | zero => simp
  | add x y hx hy ihx ihy => simp [map_add, ihx, ihy]
  | smul c x hx ih => simp [map_smul, ih]

private theorem normalCoordinates_vector :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    ∀ u : Model 2, normalCoordinates d a p (normalVector d a p u) = u := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp u
  have hu := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr u
  rw [← hu, Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_repr, map_add, map_smul,
    normalVector_basis, normalCoordinates_frame d a p hp]

private theorem normalVector_inner :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a → ∀ u v : Model 2,
    CompletionRelativeNormalMetric.relativeInnerCLM d p (normalVector d a p u) (normalVector d a p v) =
      inner ℝ u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp u v
  have ho := orientedNormalFrame_orthonormal d a p hp
  simp [normalVector_apply, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ho, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]

theorem normalCoordinates_spec :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a p : Completion.Surface d), p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
 (∀ u : Model 2, normalCoordinates d a p (normalVector d a p u) = u) ∧
 (∀ q : CompletionNormalQuotientTransport.CompletedNormalFiber d p, normalVector d a p (normalCoordinates d a p q) = q) ∧
 (∀ u v : Model 2, CompletionRelativeNormalMetric.relativeInnerCLM d p (normalVector d a p u) (normalVector d a p v) = inner ℝ u v) ∧
 (∀ q r : CompletionNormalQuotientTransport.CompletedNormalFiber d p, inner ℝ (normalCoordinates d a p q) (normalCoordinates d a p r) = CompletionRelativeNormalMetric.relativeInnerCLM d p q r) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  refine ⟨normalCoordinates_vector d a p hp, normalVector_coordinates d a p hp,
    normalVector_inner d a p hp, ?_⟩
  intro q r
  rw [← normalVector_inner d a p hp (normalCoordinates d a p q) (normalCoordinates d a p r)]
  rw [normalVector_coordinates d a p hp q, normalVector_coordinates d a p hp r]

private theorem frameTransition_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a b : Completion.Surface d) (i j : Fin 2),
    ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun p => frameTransition d a b p i j)
      (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩
        CompletionNormalQuotientLocalFactory.localBaseSet d b) := by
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
  intro a b i j p hp
  have h : ContMDiffWithinAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,ℝ)) ∞
      (fun q => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial (Completion.Surface d) ℝ) q
        (CompletionRelativeNormalMetric.relativeInnerCLM d q
          (orientedNormalFrame d a i q) (orientedNormalFrame d b j q)))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩
        CompletionNormalQuotientLocalFactory.localBaseSet d b) p := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := Model 2) (F₂ := Model 2)
    · exact (CompletionRelativeNormalMetric.relativeInnerCLM_smooth d).contMDiffAt.contMDiffWithinAt
    · exact (orientedNormalFrame_smooth d a i).mono Set.inter_subset_left p hp
    · exact (orientedNormalFrame_smooth d b j).mono Set.inter_subset_right p hp
  simp only [contMDiffWithinAt_totalSpace] at h
  simpa [frameTransition] using h.2

private theorem frameTransition_reconstruct :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a b p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    ∀ j : Fin 2, orientedNormalFrame d b j p =
      ∑ i : Fin 2, frameTransition d a b p i j • orientedNormalFrame d a i p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a b p hp j
  have h := normalVector_coordinates d a p hp (orientedNormalFrame d b j p)
  rw [normalVector_apply, normalCoordinates_apply] at h
  simpa [frameTransition, Fin.sum_univ_two, EuclideanSpace.basisFun_apply] using h.symm

private theorem model2_inner_components (u v : Model 2) :
    inner ℝ u v = v 0 * u 0 + v 1 * u 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

private theorem normalCoordinates_component :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d) (q : CompletionNormalQuotientTransport.CompletedNormalFiber d p) (i : Fin 2),
    normalCoordinates d a p q i = CompletionRelativeNormalMetric.relativeInnerCLM d p
      (orientedNormalFrame d a i p) q := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p q i
  fin_cases i <;> simp [normalCoordinates_apply, EuclideanSpace.basisFun_apply]

private theorem frameTransition_apply :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a b p : Completion.Surface d) (i j : Fin 2),
    frameTransition d a b p i j = CompletionRelativeNormalMetric.relativeInnerCLM d p
      (orientedNormalFrame d a i p) (orientedNormalFrame d b j p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a b p i j
  rfl

private theorem matrix2_orthogonal_of_columns (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i j : Fin 2, M 0 i * M 0 j + M 1 i * M 1 j = if i = j then 1 else 0) :
    M.transpose * M = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two] using h i j

/- Avoid unfolding the constructed frame during finite matrix elaboration.
   The fixed whole value and previous proofs remain unchanged. -/
attribute [local irreducible] orientedNormalFrame frameTransition

private theorem frameTransition_columns :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a b p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d b →
    ∀ i j : Fin 2, frameTransition d a b p 0 i * frameTransition d a b p 0 j +
      frameTransition d a b p 1 i * frameTransition d a b p 1 j = if i = j then 1 else 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a b p ha hb
  intro i j
  have h : inner ℝ
      (normalCoordinates d a p (orientedNormalFrame d b i p))
      (normalCoordinates d a p (orientedNormalFrame d b j p)) =
      if i = j then 1 else 0 := by
    rw [(normalCoordinates_spec d a p ha).2.2.2,
      orientedNormalFrame_orthonormal d b p hb i j]
  rw [model2_inner_components] at h
  simpa only [normalCoordinates_component, ← frameTransition_apply, mul_comm] using h

private theorem frameTransition_orthogonal :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a b p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d b →
    (frameTransition d a b p).transpose * frameTransition d a b p = 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a b p ha hb
  exact matrix2_orthogonal_of_columns _ (frameTransition_columns d a b p ha hb)

private theorem frameTransition_area :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a b p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    CompletionInducedNormalArea.normalArea d p (orientedNormalFrame d b 0 p) (orientedNormalFrame d b 1 p) =
      (frameTransition d a b p).det *
        CompletionInducedNormalArea.normalArea d p (orientedNormalFrame d a 0 p) (orientedNormalFrame d a 1 p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a b p ha
  have hz0 : CompletionInducedNormalArea.normalArea d p (orientedNormalFrame d a 0 p) (orientedNormalFrame d a 0 p) = 0 := by
    have h := CompletionInducedNormalArea.normalArea_alternating d p (orientedNormalFrame d a 0 p) (orientedNormalFrame d a 0 p)
    linarith
  have hz1 : CompletionInducedNormalArea.normalArea d p (orientedNormalFrame d a 1 p) (orientedNormalFrame d a 1 p) = 0 := by
    have h := CompletionInducedNormalArea.normalArea_alternating d p (orientedNormalFrame d a 1 p) (orientedNormalFrame d a 1 p)
    linarith
  have hswap := CompletionInducedNormalArea.normalArea_alternating d p (orientedNormalFrame d a 1 p) (orientedNormalFrame d a 0 p)
  rw [frameTransition_reconstruct d a b p ha 0, frameTransition_reconstruct d a b p ha 1]
  simp only [Fin.sum_univ_two, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.det_fin_two, hz0, hz1, hswap]
  ring

private theorem frameTransition_det :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a b p : Completion.Surface d),
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d b →
    (frameTransition d a b p).det = 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a b p ha hb
  have ha0 := orientedNormalFrame_area_positive d a p ha
  have hb0 := orientedNormalFrame_area_positive d b p hb
  have harea := frameTransition_area d a b p ha
  have hdetpos : 0 < (frameTransition d a b p).det := by
    by_contra hn
    have hn' : (frameTransition d a b p).det ≤ 0 := le_of_not_gt hn
    have := mul_nonpos_of_nonpos_of_nonneg hn' (le_of_lt ha0)
    linarith
  have hmat := frameTransition_orthogonal d a b p ha hb
  have hsq : (frameTransition d a b p).det ^ 2 = 1 := by
    have h := congrArg Matrix.det hmat
    simpa [Matrix.det_mul, Matrix.det_transpose, pow_two] using h
  nlinarith

private theorem rotation2_of_orthogonal_det (M : Matrix (Fin 2) (Fin 2) ℝ)
    (ho : M.transpose * M = 1) (hd : M.det = 1) :
    M = !![M 0 0, -(M 1 0); M 1 0, M 0 0] ∧
      (M 0 0)^2 + (M 1 0)^2 = 1 := by
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) ho
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) ho
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) ho
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  simp only [Matrix.det_fin_two] at hd
  have hd0 := congrArg (fun x : ℝ => M 1 1 * x) h00
  have hd1 := congrArg (fun x : ℝ => M 0 0 * x) hd
  have hd2 := congrArg (fun x : ℝ => M 1 0 * x) h01
  have hb0 := congrArg (fun x : ℝ => M 0 1 * x) hd
  have hb1 := congrArg (fun x : ℝ => M 1 0 * x) h11
  have hb2 := congrArg (fun x : ℝ => M 1 1 * x) h01
  have hdiag : M 1 1 = M 0 0 := by nlinarith [hd0, hd1, hd2]
  have hoff : M 0 1 = -(M 1 0) := by nlinarith [hb0, hb1, hb2]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiag, hoff]
  · nlinarith [h00]

private theorem nativeFrame_smoothOn_chart :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (a : Completion.Surface d) (side : Bool) (i : Fin 2),
    ContMDiffOn Completion.surfaceEndModel ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun p => Bundle.TotalSpace.mk' (Model 2) (CompletionNativeEndNormalMetric.endSurface d side p)
        (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      ((CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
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
  intro a side i
  let e := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  letI := CompletionNormalFiberBundle.quotientTrivialization_memAtlas d a
  have hsrc : MapsTo (fun p => Bundle.TotalSpace.mk' (Model 2)
      (CompletionNativeEndNormalMetric.endSurface d side p)
      (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      ((CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) e.source := by
    intro p hp
    apply e.mem_source.mpr
    simpa [e, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hp
  apply (e.contMDiffOn_iff hsrc).mpr
  constructor
  · exact (CompletionNativeEndNormalMetric.endSurface_smooth d side).contMDiffOn
  · have hl := (CompletionNativeEndNormalMetric.chartEndLift_smoothOn d side a).clm_apply
      (contMDiffOn_const (c := EuclideanSpace.basisFun (Fin 2) ℝ i))
    apply hl.congr
    intro p hp
    rw [show e (Bundle.TotalSpace.mk' (Model 2)
      (CompletionNativeEndNormalMetric.endSurface d side p)
      (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i))) =
      (CompletionNativeEndNormalMetric.endSurface d side p,
        CompletionNormalQuotientLocalFactory.localFiberEquiv d a
          (CompletionNativeEndNormalMetric.endSurface d side p) hp
          (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i))) from
      CompletionNormalQuotientTrivialization.quotientTrivialization_fiber d a _ hp _]
    rw [CompletionNativeEndNormalMetric.chartEndLift_actual d side a p hp]
    rfl

private theorem nativeTransition_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (i j : Fin 2),
    ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ,ℝ) ∞
      (fun p => nativeTransition d a side p i j)
      ((CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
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
  intro a side i j p hp
  have hf := (orientedNormalFrame_smooth d a j).comp
    (CompletionNativeEndNormalMetric.endSurface_smooth d side).contMDiffOn (fun _ h => h)
  have hm := (CompletionRelativeNormalMetric.relativeInnerCLM_smooth d).comp_contMDiffOn
    ((CompletionNativeEndNormalMetric.endSurface_smooth d side).contMDiffOn
      (s := (CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a))
  have h : ContMDiffWithinAt Completion.surfaceEndModel ((𝓡 2).prod 𝓘(ℝ,ℝ)) ∞
      (fun q => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial (Completion.Surface d) ℝ)
        (CompletionNativeEndNormalMetric.endSurface d side q)
        (CompletionRelativeNormalMetric.relativeInnerCLM d (CompletionNativeEndNormalMetric.endSurface d side q)
          (CompletionNativeEndNormalMetric.endNormalFrame d side q (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (orientedNormalFrame d a j (CompletionNativeEndNormalMetric.endSurface d side q))))
      ((CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) p := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := Model 2) (F₂ := Model 2)
    · exact hm p hp
    · exact nativeFrame_smoothOn_chart d a side i p hp
    · exact hf p hp
  simp only [contMDiffWithinAt_totalSpace] at h
  simpa [nativeTransition] using h.2

private theorem nativeTransition_coordinate :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (p : Circle × Completion.PositiveTime) (i j : Fin 2),
    nativeTransition d a side p i j =
      (CompletionNativeEndNormalMetric.endNormalFrame d side p).symm
        (orientedNormalFrame d a j (CompletionNativeEndNormalMetric.endSurface d side p)) i := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a side p i j
  simp [nativeTransition, CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    CompletionRelativeNormalMetric.relativeInner_end, CompletionNativeEndNormalMetric.endFiberInner,
    innerSL_apply_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem nativeTransition_reconstruct :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (p : Circle × Completion.PositiveTime) (j : Fin 2),
    orientedNormalFrame d a j (CompletionNativeEndNormalMetric.endSurface d side p) =
      ∑ i : Fin 2, nativeTransition d a side p i j •
        CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a side p j
  let e := CompletionNativeEndNormalMetric.endNormalFrame d side p
  let q := orientedNormalFrame d a j (CompletionNativeEndNormalMetric.endSurface d side p)
  calc
    q = e (e.symm q) := (e.apply_symm_apply q).symm
    _ = ∑ i : Fin 2, nativeTransition d a side p i j • e (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (e.symm q)]
      simp [map_sum, map_smul, EuclideanSpace.basisFun_repr, nativeTransition_coordinate, e, q]

attribute [local irreducible] nativeTransition

private theorem nativeTransition_columns :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (p : Circle × Completion.PositiveTime),
    CompletionNativeEndNormalMetric.endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    ∀ i j : Fin 2, nativeTransition d a side p 0 i * nativeTransition d a side p 0 j +
      nativeTransition d a side p 1 i * nativeTransition d a side p 1 j = if i = j then 1 else 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a side p hp
  intro i j
  have h := orientedNormalFrame_orthonormal d a
    (CompletionNativeEndNormalMetric.endSurface d side p) hp i j
  rw [CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    CompletionRelativeNormalMetric.relativeInner_end,
    CompletionNativeEndNormalMetric.endFiberInner] at h
  dsimp only at h
  rw [model2_inner_components] at h
  simpa only [← nativeTransition_coordinate, mul_comm] using h

private theorem nativeTransition_orthogonal :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (p : Circle × Completion.PositiveTime),
    CompletionNativeEndNormalMetric.endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    (nativeTransition d a side p).transpose * nativeTransition d a side p = 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a side p hp
  exact matrix2_orthogonal_of_columns _ (nativeTransition_columns d a side p hp)

theorem frameTransition_spec :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a b : Completion.Surface d),
 (∀ i j : Fin 2, ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
   (fun p => frameTransition d a b p i j) (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ CompletionNormalQuotientLocalFactory.localBaseSet d b)) ∧
 (∀ p, p ∈ (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ CompletionNormalQuotientLocalFactory.localBaseSet d b) →
  let M := frameTransition d a b p;
  M.transpose * M = 1 ∧ M.det = 1 ∧
  (∀ j : Fin 2, orientedNormalFrame d b j p = ∑ i : Fin 2, M i j • orientedNormalFrame d a i p) ∧
  M = !![M 0 0, -(M 1 0); M 1 0, M 0 0] ∧ (M 0 0)^2 + (M 1 0)^2 = 1) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a b
  refine ⟨frameTransition_smooth d a b, ?_⟩
  intro p hp
  have ho := frameTransition_orthogonal d a b p hp.1 hp.2
  have hd := frameTransition_det d a b p hp.1 hp.2
  have hr := rotation2_of_orthogonal_det (frameTransition d a b p) ho hd
  exact ⟨ho, hd, frameTransition_reconstruct d a b p hp.1, hr.1, hr.2⟩

theorem actual_oriented_frame_chart_factory :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∃ (χ : Completion.Surface d → OpenPartialHomeomorph (Model 2) (Completion.Surface d))
  (F : Completion.Surface d → Fin 2 → ∀ p : Completion.Surface d, Q p),
  (∀ a, a ∈ (χ a).target) ∧
  (∀ a, ContMDiffOn 𝓘(ℝ,Model 2) (𝓡 2) ∞ (χ a) (χ a).source) ∧
  (∀ a, ContMDiffOn (𝓡 2) 𝓘(ℝ,Model 2) ∞ (χ a).symm (χ a).target) ∧
  (∀ a i, ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
    (fun p => Bundle.TotalSpace.mk' (Model 2) p (F a i p)) (χ a).target) ∧
  (∀ a p, p ∉ (χ a).target → ∀ i, F a i p = 0) ∧
  (∀ a p, p ∈ (χ a).target →
    Submodule.span ℝ (Set.range (fun i : Fin 2 => F a i p)) = ⊤) ∧
  (∀ a p, p ∈ (χ a).target → ∀ i j : Fin 2,
    CompletionRelativeNormalMetric.relativeInnerCLM d p (F a i p) (F a j p) =
      if i = j then 1 else 0) ∧
  (∀ a p (hp : p ∈ (χ a).target)
    (t : Fin 2 → TangentSpace (𝓡 2) p)
    (ht : 0 < G.surfaceOrientation.topForm p t)
    (n : Fin 2 → TangentSpace (𝓡 4) (Completion.surfaceMap d p))
    (hn : ∀ i, (CompletionNormalQuotientTransport.completedTangentImage d p).mkQ (n i) = F a i p),
      0 < G.ambientOrientation.topForm (Completion.surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1), n 0, n 1]) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  refine ⟨surfaceChart d, orientedNormalFrame d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (surfaceChart_spec d a).2.1
  · intro a
    exact (surfaceChart_spec d a).2.2.1
  · intro a
    exact (surfaceChart_spec d a).2.2.2
  · intro a i
    simpa only [(surfaceChart_spec d a).1] using (orientedNormalFrame_spec d a).1 i
  · intro a p hp i
    apply (orientedNormalFrame_spec d a).2.1 p
    · simpa only [(surfaceChart_spec d a).1] using hp
  · intro a p hp
    exact ((orientedNormalFrame_spec d a).2.2 p
      (by simpa only [(surfaceChart_spec d a).1] using hp)).1
  · intro a p hp i j
    exact ((orientedNormalFrame_spec d a).2.2 p
      (by simpa only [(surfaceChart_spec d a).1] using hp)).2.1 i j
  · intro a p hp t ht n hn
    exact ((orientedNormalFrame_spec d a).2.2 p
      (by simpa only [(surfaceChart_spec d a).1] using hp)).2.2.2 t ht n hn

end KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
