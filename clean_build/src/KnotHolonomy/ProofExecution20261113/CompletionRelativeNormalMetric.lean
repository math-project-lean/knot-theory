import KnotHolonomy.ProofExecution20261113.CompletionNormalMetricSeam
import KnotHolonomy.ProofExecution20261113.CompletionNormalMetricBackground
import KnotHolonomy.ProofExecution20261113.CompletionNativeEndNormalMetric
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Topology.OpenPartialHomeomorph.Basic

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
open KnotHolonomy.ProofExecution20261113.CompletionNormalMetricBackground
open KnotHolonomy.ProofExecution20261113.CompletionNormalMetricSeam
namespace KnotHolonomy.ProofExecution20261113.CompletionRelativeNormalMetric
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

run_cmd do let e ← IO.getStderr; e.putStrLn "B151:BEGIN:NOT_PASS"; e.flush

def relativeInner :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ s : Completion.Surface d, Q s → Q s → ℝ :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  fun s u v => normalCutoff d s * seamInnerAt d s u v +
    (1 - normalCutoff d s) * backgroundInner d s u v

theorem relativeInner_full_value :
    @relativeInner = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun s u v => normalCutoff d s * seamInnerAt d s u v +
        (1 - normalCutoff d s) * backgroundInner d s u v) := rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B151:ACTUAL_VALUES:NOT_PASS"; e.flush

theorem relativeInner_symmetric :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (s : Completion.Surface d) (u v : Q s), relativeInner d s u v = relativeInner d s v u :=
by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s u v
  simp only [relativeInner, seamInnerAt_symmetric d s u v,
    backgroundInner_symmetric d s u v]

theorem relativeInner_add_left :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (s : Completion.Surface d) (u v w : Q s), relativeInner d s (u+v) w = relativeInner d s u w + relativeInner d s v w :=
by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s u v w
  simp only [relativeInner, seamInnerAt_add_left, backgroundInner_add_left]
  ring

theorem relativeInner_smul_left :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (s : Completion.Surface d) (r : ℝ) (u v : Q s), relativeInner d s (r • u) v = r * relativeInner d s u v :=
by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s r u v
  simp only [relativeInner, seamInnerAt_smul_left, backgroundInner_smul_left]
  ring

theorem relativeInner_positive :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (s : Completion.Surface d) (v : Q s), v ≠ 0 → 0 < relativeInner d s v v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s v hv
  have hc := (normalCutoff_spec d).2.2 s
  have hb := backgroundInner_positive d s v hv
  by_cases hs : s ∈ seamDomain d
  · have ha := seamInnerAt_positive d s hs v hv
    by_cases h : normalCutoff d s = 1
    · simp [relativeInner, h, ha]
    · have hlt : normalCutoff d s < 1 := lt_of_le_of_ne hc.2 h
      have h1 : 0 < 1 - normalCutoff d s := sub_pos.mpr hlt
      have h0 : 0 ≤ normalCutoff d s * seamInnerAt d s v v :=
        mul_nonneg hc.1 (le_of_lt ha)
      have hp : 0 < (1 - normalCutoff d s) * backgroundInner d s v v := mul_pos h1 hb
      exact add_pos_of_nonneg_of_pos h0 hp
  · have hz : normalCutoff d s = 0 :=
      (subset_of_mem_nhdsSet (normalCutoff_spec d).1) hs
    simpa [relativeInner, hz] using hb

def relativeInnerCLM :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ s : Completion.Surface d, Q s →L[ℝ] Q s →L[ℝ] ℝ :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  fun s =>
    letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
      Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
        (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
    let B : Q s →ₗ[ℝ] Q s →ₗ[ℝ] ℝ := {
      toFun := fun u => {
        toFun := fun v => relativeInner d s u v
        map_add' := by
          intro v w
          rw [relativeInner_symmetric d s u (v+w), relativeInner_add_left d s v w u,
            relativeInner_symmetric d s v u, relativeInner_symmetric d s w u]
        map_smul' := by
          intro r v
          rw [relativeInner_symmetric d s u (r • v), relativeInner_smul_left d s r v u,
            relativeInner_symmetric d s v u]
          rfl }
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro w
        exact relativeInner_add_left d s u v w
      map_smul' := by
        intro r u
        apply LinearMap.ext
        intro v
        exact relativeInner_smul_left d s r u v }
    LinearMap.toContinuousLinearMap
      (((LinearMap.toContinuousLinearMap :
        (Q s →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Q s →L[ℝ] ℝ)).toLinearMap).comp B)

theorem relativeInnerCLM_full_value :
  @relativeInnerCLM = (fun (K : Representative) (d : ImmersedDisk K) =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  fun s =>
    letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
      Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
        (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
    let B : Q s →ₗ[ℝ] Q s →ₗ[ℝ] ℝ := {
      toFun := fun u => {
        toFun := fun v => relativeInner d s u v
        map_add' := by
          intro v w
          rw [relativeInner_symmetric d s u (v+w), relativeInner_add_left d s v w u,
            relativeInner_symmetric d s v u, relativeInner_symmetric d s w u]
        map_smul' := by
          intro r v
          rw [relativeInner_symmetric d s u (r • v), relativeInner_smul_left d s r v u,
            relativeInner_symmetric d s v u]
          rfl }
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro w
        exact relativeInner_add_left d s u v w
      map_smul' := by
        intro r u
        apply LinearMap.ext
        intro v
        exact relativeInner_smul_left d s r u v }
    LinearMap.toContinuousLinearMap
      (((LinearMap.toContinuousLinearMap :
        (Q s →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Q s →L[ℝ] ℝ)).toLinearMap).comp B)) := rfl

theorem relativeInnerCLM_apply :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (s : Completion.Surface d) (u v : Q s), relativeInnerCLM d s u v = relativeInner d s u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s u v
  rfl

theorem relativeInner_end :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (u v : Q (CompletionNativeEndNormalMetric.endSurface d side p)), relativeInner d (CompletionNativeEndNormalMetric.endSurface d side p) u v = CompletionNativeEndNormalMetric.endFiberInner d side p u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro side p u v
  have he : CompletionNativeEndNormalMetric.endSurface d side p ∈ closedEnds d := by
    change CompletionNativeEndNormalMetric.endSurface d side p ∈ Set.range (Completion.surfaceEnd d)
    cases side
    · exact ⟨(Completion.innerSourceBoundary d p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
    · exact ⟨(Completion.outerSourceBoundary d p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
  have hc : normalCutoff d (CompletionNativeEndNormalMetric.endSurface d side p) = 1 :=
    (normalCutoff_spec d).2.1.self_of_nhdsSet _ he
  simp [relativeInner, hc, seamInnerAt_end]

run_cmd do let e ← IO.getStderr; e.putStrLn "B151:CORE_PROOF:NOT_PASS"; e.flush
theorem relativeInner_chart_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (a : Completion.Surface d) (u v : Model 2), ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun s => relativeInner d s (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s) u) (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s) v)) (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro a u v x hx
  let L := CompletionNormalQuotientLocalFactory.localBaseSet d a
  let f := fun y => seamInnerAt d y
    (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a y) u)
    (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a y) v)
  let g := fun y => backgroundInner d y
    (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a y) u)
    (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a y) v)
  have hL : L ∈ 𝓝 x := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).mem_nhds hx
  have hg : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ g x :=
    (backgroundInner_chart_smooth d a u v).contMDiffAt hL
  have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (normalCutoff d) x :=
    (normalCutoff d).contMDiff.contMDiffAt
  by_cases hs : x ∈ seamDomain d
  · have hLU : L ∩ seamDomain d ∈ 𝓝 x :=
      ((CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter
        (seamDomain_open d)).mem_nhds ⟨hx, hs⟩
    have hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f x :=
      (seamInnerAt_chart_smooth d a u v).contMDiffAt hLU
    have h := (hc.mul hf).add (((contMDiffAt_const (c := (1 : ℝ))).sub hc).mul hg)
    exact h.contMDiffWithinAt
  · have hz : ∀ᶠ y in 𝓝 x, normalCutoff d y = 0 :=
      (eventually_nhdsSet_iff_forall.mp (normalCutoff_spec d).1) x hs
    have heq : (fun y => relativeInner d y
        (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a y) u)
        (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a y) v)) =ᶠ[𝓝 x] g := by
      filter_upwards [hz] with y hy
      simp [relativeInner, g, hy]
    exact (hg.congr_of_eventuallyEq heq).contMDiffWithinAt

theorem relativeInner_unit_bounded :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ s : Completion.Surface d, Bornology.IsVonNBounded ℝ {v : Q s | relativeInnerCLM d s v v < 1} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  dsimp only
  intro s
  letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
      Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
    (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
  have hnonneg : ∀ v : Q s, 0 ≤ seamInnerAt d s v v := by
    intro v
    by_cases hs : s ∈ seamDomain d
    · by_cases hv : v = 0
      · subst v
        have h := seamInnerAt_smul_left d s (0 : ℝ) (0 : Q s) (0 : Q s)
        simpa using h.ge
      · exact le_of_lt (seamInnerAt_positive d s hs v hv)
    · simp [seamInnerAt, hs]
  have hc := (normalCutoff_spec d).2.2 s
  by_cases hcut : normalCutoff d s = 1
  · have hs : s ∈ seamDomain d := by
      by_contra hn
      have hz := (normalCutoff_spec d).1.self_of_nhdsSet s hn
      linarith
    obtain ⟨⟨side, p⟩, hp⟩ := seamParameter_exists d ⟨s, hs⟩
    dsimp only at hp
    subst s
    let E := seamNormalFrame d side p
    apply ((NormedSpace.isVonNBounded_closedBall ℝ (Model 2) 1).image E.toContinuousLinearMap).subset
    intro v hv
    have hi : seamFiberInner d side p v v < 1 := by
      simpa [relativeInnerCLM_apply, relativeInner, hcut, seamInnerAt_parameter] using hv
    have hn : ‖E.symm v‖ ≤ 1 := by
      have hi' : ‖E.symm v‖ ^ 2 < 1 := by
        simpa [seamFiberInner, E, real_inner_self_eq_norm_sq] using hi
      nlinarith [norm_nonneg (E.symm v)]
    refine ⟨E.symm v, ?_, E.apply_symm_apply v⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hn
  · have hlt : normalCutoff d s < 1 := lt_of_le_of_ne hc.2 hcut
    let c : ℝ := 1 - normalCutoff d s
    have hcpos : 0 < c := sub_pos.mpr hlt
    let r : ℝ := 1 + 1 / c
    have hr : 0 < r := by dsimp [r]; positivity
    have hbg := backgroundInner_unit_bounded d s
    apply (hbg.image (r • ContinuousLinearMap.id ℝ (Q s))).subset
    intro v hv
    change relativeInnerCLM d s v v < 1 at hv
    have hless : c * backgroundInner d s v v < 1 := by
      have hn := mul_nonneg hc.1 (hnonneg v)
      have hv' : normalCutoff d s * seamInnerAt d s v v +
          c * backgroundInner d s v v < 1 := by
        simpa [Set.mem_setOf_eq, relativeInnerCLM_apply, relativeInner, c] using hv
      linarith
    have hbound : backgroundInner d s v v < 1 / c := (lt_div_iff₀ hcpos).2 (by simpa [mul_comm] using hless)
    have hcinv : 0 < 1 / c := one_div_pos.mpr hcpos
    have hrbound : backgroundInner d s v v < r * r := by
      dsimp [r]
      nlinarith [sq_nonneg (1 / c)]
    have hdiv : backgroundInner d s v v / (r * r) < 1 :=
      (div_lt_one₀ (mul_pos hr hr)).2 hrbound
    refine ⟨r⁻¹ • v, ?_, ?_⟩
    · change backgroundInnerCLM d s (r⁻¹ • v) (r⁻¹ • v) < 1
      have heq : backgroundInnerCLM d s (r⁻¹ • v) (r⁻¹ • v) =
          backgroundInner d s v v / (r * r) := by
        simp [map_smul, backgroundInnerCLM_apply,
          smul_eq_mul, div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm]
      rw [heq]
      exact hdiv
    · change r • (r⁻¹ • v) = v
      simp [smul_smul, hr.ne']

private def relativeRowAssembly :
    (Fin 2 → ℝ) ≃L[ℝ] ((Model 2) →L[ℝ] ℝ) :=
  (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).trans
    (LinearMap.toContinuousLinearMap :
      ((Model 2) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((Model 2) →L[ℝ] ℝ))).toContinuousLinearEquiv

private def relativeMatrixAssembly :
    (Fin 2 → ((Model 2) →L[ℝ] ℝ)) ≃L[ℝ]
      ((Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup ((Model 2) →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ ((Model 2) →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup ((Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ) := inferInstance
  exact (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ :
      (Fin 2 → ((Model 2) →L[ℝ] ℝ)) ≃ₗ[ℝ]
        ((Model 2) →ₗ[ℝ] ((Model 2) →L[ℝ] ℝ))).trans
    (LinearMap.toContinuousLinearMap :
      ((Model 2) →ₗ[ℝ] ((Model 2) →L[ℝ] ℝ)) ≃ₗ[ℝ]
        ((Model 2) →L[ℝ] ((Model 2) →L[ℝ] ℝ)))).toContinuousLinearEquiv

private theorem relativeRowAssembly_reconstruct
    (A : (Model 2) →L[ℝ] ℝ) :
    relativeRowAssembly (fun i => A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = A := by
  apply ContinuousLinearMap.ext
  intro v
  change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).symm A.toLinearMap)) v = A v
  exact congrArg (fun f : (Model 2) →ₗ[ℝ] ℝ => f v)
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).apply_symm_apply A.toLinearMap)

private theorem relativeMatrixAssembly_reconstruct
    (A : (Model 2) →L[ℝ] ((Model 2) →L[ℝ] ℝ)) :
    relativeMatrixAssembly (fun i => A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = A := by
  apply ContinuousLinearMap.ext
  intro v
  change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).symm A.toLinearMap)) v = A v
  exact congrArg (fun f : (Model 2) →ₗ[ℝ] ((Model 2) →L[ℝ] ℝ) => f v)
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).apply_symm_apply A.toLinearMap)

private theorem relativeMatrix_reconstruct
    (A : (Model 2) →L[ℝ] ((Model 2) →L[ℝ] ℝ)) :
    relativeMatrixAssembly (fun i => relativeRowAssembly (fun j =>
      A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j))) = A := by
  simp only [relativeRowAssembly_reconstruct, relativeMatrixAssembly_reconstruct]

private theorem relative_actual_chart_inverse :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a s : Completion.Surface d)
    (hs : s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a) (v : Model 2),
  (CompletionNormalQuotientTrivialization.quotientTrivialization d a).symm s v =
    ContinuousLinearMap.inverse
      (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s) v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro a s hs v
  simp only [CompletionNormalQuotientTrivialization.localQuotientCoordinate, dif_pos hs,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]
  apply Bundle.TotalSpace.mk_injective s
  rw [(CompletionNormalQuotientTrivialization.quotientTrivialization d a).mk_symm
    (by simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hs)]
  change ((CompletionNormalQuotientTrivialization.quotientTrivialization d a).toOpenPartialHomeomorph.symm
    (s, v)) = _
  rw [CompletionNormalQuotientTrivialization.quotientTrivialization_inverse_fun]
  exact CompletionNormalQuotientLocalFactory.localLiftTotal_quotient d a s hs v

theorem relativeInnerCLM_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,(Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ)) ∞ (fun s => Bundle.TotalSpace.mk' ((Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ) s (relativeInnerCLM d s)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro s
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  let φ := fun t : Completion.Surface d => ContinuousLinearMap.inCoordinates
    (Model 2) Q ((Model 2) →L[ℝ] ℝ) (fun x => Q x →L[ℝ] ℝ)
    s t s t (relativeInnerCLM d t)
  change ContMDiffAt (𝓡 2) 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ) ∞ φ s
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hcoeff (i j : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun t => φ t (basis i) (basis j)) s := by
    have hs : s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d s :=
      CompletionNormalQuotientLocalFactory.localBaseSet_self d s
    have hopen := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d s).mem_nhds hs
    have hlocal := (relativeInner_chart_smooth d s (basis i) (basis j)).contMDiffAt hopen
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [hopen] with t ht
    dsimp [φ]
    rw [inCoordinates_apply_eq₂]
    · have htq : FiberBundle.trivializationAt (Model 2) Q s =
          CompletionNormalQuotientTrivialization.quotientTrivialization d s := rfl
      rw [htq, relative_actual_chart_inverse d s t ht, relative_actual_chart_inverse d s t ht]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_coe, id_eq]
      exact relativeInnerCLM_apply d t _ _
    · change t ∈ (CompletionNormalQuotientTrivialization.quotientTrivialization d s).baseSet
      simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using ht
    · change t ∈ (CompletionNormalQuotientTrivialization.quotientTrivialization d s).baseSet
      simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using ht
    · simp
  have hrow (i : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ, (Model 2) →L[ℝ] ℝ) ∞
      (fun t => relativeRowAssembly (fun j => φ t (basis i) (basis j))) s :=
    relativeRowAssembly.toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_pi_space.mpr fun j => hcoeff i j)
  letI : NormedAddCommGroup ((Model 2) →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ ((Model 2) →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup ((Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ) := inferInstance
  have hmatrix : ContMDiffAt (𝓡 2) 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ) ∞
      (fun t => relativeMatrixAssembly (fun i => relativeRowAssembly
        (fun j => φ t (basis i) (basis j)))) s :=
    relativeMatrixAssembly.toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_pi_space.mpr fun i => hrow i)
  simpa only [basis, relativeMatrix_reconstruct] using hmatrix

run_cmd do let e ← IO.getStderr; e.putStrLn "B151:ACTUAL_SMOOTH_FAMILY:NOT_PASS"; e.flush
def relativeNormalMetric :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (Model 2) Q :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  { inner := relativeInnerCLM d
    symm := relativeInner_symmetric d
    pos := relativeInner_positive d
    isVonNBounded := relativeInner_unit_bounded d
    contMDiff := relativeInnerCLM_smooth d }

theorem relativeNormalMetric_full_value :
  @relativeNormalMetric = (fun (K : Representative) (d : ImmersedDisk K) =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  { inner := relativeInnerCLM d
    symm := relativeInner_symmetric d
    pos := relativeInner_positive d
    isVonNBounded := relativeInner_unit_bounded d
    contMDiff := relativeInnerCLM_smooth d }) := rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B151:METRIC_OUTPUT:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.CompletionRelativeNormalMetric

-- Restore the original dictionaries for appended expected-contract checks.
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle
open KnotHolonomy.ProofExecution20261113.CompletionRelativeNormalMetric
run_cmd do let e ← IO.getStderr; e.putStrLn "B151:SOURCE_EOF:NOT_PASS"; e.flush
