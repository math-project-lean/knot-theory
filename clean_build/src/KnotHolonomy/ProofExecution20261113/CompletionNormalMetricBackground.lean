import KnotHolonomy.ProofExecution20261113.CompletionNormalVectorBundle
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

namespace KnotHolonomy.ProofExecution20261113.CompletionNormalMetricBackground
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

run_cmd do let e ← IO.getStderr; e.putStrLn "B149:BEGIN:NOT_PASS"; e.flush

theorem normalPartition_exists :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ∃ rho : SmoothPartitionOfUnity (Completion.Surface d) (𝓡 2) (Completion.Surface d) Set.univ, rho.IsSubordinate (CompletionNormalQuotientLocalFactory.localBaseSet d) := by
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
  letI : LocallyCompactSpace (Completion.Surface d) := ChartedSpace.locallyCompactSpace (Model 2) _
  letI : SigmaCompactSpace (Completion.Surface d) := sigmaCompactSpace_of_locallyCompact_secondCountable
  apply SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ
    (CompletionNormalQuotientLocalFactory.localBaseSet d)
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d)
  intro s _
  exact mem_iUnion.mpr ⟨s, CompletionNormalQuotientLocalFactory.localBaseSet_self d s⟩

def normalPartition :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; SmoothPartitionOfUnity (Completion.Surface d) (𝓡 2) (Completion.Surface d) Set.univ :=
  fun {K} d => Classical.choose (normalPartition_exists d)

theorem normalPartition_subordinate :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; (normalPartition d).IsSubordinate (CompletionNormalQuotientLocalFactory.localBaseSet d) := by
  intro K d
  exact Classical.choose_spec (normalPartition_exists d)

def backgroundInner :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ s : Completion.Surface d, Q s → Q s → ℝ :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  fun s u v => ∑ᶠ a : Completion.Surface d, normalPartition d a s * inner ℝ (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s u) (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s v)

theorem normalPartition_full_value :
  @normalPartition = (fun (K : Representative) (d : ImmersedDisk K) =>
    Classical.choose (normalPartition_exists d)) := rfl

theorem backgroundInner_full_value :
  @backgroundInner = (fun (K : Representative) (d : ImmersedDisk K) =>
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    fun s u v => ∑ᶠ a : Completion.Surface d, normalPartition d a s *
      inner ℝ (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s u)
        (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s v)) := rfl

theorem backgroundInner_symmetric :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (s : Completion.Surface d) (u v : Q s), backgroundInner d s u v = backgroundInner d s v u := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro s u v
  unfold backgroundInner
  congr 1
  funext a
  rw [real_inner_comm]

theorem backgroundInner_add_left :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (s : Completion.Surface d) (u v w : Q s), backgroundInner d s (u+v) w = backgroundInner d s u w + backgroundInner d s v w := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro s u v w
  let ρ := normalPartition d
  have hf (z : CompletionNormalQuotientTransport.CompletedNormalFiber d s) :
      HasFiniteSupport (fun a : Completion.Surface d => ρ a s *
        inner ℝ (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s z)
          (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s w)) := by
    apply (ρ.locallyFinite.point_finite s).subset
    intro a ha
    exact left_ne_zero_of_mul ha
  unfold backgroundInner
  simp_rw [map_add, inner_add_left, mul_add]
  exact finsum_add_distrib (hf u) (hf v)

theorem backgroundInner_smul_left :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (s : Completion.Surface d) (r : ℝ) (u v : Q s), backgroundInner d s (r • u) v = r * backgroundInner d s u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro s r u v
  unfold backgroundInner
  simp_rw [map_smul, real_inner_smul_left]
  rw [mul_finsum]
  apply finsum_congr
  intro a
  ring

theorem backgroundInner_positive :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (s : Completion.Surface d) (v : Q s), v ≠ 0 → 0 < backgroundInner d s v v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro s v hv
  let ρ := normalPartition d
  obtain ⟨a, ha⟩ := ρ.exists_pos_of_mem (mem_univ s)
  have hs : s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a :=
    normalPartition_subordinate d a (subset_closure (mem_support.mpr (ne_of_gt ha)))
  have hne : CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s v ≠ 0 := by
    simp only [CompletionNormalQuotientTrivialization.localQuotientCoordinate, dif_pos hs]
    exact fun h => hv ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a s hs).injective
      (by simpa using h))
  unfold backgroundInner
  apply finsum_pos
  · intro b
    exact mul_nonneg (ρ.nonneg b s) real_inner_self_nonneg
  · exact ⟨a, mul_pos ha (real_inner_self_pos.mpr hne)⟩
  · apply (ρ.locallyFinite.point_finite s).subset
    intro b hb
    exact left_ne_zero_of_mul hb

def backgroundInnerCLM :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ s : Completion.Surface d, Q s →L[ℝ] Q s →L[ℝ] ℝ :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  fun s =>
    letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
      (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
    LinearMap.toContinuousLinearMap
      { toFun := fun u => LinearMap.toContinuousLinearMap
          { toFun := fun v => backgroundInner d s u v
            map_add' := by
              intro v w
              rw [backgroundInner_symmetric, backgroundInner_add_left]
              rw [backgroundInner_symmetric d s v u, backgroundInner_symmetric d s w u]
            map_smul' := by
              intro r v
              rw [backgroundInner_symmetric, backgroundInner_smul_left]
              rw [backgroundInner_symmetric d s v u]
              rfl }
        map_add' := by
          intro u v
          ext w
          exact backgroundInner_add_left d s u v w
        map_smul' := by
          intro r u
          ext v
          exact backgroundInner_smul_left d s r u v }

theorem backgroundInnerCLM_full_value :
  @backgroundInnerCLM = (fun (K : Representative) (d : ImmersedDisk K) =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  fun s =>
    letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d s :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d s))) :=
      (CompletionNormalQuotientTransport.completedTangentImage d s).closed_of_finiteDimensional
    LinearMap.toContinuousLinearMap
      { toFun := fun u => LinearMap.toContinuousLinearMap
          { toFun := fun v => backgroundInner d s u v
            map_add' := by
              intro v w
              rw [backgroundInner_symmetric, backgroundInner_add_left]
              rw [backgroundInner_symmetric d s v u, backgroundInner_symmetric d s w u]
            map_smul' := by
              intro r v
              rw [backgroundInner_symmetric, backgroundInner_smul_left]
              rw [backgroundInner_symmetric d s v u]
              rfl }
        map_add' := by
          intro u v
          ext w
          exact backgroundInner_add_left d s u v w
        map_smul' := by
          intro r u
          ext v
          exact backgroundInner_smul_left d s r u v }) := rfl

theorem backgroundInnerCLM_apply :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (s : Completion.Surface d) (u v : Q s), backgroundInnerCLM d s u v = backgroundInner d s u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro s u v
  rfl

theorem backgroundInner_unit_bounded :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ s : Completion.Surface d, Bornology.IsVonNBounded ℝ {v : Q s | backgroundInnerCLM d s v v < 1} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro s
  let ρ := normalPartition d
  obtain ⟨a, ha⟩ := ρ.exists_pos_of_mem (mem_univ s)
  have hs : s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a :=
    normalPartition_subordinate d a (subset_closure (mem_support.mpr (ne_of_gt ha)))
  let e := CompletionNormalQuotientLocalFactory.localFiberEquiv d a s hs
  let R : ℝ := 1 + (ρ a s)⁻¹
  apply ((NormedSpace.isVonNBounded_closedBall ℝ (Model 2) R).image e.symm.toContinuousLinearMap).subset
  intro v hv
  refine ⟨e v, ?_, e.symm_apply_apply v⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hf : HasFiniteSupport (fun b : Completion.Surface d => ρ b s *
      inner ℝ (CompletionNormalQuotientTrivialization.localQuotientCoordinate d b s v)
        (CompletionNormalQuotientTrivialization.localQuotientCoordinate d b s v)) := by
    apply (ρ.locallyFinite.point_finite s).subset
    intro b hb
    exact left_ne_zero_of_mul hb
  have hlo := single_le_finsum a hf (fun b => mul_nonneg (ρ.nonneg b s) real_inner_self_nonneg)
  have hbound : ρ a s * ‖e v‖ ^ 2 < 1 := by
    have hv' : backgroundInner d s v v < 1 := by simpa only [Set.mem_setOf_eq, backgroundInnerCLM_apply] using hv
    apply lt_of_le_of_lt _ hv'
    simpa only [backgroundInner, CompletionNormalQuotientTrivialization.localQuotientCoordinate,
      dif_pos hs, ContinuousLinearEquiv.coe_coe, real_inner_self_eq_norm_sq] using hlo
  have hi : 0 < (ρ a s)⁻¹ := inv_pos.mpr ha
  have hc : ρ a s * (ρ a s)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ha)
  have hn : 0 ≤ ‖e v‖ := norm_nonneg _
  dsimp [R]
  nlinarith [sq_nonneg (‖e v‖ - 1), sq_nonneg (‖e v‖ - (ρ a s)⁻¹)]

private theorem actual_chart_transition :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a b s : Completion.Surface d)
    (ha : s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a)
    (hb : s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d b) (v : Model 2),
    CompletionNormalQuotientTrivialization.localQuotientCoordinate d b s
      (ContinuousLinearMap.inverse
        (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s) v) =
      CompletionNormalVectorBundle.rawTransition d a b s v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a b s ha hb v
  simp only [CompletionNormalQuotientTrivialization.localQuotientCoordinate, dif_pos ha, dif_pos hb,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]
  unfold CompletionNormalVectorBundle.rawTransition
  change CompletionNormalQuotientLocalFactory.localFiberEquiv d b s hb
    ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a s ha).symm v) =
      CompletionNormalQuotientLocalFactory.localProjection d b s
        (CompletionNormalQuotientLocalFactory.localLift d a s v)
  rw [← CompletionNormalQuotientLocalFactory.localProjection_lift d a s ha v,
    CompletionNormalQuotientLocalFactory.localFiberEquiv_inverse_projection,
    CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ]
  rw [CompletionNormalQuotientLocalFactory.localProjection_lift d a s ha v]

theorem backgroundInner_chart_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d; ∀ (a : Completion.Surface d) (u v : Model 2), ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun s => backgroundInner d s (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s) u) (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s) v)) (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a u v s hs
  let ρ := normalPartition d
  let U := CompletionNormalQuotientLocalFactory.localBaseSet d
  have hsU : U a ∈ 𝓝 s := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).mem_nhds hs
  have hsum : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun t => ∑ᶠ b : Completion.Surface d, ρ b t •
        inner ℝ (CompletionNormalVectorBundle.rawTransition d a b t u)
          (CompletionNormalVectorBundle.rawTransition d a b t v)) s := by
    apply ρ.contMDiffAt_finsum
    intro b hb
    have hsb : s ∈ U b := normalPartition_subordinate d b hb
    have hab : U a ∩ U b ∈ 𝓝 s :=
      ((CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter
        (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d b)).mem_nhds ⟨hs, hsb⟩
    have htrans := (CompletionNormalVectorBundle.rawTransition_smoothOn d a b).contMDiffAt hab
    have hp : ContMDiffAt (𝓡 2) 𝓘(ℝ, (Model 2) × (Model 2)) ∞
        (fun x => (CompletionNormalVectorBundle.rawTransition d a b x u,
          CompletionNormalVectorBundle.rawTransition d a b x v)) s := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (htrans.clm_apply contMDiffAt_const).prodMk
        (htrans.clm_apply contMDiffAt_const)
    exact contDiff_inner.comp_contMDiffAt hp
  have heq : (fun t => backgroundInner d t
      (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a t) u)
      (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a t) v))
      =ᶠ[𝓝 s] (fun t => ∑ᶠ b : Completion.Surface d, ρ b t •
        inner ℝ (CompletionNormalVectorBundle.rawTransition d a b t u)
          (CompletionNormalVectorBundle.rawTransition d a b t v)) := by
    filter_upwards [hsU] with t ht
    unfold backgroundInner
    apply finsum_congr
    intro b
    by_cases hb : t ∈ U b
    · simp only [smul_eq_mul, actual_chart_transition d a b t ht hb]
      rfl
    · have hz : ρ b t = 0 := by
        by_contra hn
        exact hb (normalPartition_subordinate d b (subset_closure (mem_support.mpr hn)))
      dsimp [ρ] at hz ⊢
      simp [hz]
  exact (hsum.congr_of_eventuallyEq heq).contMDiffWithinAt

private def backgroundRowAssembly :
    (Fin 2 → ℝ) ≃L[ℝ] ((Model 2) →L[ℝ] ℝ) :=
  (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).trans
    (LinearMap.toContinuousLinearMap :
      ((Model 2) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((Model 2) →L[ℝ] ℝ))).toContinuousLinearEquiv

private def backgroundMatrixAssembly :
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

private theorem backgroundRowAssembly_reconstruct
    (A : (Model 2) →L[ℝ] ℝ) :
    backgroundRowAssembly (fun i => A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = A := by
  apply ContinuousLinearMap.ext
  intro v
  change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).symm A.toLinearMap)) v = A v
  exact congrArg (fun f : (Model 2) →ₗ[ℝ] ℝ => f v)
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).apply_symm_apply A.toLinearMap)

private theorem backgroundMatrixAssembly_reconstruct
    (A : (Model 2) →L[ℝ] ((Model 2) →L[ℝ] ℝ)) :
    backgroundMatrixAssembly (fun i => A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = A := by
  apply ContinuousLinearMap.ext
  intro v
  change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).symm A.toLinearMap)) v = A v
  exact congrArg (fun f : (Model 2) →ₗ[ℝ] ((Model 2) →L[ℝ] ℝ) => f v)
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).apply_symm_apply A.toLinearMap)

private theorem backgroundMatrix_reconstruct
    (A : (Model 2) →L[ℝ] ((Model 2) →L[ℝ] ℝ)) :
    backgroundMatrixAssembly (fun i => backgroundRowAssembly (fun j =>
      A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j))) = A := by
  simp only [backgroundRowAssembly_reconstruct, backgroundMatrixAssembly_reconstruct]

private theorem actual_chart_inverse :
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

theorem backgroundInnerCLM_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,(Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ)) ∞ (fun s => Bundle.TotalSpace.mk' ((Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ) s (backgroundInnerCLM d s)) := by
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
    s t s t (backgroundInnerCLM d t)
  change ContMDiffAt (𝓡 2) 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ) ∞ φ s
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hcoeff (i j : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun t => φ t (basis i) (basis j)) s := by
    have hs : s ∈ CompletionNormalQuotientLocalFactory.localBaseSet d s :=
      CompletionNormalQuotientLocalFactory.localBaseSet_self d s
    have hopen := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d s).mem_nhds hs
    have hlocal := (backgroundInner_chart_smooth d s (basis i) (basis j)).contMDiffAt hopen
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [hopen] with t ht
    dsimp [φ]
    rw [inCoordinates_apply_eq₂]
    · have htq : FiberBundle.trivializationAt (Model 2) Q s =
          CompletionNormalQuotientTrivialization.quotientTrivialization d s := rfl
      rw [htq, actual_chart_inverse d s t ht, actual_chart_inverse d s t ht]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_coe, id_eq]
      exact backgroundInnerCLM_apply d t _ _
    · change t ∈ (CompletionNormalQuotientTrivialization.quotientTrivialization d s).baseSet
      simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using ht
    · change t ∈ (CompletionNormalQuotientTrivialization.quotientTrivialization d s).baseSet
      simpa only [CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using ht
    · simp
  have hrow (i : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ, (Model 2) →L[ℝ] ℝ) ∞
      (fun t => backgroundRowAssembly (fun j => φ t (basis i) (basis j))) s :=
    backgroundRowAssembly.toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_pi_space.mpr fun j => hcoeff i j)
  letI : NormedAddCommGroup ((Model 2) →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ ((Model 2) →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup ((Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ) := inferInstance
  have hmatrix : ContMDiffAt (𝓡 2) 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2) →L[ℝ] ℝ) ∞
      (fun t => backgroundMatrixAssembly (fun i => backgroundRowAssembly
        (fun j => φ t (basis i) (basis j)))) s :=
    backgroundMatrixAssembly.toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_pi_space.mpr fun i => hrow i)
  simpa only [basis, backgroundMatrix_reconstruct] using hmatrix

def backgroundMetric :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;letI := G.surfaceT2; letI := G.surfaceSecondCountable; letI := CompletionNormalFiberBundle.normalFiberBundle d; letI := CompletionNormalVectorBundle.normalVectorBundle d; Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (Model 2) Q :=
  fun {K} d =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  { inner := backgroundInnerCLM d
    symm := backgroundInner_symmetric d
    pos := backgroundInner_positive d
    isVonNBounded := backgroundInner_unit_bounded d
    contMDiff := backgroundInnerCLM_smooth d }

theorem backgroundMetric_full_value :
  @backgroundMetric = (fun (K : Representative) (d : ImmersedDisk K) =>
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  { inner := backgroundInnerCLM d
    symm := backgroundInner_symmetric d
    pos := backgroundInner_positive d
    isVonNBounded := backgroundInner_unit_bounded d
    contMDiff := backgroundInnerCLM_smooth d }) := rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B149:ACTUAL_VALUES:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B149:CORE_PROOF:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B149:ACTUAL_SMOOTH_FAMILY:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B149:METRIC_OUTPUT:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B149:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionNormalMetricBackground

attribute [local instance] KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalRegularity.ambientFiberBundle
