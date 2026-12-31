import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeFirstNormBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMetricCoordinateFirstNorm

noncomputable section
open Set Function Filter Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeFirstNormBound
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMetricCoordinateFirstNorm
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeTwelveFirstNorm
universe u

local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- The normalized CFC read and anchored topological Hom read refer to the
same original tensor, tangent return, adjoint trivialization and color basis. -/
theorem same_original_cfc_read_is_its_actual_anchored_hom_read
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (E : ASDSectors.FramedSU2Bundle disk G)
    (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G) :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a : ASDGeometry.Complement G) (T : ASDAdjoint.CovariantTensor E 1)
      (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain E J a →
      AdjointTensorChartReadout.localReadout E J g a
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T z =
      actualHomMetricRead G g a z (anchoredHomRead ASDAdjoint.AdjointModel a T z) := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a T z hz
  refine (same_original_rank_one_metric_read_has_its_actual_hom_formula G E J g a T z hz).trans ?_
  apply congrArg (actualHomMetricRead G g a z)
  ext v : 1
  let q := (extChartAt (𝓡 4) a).symm z
  let R := (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ q
  let B := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q
  change B ((continuousMultilinearCurryFin1 ℝ (Model 4) (ASDAdjoint.Fiber E q))
      (T q) (R v)) = B (T q (fun _ => R v))
  rw [continuousMultilinearCurryFin1_apply]
  apply congrArg B
  apply congrArg (T q)
  funext j
  fin_cases j
  rfl

/-- The original native zero and first jet norms are controlled by all
twelve actual ordinary coordinates and their four derivatives on a compact
chart. This applies to each already admitted core and requires no fresh
return, no new frame measurability and no smoothness of the perturbation a. -/
theorem same_original_native_first_norm_is_bounded_by_its_actual_ordinary_twelve_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := ASDGeometry.complementCharts S.completion
    letI := ASDGeometry.complementManifold S.completion
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (a : ASDGeometry.Complement S.completion) (L : Model 4 ≃L[ℝ] Model 4)
      (Kc : Set (Model 4)), IsCompact Kc →
      Kc ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a →
      ∃ C : ℝ, 0 < C ∧ ∀ (T : actualOriginalNativeSmoothTensors S 1)
        (z : Model 4), z ∈ Kc →
        let h := fun w => affineBodyHomRead L
          (anchoredHomRead ASDAdjoint.AdjointModel a T.val w)
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          T.val 0 ((extChartAt (𝓡 4) a).symm z)‖ +
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          T.val 1 ((extChartAt (𝓡 4) a).symm z)‖ ≤
        C * (‖h z‖ + ∑ j : Fin 4,
          ‖fderiv ℝ h z (EuclideanSpace.basisFun (Fin 4) ℝ j)‖) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := ASDGeometry.complementCharts S.completion
  letI := ASDGeometry.complementManifold S.completion
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro a L Kc hK hKU
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a
  obtain ⟨C1,hC1,hN⟩ := same_actual_native_first_jet_norm_is_bounded_by_its_ordinary_read
    S 1 a Kc hK hKU
  obtain ⟨C2,hC2,hM⟩ := same_actual_metric_read_has_a_uniform_first_bound_by_its_affine_twelve_read
    S.completion S.metricData.metric a L U Kc hU hK hKU Set.inter_subset_left
  refine ⟨C1*C2, mul_pos hC1 hC2, ?_⟩
  intro T z hz
  let H := anchoredHomRead ASDAdjoint.AdjointModel a T.val
  let θ := AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric
    a (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T.val
  let f := fun w => actualHomMetricRead S.completion S.metricData.metric a w (H w)
  have hH : ContDiffOn ℝ ∞ H U :=
    original_smooth_rank_one_tensor_has_its_smooth_anchored_hom_read
      ASDAdjoint.AdjointModel a T.val T.property
  have heq : θ =ᶠ[𝓝 z] f := by
    filter_upwards [hU.mem_nhds (hKU hz)] with w hw
    exact same_original_cfc_read_is_its_actual_anchored_hom_read
      S.completion S.bundle S.adjoint S.metricData.metric a T.val w hw
  have h1 := hN T z hz
  change _ ≤ C1 * (‖θ z‖ + ∑ j : Fin 4,
    ‖fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 4) ℝ j)‖) at h1
  rw [heq.eq_of_nhds, heq.fderiv_eq] at h1
  have h2 := hM H hH z hz
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hC1.le)).trans_eq (mul_assoc _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeTwelveFirstNorm
