import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndBoundaryRankOneRead

noncomputable section
open Set Function
open scoped Manifold BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The original product-end normal form, with its actual inherited
spatial tangent map identified. This holds on either original end. -/
theorem same_original_end_metric_is_the_actual_product_metric
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (side : Bool) (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk))
    (u v : TangentSpace Completion.ambientEndModel p) :
    S.metricData.metric.tensor (ASDGeometry.endPoint S.completion side p hp)
      (ASDGeometry.endVector S.completion side p hp u)
      (ASDGeometry.endVector S.completion side p hp v) =
      u.2 * v.2 + SphereIntegration.patchedConeInner
        (ASDGeometry.endKnot (K := K) side) (ν : ℝ)
        (ASDGeometry.endBoundaryPoint S.completion side p hp) u.1 v.1 := by
  rw [hGeom.metric.2.2 side p ht hp]
  rw [OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_end_spatial_tangent_is_the_actual_product_projection,
    OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_end_spatial_tangent_is_the_actual_product_projection]

/-- Actual temporal direction followed by the three genuine smooth cone
directions. No preferred tangent-frame measurability is assumed. -/
def actualEndMetricFrame (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (z₀ : Circle) : Fin 4 → Model 4 :=
  Fin.cons (ASDGeometry.endVector S.completion side p hp (0,1))
    (fun i => ASDGeometry.endVector S.completion side p hp
      (SphereIntegration.patchedConeFrame (ASDGeometry.endKnot (K := K) side)
        (ν : ℝ) z₀ (ASDGeometry.endBoundaryPoint S.completion side p hp) i, 0))

/-- The full actual time-plus-spatial frame is orthonormal for the original
metric. This is a pointwise metric fact, without an orientation assertion. -/
theorem same_original_full_end_frame_is_orthonormal
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (z₀ : Circle) (i j : Fin 4) :
    S.metricData.metric.tensor (ASDGeometry.endPoint S.completion side p hp)
      (actualEndMetricFrame S side p hp z₀ i)
      (actualEndMetricFrame S side p hp z₀ j) = if i = j then 1 else 0 := by
  let Kb := ASDGeometry.endKnot (K := K) side
  let b := ASDGeometry.endBoundaryPoint S.completion side p hp
  have hz (v : TangentSpace (𝓡 3) b) : SphereIntegration.patchedConeInner Kb (ν : ℝ) b 0 v = 0 := by
    rw [SphereIntegration.patchedConeInner_eq_coframe_sum Kb hν.ne' z₀ b]
    simp
  have hz' (v : TangentSpace (𝓡 3) b) : SphereIntegration.patchedConeInner Kb (ν : ℝ) b v 0 = 0 := by
    rw [SphereIntegration.patchedConeInner_eq_coframe_sum Kb hν.ne' z₀ b]
    simp
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [actualEndMetricFrame, Fin.cons_zero]
      rw [same_original_end_metric_is_the_actual_product_metric S hGeom side p ht hp]
      change (1 : ℝ) * 1 + SphereIntegration.patchedConeInner Kb (ν : ℝ) b 0 0 = _
      simp [hz]
    · simp only [actualEndMetricFrame, Fin.cons_zero, Fin.cons_succ]
      rw [same_original_end_metric_is_the_actual_product_metric S hGeom side p ht hp]
      change (1 : ℝ) * 0 + SphereIntegration.patchedConeInner Kb (ν : ℝ) b 0 _ = _
      simp [hz]
      exact (Fin.succ_ne_zero j).symm
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [actualEndMetricFrame, Fin.cons_zero, Fin.cons_succ]
      rw [same_original_end_metric_is_the_actual_product_metric S hGeom side p ht hp]
      change (0 : ℝ) * 1 + SphereIntegration.patchedConeInner Kb (ν : ℝ) b _ 0 = _
      simp [hz']
    · simp only [actualEndMetricFrame, Fin.cons_succ]
      rw [same_original_end_metric_is_the_actual_product_metric S hGeom side p ht hp]
      simpa only [Prod.fst, Prod.snd, mul_zero, zero_add, Fin.succ_inj] using
        SphereIntegration.patchedConeFrame_inner Kb hν.ne' z₀ b i j

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
