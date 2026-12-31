import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

noncomputable section
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent

theorem same_original_boundary_inclusion_derivative_is_identity
    (Kb : Representative) (b : KnotHolonomy.Family.KnotComplement.Complement Kb) :
    mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb →
        ImmersedCobordism.UnitS3) b = ContinuousLinearMap.id ℝ (Model 3) := by
  exact OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative.actual_open_subtype_inclusion_derivative _ b

/-- The actual endSpatialVector uses the actual inherited open-subtype
charts, so its numerical tangent read is the first product projection. -/
theorem same_original_end_spatial_tangent_is_the_actual_product_projection
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk))
    (u : TangentSpace Completion.ambientEndModel p) :
    ASDGeometry.endSpatialVector G side p hp u = u.1 := by
  dsimp only [ASDGeometry.endSpatialVector]
  rw [same_original_boundary_inclusion_derivative_is_identity]
  exact congrArg (fun L : Model 3 →L[ℝ] Model 3 => L u.1)
    (ContinuousLinearMap.inverse_id (R := ℝ) (M := Model 3))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
