import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionPhysicalVectors
import Pro002Resume.OriginalSignedChartData

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.SignChartTangent (sign)
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionNormalCharts
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionPhysicalVectors

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionUniformizingVectors

variable {K : KnotHolonomy.Unknotting.KnotType.Representative}
  {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K}

theorem same_original_uniformizingSource_under_signed_completion
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ASDGeometry.uniformizingSource (signCompletionGeometry G s) ν (signCompletionNormalChart G s C) =
      ASDGeometry.uniformizingSource G ν C := rfl

theorem same_original_uniformizingMap_under_signed_completion
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ASDGeometry.uniformizingMap (signCompletionGeometry G s) ν (signCompletionNormalChart G s C) =
      ASDGeometry.uniformizingMap G ν C := rfl

/-- The exact parent uniformizing derivative, on its original off-axis
source, changes by the sign at the actual physical point. -/
theorem same_original_uniformizingDerivative_sign_transport
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource G ν C)
    (hn : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.uniformizingDerivative (signCompletionGeometry G s) ν
        (signCompletionNormalChart G s C) z =
      sign (s (ASDGeometry.uniformizingMap G ν C z)) •
        ASDGeometry.uniformizingDerivative G ν C z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hf := ASDGeometry.uniformizingMap_contMDiffAt G ν C hz hn
  have h := actual_mfderiv_into_signedCharts_of_contMDiffAt (𝓡 4) s
    (ASDGeometry.uniformizingMap G ν C) z hf
  simp only [ASDGeometry.uniformizingDerivative,
    same_original_uniformizingMap_under_signed_completion]
  exact h

theorem same_original_offAxisSource_under_signed_completion
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ASDAdjoint.OffAxisSource ν (signCompletionNormalChart G s C) =
      ASDAdjoint.OffAxisSource ν C := rfl

theorem same_original_coverPoint_under_signed_completion
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource ν C) :
    ASDAdjoint.coverPoint ν (signCompletionNormalChart G s C) z =
      ASDAdjoint.coverPoint ν C z := rfl

/-- The original physical off-axis source has a nonzero normal cover coordinate. -/
theorem original_off_axis_chart_point_has_nonzero_normal_projection
    (G : Completion.Geometry d) (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource ν C) :
    ASDGeometry.normalProjection z.val ≠ 0 := by
  intro hz0
  apply z.property.2
  apply (C.surface_iff _ z.property.1).mpr
  simp [ASDGeometry.normalUniformizingCoordinates, hz0,
    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap,
    ASDGeometry.tangentialProjection]

/-- The exact coverTangent used by the original CoverConnectionCondition,
with the identical cover point, cover source and model vector. -/
theorem same_original_coverTangent_sign_transport
    (G : Completion.Geometry d) (s : Completion.Ambient d → Bool)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource ν C) (v : Model 4) :
    ASDAdjoint.coverTangent ν (signCompletionNormalChart G s C) z v =
      sign (s (ASDAdjoint.coverPoint ν C z).val) • ASDAdjoint.coverTangent ν C z v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := same_original_uniformizingDerivative_sign_transport G s ν C z.val
    z.property.1 (original_off_axis_chart_point_has_nonzero_normal_projection G ν C z)
  have hv := congrArg (fun L : Model 4 →L[ℝ] Model 4 =>
    L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) h
  simp only [ContinuousLinearMap.smul_apply] at hv
  simp only [ASDAdjoint.coverTangent, ContinuousLinearMap.comp_apply,
    original_complement_inclusion_inverse_is_identity]
  exact hv

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SignedCompletionUniformizingVectors
