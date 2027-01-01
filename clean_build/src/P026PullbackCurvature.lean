import P026FoundationGG30
import P026GeneralCartan
import P026RetainedCurvature

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature
open P026Connection P026ArrowCurvature
universe u

/-- Actual pullback of both curvature slots by a constant original chart
normalization. The coefficient on the left is dA+[A,A] of GG30's pullback. -/
theorem pullback_operator_curvature {W : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : LocalCoefficients W) (Q : Model 4 ≃L[ℝ] Model 4)
    (z v w : Model 4) (hA : DifferentiableAt ℝ A (Q z)) :
    operatorCurvature (pullbackCoefficients A Q) z v w =
      operatorCurvature A (Q z) (Q v) (Q w) := by
  have hAQ : DifferentiableAt ℝ (pullbackCoefficients A Q) z := by
    exact (hA.comp z Q.differentiableAt).clm_comp
      (differentiableAt_const Q.toContinuousLinearMap)
  have hc : ∀ᶠ y in 𝓝 z, ∀ b a,
      A (Q y) (fderiv ℝ (fun q => Q q) y b) ((ContinuousLinearMap.id ℝ W) a) =
        (ContinuousLinearMap.id ℝ W) (pullbackCoefficients A Q y b a) -
          fderiv ℝ (fun _ : Model 4 => ContinuousLinearMap.id ℝ W) y b a := by
    filter_upwards [] with y
    intro b a
    simp [Q.fderiv, pullbackCoefficients]
  apply ContinuousLinearMap.ext
  intro a
  rw [operatorCurvature_apply, operatorCurvature_apply]
  have h := curvature_change (pullbackCoefficients A Q) A (fun q => Q q)
    (fun _ => ContinuousLinearMap.id ℝ W) z hAQ hA Q.contDiff.contDiffAt
    contDiffAt_const hc v w a
  simpa only [Q.fderiv, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe] using h.symm

theorem native_pullback_operator_curvature
    (A : CoverCoefficients) (Q : Model 4 ≃L[ℝ] Model 4)
    (z v w : Model 4) (hA : DifferentiableAt ℝ A (Q z)) :
    coverOperatorCurvature (pullbackCoefficients A Q) z v w =
      coverOperatorCurvature A (Q z) (Q v) (Q w) :=
  pullback_operator_curvature A Q z v w hA

theorem native_pullback_recovered_curvature
    (A : CoverCoefficients) (Q : Model 4 ≃L[ℝ] Model 4)
    (z v w : Model 4) (hA : DifferentiableAt ℝ A (Q z)) :
    recoveredCoverBilinear (pullbackCoefficients A Q) z v w =
      recoveredCoverBilinear A (Q z) (Q v) (Q w) :=
  congrArg NativeAdjointCurvatureRecovery.curvatureRecovery
    (native_pullback_operator_curvature A Q z v w hA)

#print axioms native_pullback_recovered_curvature
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
