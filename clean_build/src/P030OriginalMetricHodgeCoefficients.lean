import KnotHolonomy.ContractRevision20261109.SourceMetricHodgeNaturality
import P026HodgeTensorPort

/-! A finite coefficient calculation for the literal old metric Hodge.
The final producer supplies its metric and orientation identities from the
actual original point; no Hodge identity is assumed by this calculation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261109
open SourceMetricHodgeNaturality SourceOrientedHodgeModel SourceActualEndHodgeTransport
open P026Hodge

variable {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem originalMetricHodge_negative_coefficients (g : SmoothMetric (n := 4) M) (p : M)
    (o : TangentSpace (𝓡 4) p [⋀^Fin 4]→L[ℝ] ℝ) (ho : o ≠ 0)
    (E : TangentSpace (𝓡 4) p ≃L[ℝ] (Model 4)) (e : Module.Basis (Fin 4) ℝ (Model 4))
    (G : (Model 4) →L[ℝ] (Model 4) →L[ℝ] ℝ)
    (hG : (actualMetricBilinear g p).toMatrix (e.map E.symm.toLinearEquiv) =
      P026Hodge.metricGram e G)
    (hSign : nativeScalarOrientationSign (o (e.map E.symm.toLinearEquiv)) = -1)
    (T : (Model 4) [⋀^Fin 2]→L[ℝ] V) :
    actualTwoFormFrameCoefficient
      (metricHodge g p o (T.compContinuousLinearMap E.toContinuousLinearMap))
      (e.map E.symm.toLinearEquiv) =
      (-1 : ℝ) • tensorHodgeCoefficients e G T := by
  let c := e.map E.symm.toLinearEquiv
  have hEc (j : Fin 4) : E (c j) = e j := E.apply_symm_apply _
  have hCoeff : actualTwoFormFrameCoefficient (T.compContinuousLinearMap E.toContinuousLinearMap) c =
      actualTwoFormFrameCoefficient T e := by
    funext j
    change T (fun a => E (![c (ASDGeometry.pairFirst j), c (ASDGeometry.pairSecond j)] a)) =
      T ![e (ASDGeometry.pairFirst j), e (ASDGeometry.pairSecond j)]
    apply congrArg (fun a : Fin 2 → (Model 4) => T a)
    funext a
    fin_cases a
    · exact hEc _
    · exact hEc _
  rw [metricHodge_eq_in_actual_basis g p o ho c,
    orientedHodge_coefficients, hG, hSign]
  change (fun j => ((-1 : ℝ) * Real.sqrt (P026Hodge.metricGram e G).det) •
    actualTwoFormCoefficientHodge
      (actualTwoFormCoefficientPullback (P026Hodge.metricGram e G)⁻¹
        (actualTwoFormFrameCoefficient (T.compContinuousLinearMap E.toContinuousLinearMap) c)) j) = _
  rw [hCoeff]
  funext j
  change _ = (-1 : ℝ) • (Real.sqrt (P026Hodge.metricGram e G).det •
    actualTwoFormCoefficientHodge
      (actualTwoFormCoefficientPullback (P026Hodge.metricGram e G)⁻¹
        (actualTwoFormFrameCoefficient T e)) j)
  rw [mul_smul]

#print axioms originalMetricHodge_negative_coefficients
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
