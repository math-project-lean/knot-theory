import KnotHolonomy.ContractRevision20261109.SourceMetricHodgeNaturality
import KnotHolonomy.ContractRevision20261111.SourceActualOrdinaryCapHodge001

/-! The original positive formula and the physical outgoing negative
orientation remain distinct. This is an identity of the literal original
metricHodge at one point, not a new Hodge definition or a change of SOURCE. -/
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
open KnotHolonomy.FullContracts20261013 CovariantSobolev FloerObjects
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261109
open SourceMetricHodgeNaturality SourceOrientedHodgeModel SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261111.SourceActualOrdinaryCapHodge001

variable {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem originalMetricHodge_negative_orientation (g : SmoothMetric (n := 4) M) (x : M)
    (o : TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ) (ho : o ≠ 0)
    (A : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] V) :
    metricHodge g x (-o) A = - metricHodge g x o A := by
  let e := actualMetricBasis g x
  have hn : o e ≠ 0 := nativeTopForm_basis_ne_zero e o ho
  have hs : nativeScalarOrientationSign ((-o) e) = - nativeScalarOrientationSign (o e) := by
    change nativeScalarOrientationSign (-o e) = -nativeScalarOrientationSign (o e)
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · simp only [nativeScalarOrientationSign, if_pos (neg_pos.mpr hneg), if_neg (not_lt_of_gt hneg)]
      norm_num
    · simp only [nativeScalarOrientationSign, if_neg (not_lt_of_gt (neg_neg_of_pos hpos)), if_pos hpos]
  apply actualTwoFormFrameCoefficient_injective e
  have hminus := metricHodge_coefficients g x (-o) A
  have hplus := metricHodge_coefficients g x o A
  funext k
  have hm := congrFun hminus k
  have hp := congrFun hplus k
  change metricHodge g x (-o) A ![e (ASDGeometry.pairFirst k), e (ASDGeometry.pairSecond k)] =
    -(metricHodge g x o A ![e (ASDGeometry.pairFirst k), e (ASDGeometry.pairSecond k)])
  exact hm.trans ((congrArg (fun r : ℝ => r •
    actualTwoFormCoefficientHodge (actualTwoFormFrameCoefficient A e) k) hs).trans
    ((neg_smul (nativeScalarOrientationSign (o e))
      (actualTwoFormCoefficientHodge (actualTwoFormFrameCoefficient A e) k)).trans
      (congrArg Neg.neg hp).symm))

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledPositiveOrientation
open KnotHolonomy.ContractRevision20261111.SourceActualOrdinaryCapHodge001
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapComplement

theorem outgoingPhysicalHodge_preserves_positive_formula_with_minus
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (g : SmoothMetric (n := 4) (outgoingComplementOpen x d))
    (p : outgoingComplementOpen x d)
    (A : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] V) :
    metricHodge g p (actualOutgoingOrdinarySignedOrientation x d p) A =
      - metricHodge g p
        (physicalFourVolume.compContinuousLinearMap
          (actualOutgoingOrdinaryAmbientDerivative x d p).toContinuousLinearMap) A := by
  exact originalMetricHodge_negative_orientation g p
    (physicalFourVolume.compContinuousLinearMap
      (actualOutgoingOrdinaryAmbientDerivative x d p).toContinuousLinearMap)
    (actualPhysicalFourVolume_pullback_nonzero (actualOutgoingOrdinaryAmbientDerivative x d p)) A

#print axioms originalMetricHodge_negative_orientation
#print axioms outgoingPhysicalHodge_preserves_positive_formula_with_minus
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
