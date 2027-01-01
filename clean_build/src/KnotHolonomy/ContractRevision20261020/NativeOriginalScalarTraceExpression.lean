import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreDerivative
import KnotHolonomy.ContractRevision20261020.NativeOriginalBracketGraphTerm
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast

/-! Identification of the literal scalar graph expression. The native
reference derivative and rough bracket have the original positive trace
sign. Multiplication by the prescribed phi introduces the actual same
logarithmic contraction; this term is retained explicitly. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalScalarTraceExpression
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeWeakCurvatureConstruction NativeTensorTraceLast

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def originalReferenceBracketFirstTensor
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor ASDAdjoint.AdjointModel b) : ASDAdjoint.CovariantTensor S.bundle 2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact fun q => nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val b hb q + nativeMixedCommutatorTensor S.bundle a b q

theorem originalReferenceBracketFirstTensor_apply
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor ASDAdjoint.AdjointModel b)
    (q : ASDGeometry.Complement S.completion) (X Y : TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    originalReferenceBracketFirstTensor S a b hb q ![X,Y] =
      jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b 1 q ![X,Y] +
        actualCommutator (S.bundle.Fiber q) (a q ![X]) (b q ![Y]) := rfl

theorem originalReferenceBracketFirstTensor_represents
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor ASDAdjoint.AdjointModel b)
    (q : ASDGeometry.Complement S.completion) (X Y : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (originalReferenceBracketFirstTensor S a b hb q ![X,Y]) s =
      ASDLinearization.covariantAction S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint a b q X Y s := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [originalReferenceBracketFirstTensor_apply,nativeAdjointToEnd_add_apply]
  simp only [actualCommutator_apply,ASDLinearization.covariantAction]
  abel

/-- This is the exact ordinary -d_A* sign, namely positive metric trace. -/
theorem originalReferenceBracketTrace_represents
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor ASDAdjoint.AdjointModel b)
    (q : ASDGeometry.Complement S.completion) (s : S.bundle.Fiber q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ASDAdjoint.AdjointFiber.toEnd _
      (nativeTensorTraceLast S.metricData.metric (originalReferenceBracketFirstTensor S a b hb)
        q (fun i => Fin.elim0 i)) s =
      ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint a b q s := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [nativeTensorTraceLast_zero]
  simp only [actualMetricTraceTensor,ContinuousMultilinearMap.constOfIsEmpty_apply,
    nativeAdjointToEnd_sum_apply,nativeAdjointToEnd_smul_apply,
    originalReferenceBracketFirstTensor_represents,ASDLinearization.negativeCodifferentialAction]

/-- The remaining phi term is the literal logarithmic contraction of
the same input b. The same original phi is multiplied before taking
the operator in the right-hand side. -/
theorem originalScalarTrace_plusLog_represents
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement S.completion → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas reducible delta phi)
    (q : ASDGeometry.Complement S.completion) (s : S.bundle.Fiber q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ASDAdjoint.AdjointFiber.toEnd _
      (phi q • (nativeTensorTraceLast S.metricData.metric
          (originalReferenceBracketFirstTensor S a b hb) q (fun i => Fin.elim0 i) +
        nativeLogContractionTensor S.bundle S.metricData.metric phi b q (fun i => Fin.elim0 i))) s =
      ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint a (fun r => phi r • b r) q s := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [nativeAdjointToEnd_smul_apply,nativeAdjointToEnd_add_apply,
    originalReferenceBracketTrace_represents]
  simp only [nativeLogContractionTensor,ContinuousMultilinearMap.constOfIsEmpty_apply]
  have h := nativeNegativeCodifferentialAction_conjugated_tensor S.bundle S.atlas S.adjoint
    S.metricData.metric S.reference S.nativeAdjoint a b hb hphi q s
  rw [← h,smul_smul,mul_inv_cancel₀ ((hphi.1.2.1 q).1.ne'),one_smul]

#print axioms originalReferenceBracketTrace_represents
#print axioms originalScalarTrace_plusLog_represents

end KnotHolonomy.ContractRevision20261020.NativeOriginalScalarTraceExpression
