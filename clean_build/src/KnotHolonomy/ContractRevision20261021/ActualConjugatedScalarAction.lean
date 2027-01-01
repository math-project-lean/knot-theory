import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeConjugatedTensor
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast

/-! SOURCE ONLY. The scalar component is the positive metric trace of the
same actual conjugated first tensor. This is exactly the original -d_A*
convention. The original physical variation is phi times b, formed before
differentiation. This carrier-free identity uses no old coefficient Lp
admission, no new input condition, and no independently chosen output.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.ActualConjugatedScalarAction
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hphi in
theorem actualConjugatedScalar_rescaled_action
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (q : ASDGeometry.Complement S.completion) (s : S.bundle.Fiber q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ASDAdjoint.AdjointFiber.toEnd _
      ((S.weight q • nativeTensorTraceLast S.metricData.metric
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint a b hb S.weight) q)
        (fun i => Fin.elim0 i)) s =
      ASDLinearization.negativeCodifferentialAction
        S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint a
        (fun r => S.weight r • b r) q s := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  change ASDAdjoint.AdjointFiber.toEnd _
    (S.weight q • nativeTensorTraceLast S.metricData.metric
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint a b hb S.weight) q
      (fun i => Fin.elim0 i)) s = _
  rw [nativeAdjointToEnd_smul_apply, nativeTensorTraceLast_zero,
    nativeConjugatedFirstTensor_trace_represents S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint S.atlas a b hb hphi,
    smul_smul, mul_inv_cancel₀ (hphi.1.2.1 q).1.ne', one_smul]

#print axioms actualConjugatedScalar_rescaled_action
end KnotHolonomy.ContractRevision20261021.ActualConjugatedScalarAction
