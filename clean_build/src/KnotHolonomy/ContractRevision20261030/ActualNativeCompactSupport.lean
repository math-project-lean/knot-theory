import KnotHolonomy.ContractRevision20261030.ActualNativeCoefficientInner
import KnotHolonomy.ContractRevision20261020.NativeOriginalTensorJetLocality
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeZero
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The three actual compact-support identities needed by the original
weighted and unweighted core pairings. No auxiliary adjoint map or
unweighted-pairing theorem is imported. The proofs are the exact first
three proofs extracted from the protected CP099 PairingSupport draft.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNativeCompactSupport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.TensorReconstruction

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

theorem actualNativeCoefficient_zero_at {p : ℕ}
    (T : CovariantTensor S.bundle p) (q : ASDGeometry.Complement S.completion)
    (hT : T q = 0) :
    nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound.nativeOutputTensorCoefficient_congr_at S.bundle S.adjoint S.metricData.metric
      T (0 : CovariantTensor S.bundle p) q hT]
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (0 : CovariantTensor S.bundle p) q = 0
  rw [weightedTensor_zero]
  rfl

theorem actualNativeScalarSD_zero_at
    (T : CovariantTensor S.bundle 2) (q : ASDGeometry.Complement S.completion)
    (hT : T q = 0) :
    nativeTensorTraceLast S.metricData.metric T q = 0 ∧
      nativeTensorSelfDualOutput S.bundle S.metricData.metric T q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  constructor
  · apply ContinuousMultilinearMap.ext
    intro v
    simp only [nativeTensorTraceLast_apply,hT,ContinuousMultilinearMap.zero_apply,
      Finset.sum_const_zero]
  · have hext : nativeTensorExteriorOutput S.bundle T q = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      change T q (fun i => v i)-T q (fun i => v (Equiv.swap (0 : Fin 2) 1 i)) = 0
      simp only [hT,ContinuousMultilinearMap.zero_apply,sub_self]
    change ((1/2 : ℝ) • (nativeTensorExteriorOutput S.bundle T q +
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        (nativeTensorExteriorOutput S.bundle T q))).toContinuousMultilinearMap = 0
    rw [hext,nativeHodgeAt_zero]
    apply ContinuousMultilinearMap.ext
    intro v
    change (1/2 : ℝ) • ((0 : Fiber S.bundle q) + 0) = 0
    simp only [zero_add,smul_zero]

theorem actualNativeCovariantTensor_zero_off_closed
    (b : CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel b)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsClosed C)
    (hzero : ∀ q ∉ C, b q = 0)
    (q : ASDGeometry.Complement S.completion) (hq : q ∉ C) :
    nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val b hb q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply ContinuousMultilinearMap.ext
  intro v
  exact jetAt_zero_on_open AdjointModel S.metricData.metric S.nativeAdjoint.val
    S.nativeAdjoint.property.1 b hb Cᶜ hC.isOpen_compl hzero 1 q hq v

#print axioms actualNativeCoefficient_zero_at
#print axioms actualNativeScalarSD_zero_at
#print axioms actualNativeCovariantTensor_zero_off_closed
end KnotHolonomy.ContractRevision20261030.ActualNativeCompactSupport
end
