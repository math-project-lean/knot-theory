import KnotHolonomy.ContractRevision20261030.ActualNativeCoefficientInner
import KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualJet
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The needed physical duality in the SAME E21 coefficient normalization.
The actual target is alternating/self-dual for the original metric. Its
pairing with the original self-dual exterior output is TWICE its pairing
with the original rank-two tensor. The original verified ordered Hodge
pairing and alternation algebra supply that factor.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNativeSelfDualPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualJet
open KnotHolonomy.ContractRevision20261030.ActualNativeCoefficientInner

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

private theorem orderedPairing_symm
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A B : V [⋀^Fin 2]→L[ℝ] W) (e : Fin 4 → V) :
    orderedTwoPairing A B e = orderedTwoPairing B A e := by
  unfold orderedTwoPairing
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact real_inner_comm _ _

/-- Exact ordered-tensor factor two for an actual self-dual representative.
The condition is only at the physical point being evaluated. -/
theorem actualNativeSelfDualOutput_inner
    (T : ASDAdjoint.CovariantTensor S.bundle 2) (F : ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion)
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q) :
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun x => (F x).toContinuousMultilinearMap) q) =
      2 * inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q)
        (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (fun x => (F x).toContinuousMultilinearMap) q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let e := metricFrame S.metricData.metric q
  let A := antisymmetricDerivative (S.bundle.Fiber q) (T q)
  have hprojection :
      orderedTwoPairing ((1/2 : ℝ) •
        (A+ASDGeometry.hodgeAt S.completion S.metricData.metric q A)) (F q) e =
      orderedTwoPairing A (F q) e := by
    rw [orderedPairing_symm,
      actualSelfDualProjection_pairing S.completion S.metricData.metric q (F q) A hF,
      orderedPairing_symm]
  have halt := orderedTensor_alternation_pairing
    (fun i j => T q ![e i,e j]) (fun i j => F q ![e i,e j])
    (fun i j => actualTwoForm_swap (F q) (e i) (e j))
  have ha : orderedTwoPairing A (F q) e =
      2 * (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T q ![e i,e j]) (F q ![e i,e j])) := by
    simpa only [orderedTwoPairing,A,antisymmetricDerivative_apply] using halt.symm
  rw [actualNativeTwoTensorCoefficient_inner,actualNativeTwoTensorCoefficient_inner]
  change orderedTwoPairing ((1/2 : ℝ) •
    (A+ASDGeometry.hodgeAt S.completion S.metricData.metric q A)) (F q) e = _
  exact hprojection.trans ha

theorem actualNativeTraceOutput_inner
    (T : ASDAdjoint.CovariantTensor S.bundle 2)
    (b : ASDAdjoint.CovariantTensor S.bundle 0)
    (q : ASDGeometry.Complement S.completion) :
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) q)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b q) =
      inner ℝ (∑ i : Fin 4, T q ![metricFrame S.metricData.metric q i,
        metricFrame S.metricData.metric q i]) (b q ![]) := by
  rw [actualNativeScalarCoefficient_inner,nativeTensorTraceLast_apply]
  apply congrArg (fun v => inner ℝ v (b q ![]))
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The exact scalar plus self-dual physical pairing used by the original
core annihilator. No rescaling of either target component is hidden. -/
theorem actualNativeTargetPairing_eq_metric
    (T : ASDAdjoint.CovariantTensor S.bundle 2)
    (b : ASDAdjoint.CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion)
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q) :
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) q)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b q) +
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun x => (F x).toContinuousMultilinearMap) q) =
    inner ℝ (∑ i : Fin 4, T q ![metricFrame S.metricData.metric q i,
      metricFrame S.metricData.metric q i]) (b q ![]) +
      2 * (∑ i : Fin 4, ∑ j : Fin 4,
        inner ℝ (T q ![metricFrame S.metricData.metric q i,metricFrame S.metricData.metric q j])
          (F q ![metricFrame S.metricData.metric q i,metricFrame S.metricData.metric q j])) := by
  rw [actualNativeTraceOutput_inner,actualNativeSelfDualOutput_inner S T F q hF,
    actualNativeTwoTensorCoefficient_inner]
  rfl

#print axioms actualNativeSelfDualOutput_inner
#print axioms actualNativeTraceOutput_inner
#print axioms actualNativeTargetPairing_eq_metric
end KnotHolonomy.ContractRevision20261030.ActualNativeSelfDualPairing
end
