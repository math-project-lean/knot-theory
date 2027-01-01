import KnotHolonomy.ContractRevision20261021.ActualConjugatedFirstTensorMap
import KnotHolonomy.ContractRevision20261021.ActualConjugatedScalarAction
import KnotHolonomy.ContractRevision20261021.TraceLinearMap

set_option maxHeartbeats 8000000

/-! SOURCE ONLY. Composition with the intrinsic metric trace constructs
the actual scalar component on the already fixed completed jet carriers.
The SAME L0 value supplies its whole-jet bound, unweighted representative,
weighted physical representative, and scalar target membership. Its
physical action is literally the original negativeCodifferentialAction.

This is one component of the actual graph. It does not supply the self-dual
component, whole Realizes, Fredholmness, index, or final comparison. No
conclusion has been made a hypothesis of Input or of Raw.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualConjugatedScalarMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open FaithfulCompletion BracketGraphTerm ActualConjugatedFirstTensorMap
open ActualConjugatedScalarAction TraceLinearMap ScalarTarget

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS hphi in
theorem actualConjugatedScalar_boundedMap :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
        (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u a →
        ∃ L0 : OriginalTensorSobolevModule S 1 S.order →L[ℝ]
            OriginalTensorSobolevModule S 0 (S.order-1),
          (∀ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference S.nativeAdjoint S.order,
            let v := KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 S.order b
            let T := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
              S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight
            let R0 := nativeTensorTraceLast S.metricData.metric T
            KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 0 (S.order-1) (fun _ => 1) (L0 v) R0 ∧
            KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 0 (S.order-1) S.weight (L0 v)
              (fun q => S.weight q • R0 q) ∧
            WithLp.toLp 2 ((L0 v).val,
              (0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace
                S.measure 2 (S.order-1))) ∈
              KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSet
                S.bundle S.adjoint S.atlas S.metricData.metric S.measure
                S.reference S.nativeAdjoint S.order ∧
            ∀ (q : ASDGeometry.Complement S.completion) (s : S.bundle.Fiber q),
              ASDAdjoint.AdjointFiber.toEnd _
                ((S.weight q • R0 q) (fun i => Fin.elim0 i)) s =
                KnotHolonomy.FullContracts20261013.ASDLinearization.negativeCodifferentialAction
                  S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint a
                  (fun r => S.weight r • b.val.val r) q s) ∧
          ∀ v, ‖L0 v‖ ≤ (C0 + C1 * ‖u.val‖) * ‖v‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨C0,C1,hC0,hC1,hL⟩ := actualConjugatedFirstTensor_boundedMap S hS hphi
  let CT : ℝ := (((S.order-1)+1 : ℕ) : ℝ) * 2
  have hCT : 0 ≤ CT := by dsimp [CT]; positivity
  refine ⟨CT*C0,CT*C1,mul_nonneg hCT hC0,mul_nonneg hCT hC1,?_⟩
  intro u a ha
  obtain ⟨L,hphysical,hnorm⟩ := hL u a ha
  let L0 : OriginalTensorSobolevModule S 1 S.order →L[ℝ]
      OriginalTensorSobolevModule S 0 (S.order-1) :=
    (originalSobolevTraceMap S hS 0 (S.order-1)).comp L
  refine ⟨L0,?_,?_⟩
  · intro b
    dsimp only
    let v := KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 S.order b
    let T := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight
    let R0 := nativeTensorTraceLast S.metricData.metric T
    have hp := originalSobolevTraceMap_physical S hS 0 (S.order-1)
      (L v) T ((hphysical b).1)
    refine ⟨hp,originalPhysical_rescale S 0 (S.order-1) S.weight (L0 v) R0 hp,
      originalScalar_in_target S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order (L0 v),?_⟩
    intro q s
    exact actualConjugatedScalar_rescaled_action S hphi a b.val.val b.val.property.1 q s
  · intro v
    calc
      ‖L0 v‖ ≤ CT * ‖L v‖ :=
        originalSobolevTraceMap_norm_bound S hS 0 (S.order-1) (L v)
      _ ≤ CT * ((C0 + C1 * ‖u.val‖) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hnorm v) hCT
      _ = (CT*C0 + CT*C1*‖u.val‖) * ‖v‖ := by ring

#print axioms actualConjugatedScalar_boundedMap
end KnotHolonomy.ContractRevision20261021.ActualConjugatedScalarMap
