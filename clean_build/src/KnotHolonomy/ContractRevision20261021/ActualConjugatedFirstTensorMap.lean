import KnotHolonomy.ContractRevision20261021.ActualPrincipalDerivativeTerm
import KnotHolonomy.ContractRevision20261021.ActualWeightLogGraphTerm

set_option maxHeartbeats 8000000

/-! SOURCE ONLY. The actual derivative, the same rough background bracket,
and the actual logarithmic correction are added on the same completed
carriers. One bounded map supplies one physical output for every original
core input. That output is the original nativeConjugatedFirstTensor, and
its rescaling is the actual covariantAction on phi times the input.

No Fredholm, index, whole Realizes, trace/self-dual, or final comparison
claim is made here. The regularity of the weight is the original admitted
weight condition. The constants are constructed before the background.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualConjugatedFirstTensorMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open FaithfulCompletion BracketGraphTerm ActualPrincipalDerivativeTerm
open ActualWeightLogGraphTerm ActualWeightLogTensorCoreAlgebra PhysicalAlgebra

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS hphi in
theorem actualConjugatedFirstTensor_boundedMap :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
        (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u a →
        ∃ L : OriginalTensorSobolevModule S 1 S.order →L[ℝ]
            OriginalTensorSobolevModule S 2 (S.order-1),
          (∀ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference S.nativeAdjoint S.order,
            let v := KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 S.order b
            let T := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
              S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight
            KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1) (L v) T ∧
            KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 2 (S.order-1) S.weight (L v)
              (fun q => S.weight q • T q)) ∧
          ∀ v, ‖L v‖ ≤ (C0 + C1 * ‖u.val‖) * ‖v‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨LD,hD,hDn⟩ := originalPrincipalDerivative_nativeContribution S hS
  obtain ⟨CB,hCB,hB⟩ := originalBackgroundBracket_nativeTerm S hS
  obtain ⟨LW,hW,hWn⟩ := actualWeightLog_nativeTerm S hphi hS
    (S.order-1) S.order (Nat.sub_le _ _)
  let CW : ℝ := (actualWeightLogTensorBound S hphi hS (S.order-1)).toReal *
    ((S.order-1 : ℕ)+1 : ℝ)
  let C0 : ℝ := (S.order : ℝ) + CW
  have hC0 : 0 ≤ C0 := by dsimp [C0,CW]; positivity
  refine ⟨C0,CB,hC0,hCB,?_⟩
  intro u a ha
  obtain ⟨LB,hLB,hLBn⟩ := hB u a ha
  let L : OriginalTensorSobolevModule S 1 S.order →L[ℝ]
      OriginalTensorSobolevModule S 2 (S.order-1) := LD + LB + LW
  refine ⟨L,?_,?_⟩
  · intro b
    dsimp only
    let v := KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 S.order b
    let Db := nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val b.val.val b.val.property.1
    let Bb := nativeMixedCommutatorTensor S.bundle a b.val.val
    let Wb := nativeLogTensor S.bundle S.weight b.val.val
    let T := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight
    have hpD := (hD b).1
    have hpB := (hLB b).1
    have hpW := (hW v b.val.val (originalCore_physical_self S 1 S.order b)).1
    have hpDB := revisedPhysicalRealization_add
      S.bundle S.atlas S.adjoint S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1)
      (LD v) (LB v) Db Bb hpD hpB
    have hpAll := revisedPhysicalRealization_add
      S.bundle S.atlas S.adjoint S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1)
      (LD v + LB v) (LW v) (fun q => Db q + Bb q) Wb hpDB hpW
    have hp : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1) (L v) T := by
      exact hpAll
    exact ⟨hp,originalPhysical_rescale S 2 (S.order-1) S.weight (L v) T hp⟩
  · intro v
    calc
      ‖L v‖ = ‖LD v + LB v + LW v‖ := rfl
      _ ≤ (‖LD v‖ + ‖LB v‖) + ‖LW v‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ((S.order : ℝ) * ‖v‖ + CB * ‖u.val‖ * ‖v‖) + CW * ‖v‖ :=
        add_le_add (add_le_add (hDn v) (hLBn v)) (hWn v)
      _ = (C0 + CB * ‖u.val‖) * ‖v‖ := by dsimp [C0]; ring

include hphi in
/-- This is the actual original covariant expression, with phi multiplied
before differentiation, evaluated on every actual tangent pair and fiber
vector. It is the rescaling of the SAME tensor used above. -/
theorem actualConjugatedFirstTensor_rescaled_action
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor
        ASDAdjoint.AdjointModel b)
    (q : ASDGeometry.Complement S.completion)
    (X Y : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _
      ((S.weight q • nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint a b hb S.weight q) ![X,Y]) s =
      KnotHolonomy.FullContracts20261013.ASDLinearization.covariantAction
        S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint a
        (fun r => S.weight r • b r) q X Y s := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  change ASDAdjoint.AdjointFiber.toEnd _
    (S.weight q • nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint a b hb S.weight q ![X,Y]) s = _
  rw [nativeAdjointToEnd_smul_apply,
    nativeConjugatedFirstTensor_represents S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint S.atlas a b hb hphi,
    smul_smul, mul_inv_cancel₀ (hphi.1.2.1 q).1.ne', one_smul]

#print axioms actualConjugatedFirstTensor_boundedMap
#print axioms actualConjugatedFirstTensor_rescaled_action
end KnotHolonomy.ContractRevision20261021.ActualConjugatedFirstTensorMap
