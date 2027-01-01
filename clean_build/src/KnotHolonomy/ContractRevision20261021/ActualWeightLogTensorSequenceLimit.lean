import KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorCoreAlgebra
import KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit
import KnotHolonomy.ContractRevision20261021.CoreApproximation

/-! SOURCE ONLY. One actual input core sequence yields one whole-jet
output limit in the prescribed rank-two closure, with the same finite
weight-dependent bound. Actual physical identification is proved separately;
no maximal-weak/core-density equality, Realizes, or Fredholm premise is added. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorSequenceLimit
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualWeightLogTensorMultiplier ActualWeightLogTensorCoreAlgebra CoreApproximation
open KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi) (hS : S.GeometryConditions)

local instance actualWeightLogSequenceMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualWeightLogTensorCore_sequence_limit_bound (k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k (b n)) atTop (𝓝 u.val)) :
    ∃ w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 k,
      Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 k
        (actualWeightLogTensorCore S hphi hS k (b n))) atTop (𝓝 w.val) ∧
      ‖w.val‖ₑ ≤ actualWeightLogTensorBound S hphi hS k * ‖u.val‖ₑ := by
  let C := actualWeightLogTensorBound S hphi hS k
  have hC : C < ⊤ := actualWeightLogTensorBound_lt_top S hphi hS k
  let output := fun n => actualWeightLogTensorCore S hphi hS k (b n)
  let seq : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 2 k :=
    fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k (output n)
  have hc : CauchySeq seq := nativeLinearSequence_cauchy
    (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k (b n)) seq u.val hb C hC
    (fun n m => actualWeightLogTensorCore_difference_bound S hphi hS k (b n) (b m))
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  have hmem : w ∈ KnotHolonomy.ContractRevision20261021.ASDDomains.SobolevJetSet
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k := by
    change w ∈ closure (range (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k))
    apply isClosed_closure.mem_of_tendsto hw
    exact Eventually.of_forall (fun n => subset_closure (mem_range_self (output n)))
  refine ⟨⟨w,hmem⟩,hw,?_⟩
  exact nativeLinearSequence_limit_norm
    (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k (b n)) seq u.val w hb hw C hC
    (fun n => actualWeightLogTensorCore_bound S hphi hS k (b n))

#print axioms actualWeightLogTensorCore_sequence_limit_bound
end KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorSequenceLimit
