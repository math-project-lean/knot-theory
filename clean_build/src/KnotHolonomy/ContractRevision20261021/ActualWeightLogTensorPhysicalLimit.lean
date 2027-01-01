import KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorSequenceLimit
import KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorCoefficient
import KnotHolonomy.ContractRevision20261021.FiberwiseContinuousProductLimit
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence

/-! SOURCE ONLY. The SAME input core sequence and SAME whole-jet output
limit are identified pointwise along a common almost-everywhere subsequence.
The fixed-q coefficient map is continuous; the base-point dependence may
be merely Borel. The auxiliary first input is zero, so the actual lambda
itself is never assumed globally L2. Every actual representative of one
input gives the same physical output and the same whole-jet bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorPhysicalLimit
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CovariantSobolev CovariantWeakSobolev ActualWeightLogTensorRegularity
open ActualWeightLogTensorMultiplier ActualWeightLogTensorCoreAlgebra
open ActualWeightLogTensorSequenceLimit ActualWeightLogTensorCoefficient
open FiberwiseContinuousProductLimit CoreGraphSequence CoreApproximation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi) (hS : S.GeometryConditions)

local instance actualWeightLogPhysicalLimitMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualWeightLogTensor_sequence_zero_coefficient (k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k)
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k (b n)) atTop (𝓝 u.val))
    (hw : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k
      (actualWeightLogTensorCore S hphi hS k (b n))) atTop (𝓝 w.val)) :
    ∀ᵐ q ∂S.measure, w.val 0 q =
      actualWeightLogTensorCoefficient S (phi := phi) q (u.val 0 q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let c := fun n => actualWeightLogTensorCore S hphi hS k (b n)
  have hb0 := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint 1 k b u.val hb 0
  have hc0 := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint 2 k c w.val hw 0
  apply fiberwiseContinuousProduct_of_L2_limits S.measure
    (fun q (_ : ℝ) v => actualWeightLogTensorCoefficient S (phi := phi) q v)
    (fun q => (actualWeightLogTensorCoefficient_continuous S (phi := phi) q).comp continuous_snd)
    (fun _ _ => (0 : ℝ))
    (fun n => KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (b n).val.val 0)
    (fun n => KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (c n).val.val 0)
    (fun _ => (0 : ℝ)) (u.val 0) (w.val 0) (by simpa using tendsto_const_nhds) hb0 hc0
  intro n
  apply Eventually.of_forall
  intro q
  rw [nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint,
    nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint]
  exact actualWeightLogTensorProduct_coefficient_formula S hphi (b n).val.val q

theorem actualWeightLogTensor_sequence_physical (k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k)
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k (b n)) atTop (𝓝 u.val))
    (hw : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k
      (actualWeightLogTensorCore S hphi hS k (b n))) atTop (𝓝 w.val))
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1) u a) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) w
      (actualWeightLogTensorProduct S hphi a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hzero := actualWeightLogTensor_sequence_zero_coefficient S hphi hS k u w b hb hw
  filter_upwards [hzero,ha] with q hwq haq
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
    (actualWeightLogTensorProduct S hphi a) q = (1 : ℝ) • w.val 0 q
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
    a q = (1 : ℝ) • u.val 0 q at haq
  rw [one_smul] at haq ⊢
  rw [actualWeightLogTensorProduct_coefficient_formula,haq]
  exact hwq.symm

theorem actualWeightLogTensor_completed_exists_bound (k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1) u a) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 k,
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) w
        (actualWeightLogTensorProduct S hphi a) ∧
      ‖w.val‖ₑ ≤ actualWeightLogTensorBound S hphi hS k * ‖u.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨b,hb⟩ := sobolev_core_sequence S 1 k u
  obtain ⟨w,hw,hnorm⟩ := actualWeightLogTensorCore_sequence_limit_bound S hphi hS k u b hb
  exact ⟨w,actualWeightLogTensor_sequence_physical S hphi hS k u w b hb hw a ha,hnorm⟩

#print axioms actualWeightLogTensor_sequence_zero_coefficient
#print axioms actualWeightLogTensor_sequence_physical
#print axioms actualWeightLogTensor_completed_exists_bound
end KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorPhysicalLimit
