import KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations
import KnotHolonomy.ContractRevision20261021.CoreApproximation
import KnotHolonomy.ContractRevision20261021.TraceSequenceLimit
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence

/-! The same whole-jet limit physically represents the literal trace of
every actual representative of its source. This places metric trace in
the original closure and retains the whole-jet bound on that same output. -/
/-!
E21 UNVERIFIED SOURCE. The source and target are the new actual whole-jet
closures. The SAME core sequence supplies one output, its whole-jet bound,
and its actual physical trace, reindexing, or weak covariant derivative.
The fixed coefficient operations are rederived in the new actual metric
frames; no old non-Borel vector Lp identification is used. Native physical
operators themselves are unchanged. Exact-source native checking and a
fresh owned-declaration audit are required before adoption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.CompletedTrace
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast KnotHolonomy.ContractRevision20261020.NativeTensorTraceLp KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit
open KnotHolonomy.ContractRevision20261021.CoreTrace KnotHolonomy.ContractRevision20261021.TraceSequenceLimit KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.CoreApproximation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalCompletedTraceMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalTrace_sequence_zero_coefficient (p k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k)
    (w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k)
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k (b n)) atTop (𝓝 u.val))
    (hw : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k
        (originalCoreTensorTrace S hS p k (b n))) atTop (𝓝 w.val)) :
    ∀ᵐ q ∂S.measure, w.val 0 q =
      nativeTraceCoefficient 4 KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension p (u.val 0 q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let c := fun n => originalCoreTensorTrace S hS p k (b n)
  have hb0 := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint (p+2) k b u.val hb 0
  have hc0 := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint p k c w.val hw 0
  apply nativeContinuous_of_L2_limits S.measure
    (nativeTraceCoefficient 4 KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension p)
    (nativeTraceCoefficient_continuous 4 KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension p)
    (fun n => KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (b n).val.val 0)
    (fun n => KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (c n).val.val 0)
    (u.val 0) (w.val 0) hb0 hc0
  intro n
  apply Eventually.of_forall
  intro q
  rw [nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint,
    nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint]
  exact KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations.weightedTensor_trace_coefficient ASDAdjoint.AdjointModel
    S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (b n).val.val (fun _ => 1) q

theorem originalTrace_sequence_physical (p k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k)
    (w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k)
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k (b n)) atTop (𝓝 u.val))
    (hw : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k
        (originalCoreTensorTrace S hS p k (b n))) atTop (𝓝 w.val))
    (a : ASDAdjoint.CovariantTensor S.bundle (p+2))
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k (fun _ => 1) u a) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) w
        (nativeTensorTraceLast S.metricData.metric a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hzero := originalTrace_sequence_zero_coefficient S hS p k u w b hb hw
  filter_upwards [hzero,ha] with q hwq haq
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (nativeTensorTraceLast S.metricData.metric a) q = (1 : ℝ) • w.val 0 q
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) a q = (1 : ℝ) • u.val 0 q at haq
  rw [one_smul] at haq ⊢
  rw [KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations.weightedTensor_trace_coefficient,haq]
  exact hwq.symm

include hS in
/-- One actual completed output carries both the literal physical trace
and the bound in the unchanged original whole-jet Hilbert norm. -/
theorem originalSobolevTrace_exists_bound (p k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k)
    (a : ASDAdjoint.CovariantTensor S.bundle (p+2))
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k (fun _ => 1) u a) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k,
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) w
          (nativeTensorTraceLast S.metricData.metric a) ∧
      ‖w.val‖ₑ ≤ (((k+1 : ℕ) : ℝ≥0∞) * 2) * ‖u.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨b,hb⟩ := sobolev_core_sequence S (p+2) k u
  obtain ⟨w,hw,hnorm⟩ := originalCoreTensorTrace_sequence_limit_bound S hS p k u b hb
  exact ⟨w,originalTrace_sequence_physical S hS p k u w b hb hw a ha,hnorm⟩

#print axioms originalTrace_sequence_physical
#print axioms originalSobolevTrace_exists_bound

end KnotHolonomy.ContractRevision20261021.CompletedTrace
