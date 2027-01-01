import KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations
import KnotHolonomy.ContractRevision20261021.CoreApproximation
import KnotHolonomy.ContractRevision20261021.ReindexSequenceLimit
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence

/-! The SAME original tensor slot permutation extends through the
original core closure. The actual full coefficient function, physical
representative, and whole-jet norm are retained. -/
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

namespace KnotHolonomy.ContractRevision20261021.CompletedReindex
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261020.NativeTensorReindexLp KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit
open KnotHolonomy.ContractRevision20261021.CoreReindex KnotHolonomy.ContractRevision20261021.ReindexSequenceLimit KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.CoreApproximation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance nativeOriginalCompletedTraceMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalReindex_sequence_zero_coefficient (p r : ℕ) (e : Fin p ≃ Fin r) (k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r k)
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (b n)) atTop (𝓝 u.val))
    (hw : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r k
        (originalCoreTensorReindex S e k (b n))) atTop (𝓝 w.val)) :
    ∀ᵐ q ∂S.measure, w.val 0 q =
      nativeReindexCoefficient 4 KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension e (u.val 0 q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let c := fun n => originalCoreTensorReindex S e k (b n)
  have hb0 := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint p k b u.val hb 0
  have hc0 := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint r k c w.val hw 0
  apply nativeContinuous_of_L2_limits S.measure
    (nativeReindexCoefficient 4 KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension e)
    (nativeReindexCoefficient_continuous 4 KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension e)
    (fun n => KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (b n).val.val 0)
    (fun n => KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (c n).val.val 0)
    (u.val 0) (w.val 0) hb0 hc0
  intro n
  apply Eventually.of_forall
  intro q
  exact KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations.weightedJet_reindex_coefficient ASDAdjoint.AdjointModel
    S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.nativeAdjoint.val
    e (b n).val.val (fun _ => 1) 0 q

theorem originalReindex_sequence_physical (p r : ℕ) (e : Fin p ≃ Fin r) (k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r k)
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (b n)) atTop (𝓝 u.val))
    (hw : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r k
        (originalCoreTensorReindex S e k (b n))) atTop (𝓝 w.val))
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) u a) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r k (fun _ => 1) w
        (nativeTensorReindex e a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hzero := originalReindex_sequence_zero_coefficient S p r e k u w b hb hw
  filter_upwards [hzero,ha] with q hwq haq
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (nativeTensorReindex e a) q = (1 : ℝ) • w.val 0 q
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) a q = (1 : ℝ) • u.val 0 q at haq
  rw [one_smul] at haq ⊢
  have hcoef := KnotHolonomy.ContractRevision20261021.TensorCoordinateOperations.weightedJet_reindex_coefficient ASDAdjoint.AdjointModel
    S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.nativeAdjoint.val e a (fun _ => 1) 0 q
  rw [nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint,
    nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint] at hcoef
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (nativeTensorReindex e a) q =
    nativeReindexCoefficient 4 KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension e
      (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) a q) at hcoef
  rw [hcoef,haq]
  exact hwq.symm

/-- One actual completed output carries both the literal physical slot permutation
and the bound in the unchanged original whole-jet Hilbert norm. -/
theorem originalSobolevReindex_exists_bound (p r : ℕ) (e : Fin p ≃ Fin r) (k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) u a) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r k,
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r k (fun _ => 1) w
          (nativeTensorReindex e a) ∧
      ‖w.val‖ₑ ≤ ((k+1 : ℕ) : ℝ≥0∞) * ‖u.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨b,hb⟩ := sobolev_core_sequence S p k u
  obtain ⟨w,hw,hnorm⟩ := originalCoreTensorReindex_sequence_limit_bound S p r e k u b hb
  exact ⟨w,originalReindex_sequence_physical S p r e k u w b hb hw a ha,hnorm⟩

#print axioms originalReindex_sequence_physical
#print axioms originalSobolevReindex_exists_bound

end KnotHolonomy.ContractRevision20261021.CompletedReindex
