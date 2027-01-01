import KnotHolonomy.ContractRevision20261021.CoreReindexAlgebra
import KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit
import KnotHolonomy.ContractRevision20261021.CoreApproximation

/-! The SAME original tensor slot permutation extends through the
original core closure. The actual full coefficient function, physical
representative, and whole-jet norm are retained. -/

/-!
E21 UNVERIFIED DRAFT. Every source, output, difference and whole-jet norm
uses the new actual Borel coefficient carrier. Native covariant derivative,
metric trace, slot permutation and bracket remain the original physical
operations. A single core sequence supplies a single limit and its bound;
no conclusion is moved into Raw/Input and no reverse density is assumed.
The old generic linear/bilinear Cauchy lemmas are carrier-independent.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ReindexSequenceLimit
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CoreReindex KnotHolonomy.ContractRevision20261021.CoreReindexAlgebra KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit
open KnotHolonomy.ContractRevision20261021.CoreApproximation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance nativeOriginalTraceSequenceLimitMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalCoreTensorReindex_sequence_limit_bound (p r : ℕ) (e : Fin p ≃ Fin r) (k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (b n)) atTop (𝓝 u.val)) :
    ∃ w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r k,
      Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r k
          (originalCoreTensorReindex S e k (b n))) atTop (𝓝 w.val) ∧
      ‖w.val‖ₑ ≤ ((k+1 : ℕ) : ℝ≥0∞) * ‖u.val‖ₑ := by
  let C : ℝ≥0∞ := ((k+1 : ℕ) : ℝ≥0∞)
  have hC : C < ⊤ := by simp [C]
  let output := fun n => originalCoreTensorReindex S e k (b n)
  let seq : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure r k := fun n =>
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r k (output n)
  have hc : CauchySeq seq := nativeLinearSequence_cauchy
    (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (b n))
    seq u.val hb C hC (fun n m => originalCoreTensorReindex_difference_norm_bound S p r e k (b n) (b m))
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  have hmem : w ∈ KnotHolonomy.ContractRevision20261021.ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r k := by
    change w ∈ closure (range (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r k))
    apply isClosed_closure.mem_of_tendsto hw
    exact Eventually.of_forall (fun n => subset_closure (mem_range_self (output n)))
  refine ⟨⟨w,hmem⟩,hw,?_⟩
  exact nativeLinearSequence_limit_norm
    (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (b n))
    seq u.val w hb hw C hC
    (fun n => originalCoreTensorReindex_jetMap_norm_bound S e k (b n))

#print axioms originalCoreTensorReindex_sequence_limit_bound

end KnotHolonomy.ContractRevision20261021.ReindexSequenceLimit
