import KnotHolonomy.ContractRevision20261021.CoreDerivativeAlgebra
import KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit
import KnotHolonomy.ContractRevision20261021.CoreApproximation

/-! The actual first derivative of one original approximating core
sequence converges in the SAME whole-jet target. Its members remain in
the prescribed original orbifold core, and the same limit keeps the
uniform principal-derivative bound. -/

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

namespace KnotHolonomy.ContractRevision20261021.DerivativeSequenceLimit
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CoreDerivative KnotHolonomy.ContractRevision20261021.CoreDerivativeAlgebra KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit
open KnotHolonomy.ContractRevision20261021.CoreApproximation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalDerivativeSequenceLimitMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalCoreCovariantDerivative_sequence_limit_bound (p k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1))
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1))
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1) (b n)) atTop (𝓝 u.val)) :
    ∃ w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+1) k,
      Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+1) k
          (originalCoreCovariantDerivative S hS p k (b n))) atTop (𝓝 w.val) ∧
      ‖w.val‖ₑ ≤ (k+1 : ℝ≥0∞) * ‖u.val‖ₑ := by
  let C : ℝ≥0∞ := k+1
  have hC : C < ⊤ := by
    simp [C]
  let output := fun n => originalCoreCovariantDerivative S hS p k (b n)
  let seq : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure (p+1) k := fun n =>
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+1) k (output n)
  have hc : CauchySeq seq := nativeLinearSequence_cauchy
    (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1) (b n))
    seq u.val hb C hC (fun n m => originalCoreCovariantDerivative_difference_norm_bound S hS p k (b n) (b m))
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  have hmem : w ∈ KnotHolonomy.ContractRevision20261021.ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+1) k := by
    change w ∈ closure (range (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+1) k))
    apply isClosed_closure.mem_of_tendsto hw
    exact Eventually.of_forall (fun n => subset_closure (mem_range_self (output n)))
  refine ⟨⟨w,hmem⟩,hw,?_⟩
  exact nativeLinearSequence_limit_norm
    (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1) (b n))
    seq u.val w hb hw C hC
    (fun n => originalCoreCovariantDerivative_jetMap_norm_bound S hS p k (b n))

#print axioms originalCoreCovariantDerivative_sequence_limit_bound

end KnotHolonomy.ContractRevision20261021.DerivativeSequenceLimit
