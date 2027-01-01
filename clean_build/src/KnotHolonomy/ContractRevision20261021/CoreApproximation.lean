import KnotHolonomy.ContractRevision20261021.ASDDomains
import Mathlib.Topology.Sequences

/-!
The actual E21 core-closure definition supplies ONE sequence of genuine
orbifold tensors whose entire finite jet converges. This is not the converse
maximal-weak density theorem and does not replace physical tensors by unrelated
coordinate approximants. The original Raw, metric, bundle and connection are
shared throughout the sequence.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance coreApproximationMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem sobolev_core_sequence (p k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    ∃ b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k,
      Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (b n)) atTop (𝓝 u.val) := by
  classical
  have hu := u.property
  change u.val ∈ closure (range
    (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k)) at hu
  obtain ⟨v, hv, hconv⟩ := mem_closure_iff_seq_limit.mp hu
  choose b hb using hv
  refine ⟨b, ?_⟩
  have heq : (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (b n)) = v := funext hb
  rw [heq]
  exact hconv

/-- Every coordinate converges along that SAME whole-jet sequence. -/
theorem core_sequence_component_tendsto (p k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (b n)) atTop (𝓝 u.val))
    (j : Fin (k+1)) :
    Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (b n) j) atTop (𝓝 (u.val j)) := by
  exact ((PiLp.continuous_apply 2 _ j).tendsto u.val).comp hb

#print axioms sobolev_core_sequence
#print axioms core_sequence_component_tendsto
end KnotHolonomy.ContractRevision20261021.CoreApproximation
