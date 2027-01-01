import KnotHolonomy.ContractRevision20261021.CoreApproximation
import KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm

/-!
E21 SOURCE CANDIDATE: lower Sobolev order by retaining the very same initial
finite array of L2 jets. The same original core sequence proves membership in
the lower-order closure. Its zero jet and every physical representative with
the same weight are unchanged. This supplies no new geometric assumption and
does not choose an unrelated background, curvature, or weak derivative.
Exact source and fresh all-owned native audit are required before adoption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261021.SobolevOrderRestriction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance orderRestrictionMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The same physical smooth tensor, with only the admitted jet order lowered. -/
def coreOrderRestriction (p low high : ℕ) (h : low ≤ high)
    (a : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p high) :
    OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p low := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact ⟨⟨a.val.val, a.val.property.1,
    fun j => a.val.property.2 ⟨j.val, by omega⟩⟩, a.property⟩

theorem coreOrderRestriction_value (p low high : ℕ) (h : low ≤ high)
    (a : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p high) :
    (coreOrderRestriction S p low high h a).val.val = a.val.val := rfl

/-- Literal finite-coordinate restriction in the actual Hilbert jet arrays. -/
def jetOrderRestriction (p low high : ℕ) (h : low ≤ high)
    (v : JetSpace S.measure p high) : JetSpace S.measure p low :=
  WithLp.toLp 2 (fun j => v ⟨j.val, by omega⟩)

theorem jetOrderRestriction_continuous (p low high : ℕ) (h : low ≤ high) :
    Continuous (jetOrderRestriction S p low high h) := by
  unfold jetOrderRestriction
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  exact PiLp.continuous_apply 2 _ (⟨j.val, by omega⟩ : Fin (high+1))

theorem coreOrderRestriction_jetMap (p low high : ℕ) (h : low ≤ high)
    (a : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p high) :
    jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p low
      (coreOrderRestriction S p low high h a) =
    jetOrderRestriction S p low high h
      (jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p high a) := rfl

theorem jetOrderRestriction_enorm_bound (p low high : ℕ) (h : low ≤ high)
    (v : JetSpace S.measure p high) :
    ‖jetOrderRestriction S p low high h v‖ₑ ≤ (low + 1 : ℝ≥0∞) * ‖v‖ₑ := by
  calc
    ‖jetOrderRestriction S p low high h v‖ₑ ≤
        ∑ j : Fin (low+1), ‖jetOrderRestriction S p low high h v j‖ₑ :=
      nativeFiniteJet_enorm_le_sum _
    _ ≤ ∑ _j : Fin (low+1), ‖v‖ₑ := by
      apply Finset.sum_le_sum
      intro j _
      exact PiLp.enorm_apply_le v ⟨j.val, by omega⟩
    _ = (low + 1 : ℝ≥0∞) * ‖v‖ₑ := by simp

/-- A single original approximating sequence supplies the restricted closure. -/
theorem jetOrderRestriction_mem (p low high : ℕ) (h : low ≤ high)
    (u : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p high) :
    jetOrderRestriction S p low high h u.val ∈
      SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p low := by
  obtain ⟨a,ha⟩ := sobolev_core_sequence S p high u
  have hconv := ((jetOrderRestriction_continuous S p low high h).tendsto u.val).comp ha
  change jetOrderRestriction S p low high h u.val ∈ closure (range
    (jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p low))
  apply isClosed_closure.mem_of_tendsto hconv
  apply Eventually.of_forall
  intro n
  change jetOrderRestriction S p low high h
    (jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p high (a n)) ∈ _
  rw [← coreOrderRestriction_jetMap S p low high h (a n)]
  exact subset_closure (mem_range_self (coreOrderRestriction S p low high h (a n)))

def sobolevOrderRestriction (p low high : ℕ) (h : low ≤ high)
    (u : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p high) :
    Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p low :=
  ⟨jetOrderRestriction S p low high h u.val, jetOrderRestriction_mem S p low high h u⟩

theorem sobolevOrderRestriction_same_jets (p low high : ℕ) (h : low ≤ high)
    (u : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p high) (j : Fin (low+1)) :
    (sobolevOrderRestriction S p low high h u).val j =
      u.val ⟨j.val, by omega⟩ := rfl

theorem sobolevOrderRestriction_enorm_bound (p low high : ℕ) (h : low ≤ high)
    (u : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p high) :
    ‖(sobolevOrderRestriction S p low high h u).val‖ₑ ≤
      (low + 1 : ℝ≥0∞) * ‖u.val‖ₑ :=
  jetOrderRestriction_enorm_bound S p low high h u.val

/-- Every representative of the same input remains the same representative;
no independent lower-order witness replaces it, and the weight is unchanged. -/
theorem sobolevOrderRestriction_physical_iff (p low high : ℕ) (h : low ≤ high)
    (u : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p high)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (a : ASDAdjoint.CovariantTensor S.bundle p) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p low phi
      (sobolevOrderRestriction S p low high h u) a ↔
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p high phi u a := by
  rfl

#print axioms coreOrderRestriction_value
#print axioms coreOrderRestriction_jetMap
#print axioms jetOrderRestriction_continuous
#print axioms jetOrderRestriction_enorm_bound
#print axioms jetOrderRestriction_mem
#print axioms sobolevOrderRestriction_same_jets
#print axioms sobolevOrderRestriction_enorm_bound
#print axioms sobolevOrderRestriction_physical_iff
end KnotHolonomy.ContractRevision20261021.SobolevOrderRestriction
