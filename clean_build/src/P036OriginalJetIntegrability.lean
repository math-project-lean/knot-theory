import P036OriginalJetNorm
import P036OriginalTargetSpace

/-! Integrability of every literal original physical squared jet norm is
derived from the full-native compact core and the original full measure. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalJetIntegrability
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalJetNorm
open KnotHolonomy.P036OriginalTargetSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

variable {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (s : OriginalCore S r R)
include hS

theorem finite_energy_eq_pairingField (m : ℕ) (q : ASDGeometry.Complement S.completion) :
    (∑ n ∈ Finset.range (m+1),
      ‖ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (physicalTensor S R s) n q‖ ^ 2) =
      pairingField S hS m s s q.val := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  have hh := (P036OriginalJetPairing.field_spec
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS)
    (originalNativeAtlas_lift_complete S) m (originalFullMeasure S) s s).2.2.2
      (Sum.inr q) (regularCenter S q) (regularCenter_mem S q)
  have hp : (originalNativeAtlas S).projection (Sum.inr q) (regularCenter S q) = q.val :=
    congrArg Subtype.val (regularCenter_point S q)
  rw [hp] at hh
  change pairingField S hS m s s q.val = _ at hh
  rw [hh]
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro n hn
  exact physical_weightedJet_norm_sq S hS R s n q

theorem finite_energy_integrable (m : ℕ) :
    Integrable (fun q : ASDGeometry.Complement S.completion =>
      ∑ n ∈ Finset.range (m+1),
      ‖ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (physicalTensor S R s) n q‖ ^ 2) S.measure := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  have hh := (P036OriginalJetPairing.field_spec
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS)
    (originalNativeAtlas_lift_complete S) m (originalFullMeasure S) s s).2.2.1
  have hInt : Integrable (fun q : ASDGeometry.Complement S.completion =>
      pairingField S hS m s s q.val) S.measure :=
    (originalFullMeasure_integrable_iff S _).mp hh
  exact hInt.congr (Filter.Eventually.of_forall (fun q =>
    (finite_energy_eq_pairingField S hS R s m q).symm))

/-- Every finite squared jet norm is integrable on the same original
complement measure, without a regular-weight or finite-core premise. -/
theorem physical_weightedJet_sq_integrable (n : ℕ) :
    Integrable (fun q : ASDGeometry.Complement S.completion =>
      ‖ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (physicalTensor S R s) n q‖ ^ 2) S.measure := by
  cases n with
  | zero => simpa using finite_energy_integrable S hS R s 0
  | succ n =>
    have hh := (finite_energy_integrable S hS R s (n+1)).sub
      (finite_energy_integrable S hS R s n)
    exact hh.congr (Filter.Eventually.of_forall (fun q => by
      simp only [Pi.sub_apply, Finset.sum_range_succ, add_sub_cancel_left]))

theorem finite_energy_integral (m : ℕ) :
    (∫ q : ASDGeometry.Complement S.completion,
      (∑ n ∈ Finset.range (m+1),
      ‖ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (physicalTensor S R s) n q‖ ^ 2) ∂S.measure) =
      (orderedForm S hS m r R).inner s s := by
  simp_rw [finite_energy_eq_pairingField S hS R s m]
  exact (originalFullMeasure_integral S (pairingField S hS m s s)).symm

#print axioms physical_weightedJet_sq_integrable
#print axioms finite_energy_integral
end KnotHolonomy.P036OriginalJetIntegrability
