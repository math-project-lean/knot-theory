import KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
import KnotHolonomy.ContractRevision20261021.CompletedTrace
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion
import KnotHolonomy.ContractRevision20261021.ScalarTarget

/-! Metric trace as one bounded linear map on the prescribed original
completed jet spaces. Physical representatives are identified by the
already proved zero-jet faithfulness. Rank-two trace composes directly
with the original scalar target injection. -/
/-!
E21 UNVERIFIED SOURCE. These maps have the exact revised core-closure
carriers, actual physical operators, original whole-jet norms, and one
output for each input. Linearity uses proved zero-jet faithfulness, not
an independent witness for each algebra law. The scalar injection uses
one genuine scalar core sequence and the actual zero self-dual tensor.
All statements require exact-source native checking and a fresh audit.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.TraceLinearMap
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast KnotHolonomy.ContractRevision20261021.CompletedTrace
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily KnotHolonomy.ContractRevision20261021.ScalarTarget

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalTraceLinearMapMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalSobolevTrace_boundedLinear (p k : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ L : OriginalTensorSobolevModule S (p+2) k →L[ℝ] OriginalTensorSobolevModule S p k,
      (∀ (u : OriginalTensorSobolevModule S (p+2) k)
        (a : ASDAdjoint.CovariantTensor S.bundle (p+2)),
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint (p+2) k (fun _ => 1) u a →
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (L u)
            (nativeTensorTraceLast S.metricData.metric a)) ∧
      ∀ u, ‖L u‖ ≤ (((k+1 : ℕ) : ℝ)*2)*‖u‖ := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let C : ℝ≥0∞ := ((k+1 : ℕ) : ℝ≥0∞)*2
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by norm_num)
  let B : OriginalTensorSobolevModule S (p+2) k → ASDAdjoint.CovariantTensor S.bundle (p+2) :=
    fun u => (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume (p+2) k u).val 0
  have hB (u : OriginalTensorSobolevModule S (p+2) k) :
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+2) k (fun _ => 1) u (B u) :=
    originalSobolev_canonicalWeakWitness_physical S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume (p+2) k u
  have hex (u : OriginalTensorSobolevModule S (p+2) k) :
      ∃ w : OriginalTensorSobolevModule S p k,
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) w
            (nativeTensorTraceLast S.metricData.metric (B u)) ∧
        ‖w.val‖ₑ ≤ C*‖u.val‖ₑ :=
    originalSobolevTrace_exists_bound S hS p k u (B u) (hB u)
  choose W hW hnorm using hex
  have hWphysical (u : OriginalTensorSobolevModule S (p+2) k)
      (a : ASDAdjoint.CovariantTensor S.bundle (p+2))
      (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+2) k (fun _ => 1) u a) :
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (W u)
          (nativeTensorTraceLast S.metricData.metric a) := by
    apply originalPhysical_congr S p k (fun _ => 1) (W u) _ _ (hW u)
    have hcanonical := originalPhysical_tensor_ae_canonicalZero S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
      (p+2) k u a ha
    filter_upwards [hcanonical] with q hq
    change a q = B u q at hq
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [nativeTensorTraceLast_apply]
    rw [hq]
  have hadd (u v : OriginalTensorSobolevModule S (p+2) k) : W (u+v) = W u+W v := by
    have hi := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k (fun _ => 1)
      u v (B u) (B v) (hB u) (hB v)
    have ho := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1)
      (W u) (W v) (nativeTensorTraceLast S.metricData.metric (B u))
      (nativeTensorTraceLast S.metricData.metric (B v)) (hW u) (hW v)
    apply originalUnweightedPhysical_injective S hS p k (W (u+v)) (W u+W v)
      (nativeTensorTraceLast S.metricData.metric (fun q => B u q+B v q))
      (hWphysical (u+v) _ hi)
    apply originalPhysical_congr S p k (fun _ => 1) (W u+W v) _ _ ho
    exact Filter.Eventually.of_forall (fun q =>
      congrFun (nativeTensorTraceLast_add S.metricData.metric (B u) (B v)).symm q)
  have hsmul (c : ℝ) (u : OriginalTensorSobolevModule S (p+2) k) : W (c • u) = c • W u := by
    have hi := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k (fun _ => 1) c u (B u) (hB u)
    have ho := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) c (W u)
      (nativeTensorTraceLast S.metricData.metric (B u)) (hW u)
    apply originalUnweightedPhysical_injective S hS p k (W (c • u)) (c • W u)
      (nativeTensorTraceLast S.metricData.metric (fun q => c • B u q))
      (hWphysical (c • u) _ hi)
    apply originalPhysical_congr S p k (fun _ => 1) (c • W u) _ _ ho
    exact Filter.Eventually.of_forall (fun q =>
      congrFun (nativeTensorTraceLast_smul S.metricData.metric c (B u)).symm q)
  let f : OriginalTensorSobolevModule S (p+2) k →ₗ[ℝ] OriginalTensorSobolevModule S p k :=
    { toFun := W
      map_add' := hadd
      map_smul' := hsmul }
  have hreal (u : OriginalTensorSobolevModule S (p+2) k) :
      ‖f u‖ ≤ (((k+1 : ℕ) : ℝ)*2)*‖u‖ := by
    change ‖(W u).val‖ ≤ (((k+1 : ℕ) : ℝ)*2)*‖u.val‖
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC enorm_ne_top) (hnorm u)
    simpa only [C,ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat,toReal_enorm] using hr
  exact ⟨f.mkContinuous (((k+1 : ℕ) : ℝ)*2) hreal,hWphysical,hreal⟩

def originalSobolevTraceMap (p k : ℕ) :
    OriginalTensorSobolevModule S (p+2) k →L[ℝ] OriginalTensorSobolevModule S p k :=
  (originalSobolevTrace_boundedLinear S hS p k).choose

theorem originalSobolevTraceMap_physical (p k : ℕ)
    (u : OriginalTensorSobolevModule S (p+2) k)
    (a : ASDAdjoint.CovariantTensor S.bundle (p+2))
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k (fun _ => 1) u a) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1)
      (originalSobolevTraceMap S hS p k u) (nativeTensorTraceLast S.metricData.metric a) :=
  (originalSobolevTrace_boundedLinear S hS p k).choose_spec.1 u a ha

theorem originalSobolevTraceMap_norm_bound (p k : ℕ)
    (u : OriginalTensorSobolevModule S (p+2) k) :
    ‖originalSobolevTraceMap S hS p k u‖ ≤ (((k+1 : ℕ) : ℝ)*2)*‖u‖ :=
  (originalSobolevTrace_boundedLinear S hS p k).choose_spec.2 u

/-- This map lands in the exact original scalar-plus-self-dual target
closure via the actual zero self-dual component. -/
def originalTraceScalarTargetMap (m : ℕ) :
    OriginalTensorSobolevModule S 2 (m-1) →L[ℝ]
      revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m :=
  (originalScalarTargetInjection S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint m).comp (originalSobolevTraceMap S hS 0 (m-1))

theorem originalTraceScalarTargetMap_value (m : ℕ)
    (u : OriginalTensorSobolevModule S 2 (m-1)) :
    (originalTraceScalarTargetMap S hS m u).val =
      WithLp.toLp 2 ((originalSobolevTraceMap S hS 0 (m-1) u).val,
        (0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 2 (m-1))) := rfl

#print axioms originalSobolevTrace_boundedLinear
#print axioms originalSobolevTraceMap
#print axioms originalTraceScalarTargetMap

end KnotHolonomy.ContractRevision20261021.TraceLinearMap
