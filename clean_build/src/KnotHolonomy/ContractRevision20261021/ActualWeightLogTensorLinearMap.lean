import KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorPhysicalLimit
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily

/-! SOURCE ONLY. A genuine bounded linear map for each GIVEN regular
weight, on the SAME actual whole-jet completion. One output represents
lambda tensor b for EVERY actual representative b of its one input.
Linearity follows from this physical identity and proved zero-jet
faithfulness. No independent witnesses are used for the algebra laws.
This is only the logarithmic zero-order term; the full deformation graph,
Fredholmness and index/bulk/LT comparison remain separate obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualWeightLogTensorRegularity ActualWeightLogTensorCoreAlgebra
open ActualWeightLogTensorPhysicalLimit FaithfulCompletion PhysicalAlgebra
open OriginalCanonicalWeakFamily

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi) (hS : S.GeometryConditions)

local instance actualWeightLogLinearMapMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualWeightLogTensor_boundedLinear (k : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ L : OriginalTensorSobolevModule S 1 k →L[ℝ] OriginalTensorSobolevModule S 2 k,
      (∀ (v : OriginalTensorSobolevModule S 1 k)
        (b : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1) v b →
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) (L v)
          (actualWeightLogTensorProduct S hphi b)) ∧
      ∀ v, ‖L v‖ ≤ (actualWeightLogTensorBound S hphi hS k).toReal * ‖v‖ := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let C := actualWeightLogTensorBound S hphi hS k
  have hC : C < ⊤ := actualWeightLogTensorBound_lt_top S hphi hS k
  let B : OriginalTensorSobolevModule S 1 k → ASDAdjoint.CovariantTensor S.bundle 1 :=
    fun v => (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 k v).val 0
  have hB (v : OriginalTensorSobolevModule S 1 k) :
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1) v (B v) :=
    originalSobolev_canonicalWeakWitness_physical S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 k v
  have hex (v : OriginalTensorSobolevModule S 1 k) :
      ∃ w : OriginalTensorSobolevModule S 2 k,
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) w
          (actualWeightLogTensorProduct S hphi (B v)) ∧
        ‖w.val‖ₑ ≤ C * ‖v.val‖ₑ :=
    actualWeightLogTensor_completed_exists_bound S hphi hS k v (B v) (hB v)
  choose W hW hnorm using hex
  have hWphysical (v : OriginalTensorSobolevModule S 1 k)
      (b : ASDAdjoint.CovariantTensor S.bundle 1)
      (hb : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1) v b) :
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) (W v)
        (actualWeightLogTensorProduct S hphi b) := by
    apply originalPhysical_congr S 2 k (fun _ => 1) (W v) _ _ (hW v)
    have hbc := originalPhysical_tensor_ae_canonicalZero S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
      1 k v b hb
    filter_upwards [hbc] with q hq
    apply ContinuousMultilinearMap.ext
    intro vq
    rw [actualWeightLogTensorProduct_apply,actualWeightLogTensorProduct_apply]
    change b q = B v q at hq
    rw [hq]
  have hadd (v v' : OriginalTensorSobolevModule S 1 k) : W (v+v') = W v+W v' := by
    have hi := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1)
      v v' (B v) (B v') (hB v) (hB v')
    have ho := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1)
      (W v) (W v') (actualWeightLogTensorProduct S hphi (B v))
      (actualWeightLogTensorProduct S hphi (B v')) (hW v) (hW v')
    apply originalUnweightedPhysical_injective S hS 2 k
      (W (v+v')) (W v+W v')
      (actualWeightLogTensorProduct S hphi (fun q => B v q+B v' q))
      (hWphysical (v+v') _ hi)
    exact (actualWeightLogTensorProduct_add S hphi (B v) (B v')).symm ▸ ho
  have hsmul (c : ℝ) (v : OriginalTensorSobolevModule S 1 k) : W (c • v) = c • W v := by
    have hi := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1) c v (B v) (hB v)
    have ho := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) c (W v)
      (actualWeightLogTensorProduct S hphi (B v)) (hW v)
    apply originalUnweightedPhysical_injective S hS 2 k
      (W (c • v)) (c • W v)
      (actualWeightLogTensorProduct S hphi (fun q => c • B v q))
      (hWphysical (c • v) _ hi)
    exact (actualWeightLogTensorProduct_smul S hphi c (B v)).symm ▸ ho
  let f : OriginalTensorSobolevModule S 1 k →ₗ[ℝ] OriginalTensorSobolevModule S 2 k :=
    { toFun := W
      map_add' := hadd
      map_smul' := hsmul }
  have hreal (v : OriginalTensorSobolevModule S 1 k) : ‖f v‖ ≤ C.toReal * ‖v‖ := by
    change ‖(W v).val‖ ≤ C.toReal * ‖v.val‖
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC.ne enorm_ne_top) (hnorm v)
    simpa only [ENNReal.toReal_mul,toReal_enorm] using hr
  exact ⟨f.mkContinuous C.toReal hreal,hWphysical,hreal⟩

def actualWeightLogTensorMap (k : ℕ) :
    OriginalTensorSobolevModule S 1 k →L[ℝ] OriginalTensorSobolevModule S 2 k :=
  (actualWeightLogTensor_boundedLinear S hphi hS k).choose

theorem actualWeightLogTensorMap_physical (k : ℕ)
    (v : OriginalTensorSobolevModule S 1 k) (b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1) v b) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1)
      (actualWeightLogTensorMap S hphi hS k v) (actualWeightLogTensorProduct S hphi b) :=
  (actualWeightLogTensor_boundedLinear S hphi hS k).choose_spec.1 v b hb

theorem actualWeightLogTensorMap_bound (k : ℕ) (v : OriginalTensorSobolevModule S 1 k) :
    ‖actualWeightLogTensorMap S hphi hS k v‖ ≤
      (actualWeightLogTensorBound S hphi hS k).toReal * ‖v‖ :=
  (actualWeightLogTensor_boundedLinear S hphi hS k).choose_spec.2 v

#print axioms actualWeightLogTensor_boundedLinear
#print axioms actualWeightLogTensorMap
#print axioms actualWeightLogTensorMap_physical
#print axioms actualWeightLogTensorMap_bound
end KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorLinearMap
