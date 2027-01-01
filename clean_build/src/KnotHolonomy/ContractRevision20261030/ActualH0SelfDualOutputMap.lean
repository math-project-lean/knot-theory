import KnotHolonomy.ContractRevision20261029.ActualAlternationClosure
import KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the order-zero trace/exterior/Hodge readout needed to remove the
actual bounded logarithmic term is packaged here. The existing genuine
alternating-core closure and completed Hodge map give every output.
Physical uniqueness makes the same operation linear and bounded.

This maps original rank-two H0 tensors to original rank-two H0 tensors.
It does not claim that an arbitrary rank-two H0 input, or its output,
belongs to the auxiliary closure of the original high genuine target.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualH0SelfDualOutputMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261029.ActualAlternationClosure
open KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualH0_nativeSelfDualOutput_add
    (A B : ASDAdjoint.CovariantTensor S.bundle 2) :
    nativeTensorSelfDualOutput S.bundle S.metricData.metric (A+B) =
      nativeTensorSelfDualOutput S.bundle S.metricData.metric A +
        nativeTensorSelfDualOutput S.bundle S.metricData.metric B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hext : nativeTensorExteriorOutput S.bundle (A+B) =
      nativeTensorExteriorOutput S.bundle A + nativeTensorExteriorOutput S.bundle B := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro v
    change (A q (fun i => v i)+B q (fun i => v i)) -
      (A q (fun i => v (Equiv.swap (0 : Fin 2) 1 i))+
        B q (fun i => v (Equiv.swap (0 : Fin 2) 1 i))) = _
    change _ = (A q (fun i => v i)-A q (fun i => v (Equiv.swap (0 : Fin 2) 1 i)))+
      (B q (fun i => v i)-B q (fun i => v (Equiv.swap (0 : Fin 2) 1 i)))
    abel
  funext q
  change (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
      (nativeTensorExteriorOutput S.bundle (A+B)) q).toContinuousMultilinearMap = _
  rw [hext]
  change (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (fun r => nativeTensorExteriorOutput S.bundle A r+nativeTensorExteriorOutput S.bundle B r)
      q).toContinuousMultilinearMap = _
  rw [nativeSelfDualPart_add]
  exact ContinuousAlternatingMap.toContinuousMultilinearMap_add _ _

theorem actualH0_nativeSelfDualOutput_smul (c : ℝ)
    (A : ASDAdjoint.CovariantTensor S.bundle 2) :
    nativeTensorSelfDualOutput S.bundle S.metricData.metric (c • A) =
      c • nativeTensorSelfDualOutput S.bundle S.metricData.metric A := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hext : nativeTensorExteriorOutput S.bundle (c • A) =
      c • nativeTensorExteriorOutput S.bundle A := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro v
    change c • A q (fun i => v i)-c • A q (fun i => v (Equiv.swap (0 : Fin 2) 1 i)) =
      c • (A q (fun i => v i)-A q (fun i => v (Equiv.swap (0 : Fin 2) 1 i)))
    exact (smul_sub c _ _).symm
  funext q
  change (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
      (nativeTensorExteriorOutput S.bundle (c • A)) q).toContinuousMultilinearMap = _
  rw [hext]
  have hs := congrFun (nativeSelfDualPart_scalar S.completion S.metricData.metric
    S.bundle (fun _ => c) (nativeTensorExteriorOutput S.bundle A)) q
  change (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (fun r => c • nativeTensorExteriorOutput S.bundle A r) q).toContinuousMultilinearMap = _
  rw [hs]
  exact ContinuousAlternatingMap.toContinuousMultilinearMap_smul c _

include hS in
theorem actualH0SelfDualOutput_boundedLinear :
    ∃ L : OriginalTensorSobolevModule S 2 0 →L[ℝ] OriginalTensorSobolevModule S 2 0,
      (∀ (v : OriginalTensorSobolevModule S 2 0) (T : ASDAdjoint.CovariantTensor S.bundle 2),
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v T →
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) (L v)
          (nativeTensorSelfDualOutput S.bundle S.metricData.metric T)) ∧
      ∀ v, ‖L v‖ ≤ 2*‖v‖ := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let B := fun v : OriginalTensorSobolevModule S 2 0 =>
    (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume 2 0 v).val 0
  have hB (v : OriginalTensorSobolevModule S 2 0) :
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v (B v) :=
    originalSobolev_canonicalWeakWitness_physical S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume 2 0 v
  have hex (v : OriginalTensorSobolevModule S 2 0) :
      ∃ w : OriginalTensorSobolevModule S 2 0,
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) w
          (nativeTensorSelfDualOutput S.bundle S.metricData.metric (B v)) ∧ ‖w‖ ≤ 2*‖v‖ := by
    obtain ⟨e,he,hen⟩ := actualSobolevExterior_exists_twoForm_bound S 0 v (B v) (hB v)
    refine ⟨twoFormSobolevOriginal S 0 (actualSelfDualCompletion S hS 0 e),
      actualSelfDualCompletion_physical S hS 0 e
        (nativeTensorExteriorOutput S.bundle (B v)) he,?_⟩
    have hen' : ‖e‖ ≤ 2*‖v‖ := by
      have hr := ENNReal.toReal_mono (by finiteness) hen
      norm_num [ENNReal.toReal_mul,toReal_enorm] at hr
      exact hr
    have hpn : ‖actualSelfDualCompletion S hS 0 e‖ ≤ ‖e‖ := by
      simpa using actualSelfDualCompletion_norm_bound S hS 0 e
    exact hpn.trans hen'
  choose W hW hnorm using hex
  have hphysical (v : OriginalTensorSobolevModule S 2 0)
      (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (hT : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v T) :
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) (W v)
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) := by
    apply originalPhysical_congr S 2 0 (fun _ => 1) (W v) _ _ (hW v)
    have hbc := originalPhysical_tensor_ae_canonicalZero S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 2 0 v T hT
    filter_upwards [hbc] with q hq
    change T q = B v q at hq
    simp only [nativeTensorSelfDualOutput,ASDClosedGraph.selfDualPart,nativeTensorExteriorOutput]
    rw [hq]
  have hadd (v w : OriginalTensorSobolevModule S 2 0) : W (v+w) = W v+W w := by
    have hi := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v w (B v) (B w) (hB v) (hB w)
    have ho := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) (W v) (W w)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric (B v))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric (B w)) (hW v) (hW w)
    apply originalUnweightedPhysical_injective S hS 2 0 (W (v+w)) (W v+W w)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric (B v+B w))
      (hphysical (v+w) _ hi)
    exact (actualH0_nativeSelfDualOutput_add S (B v) (B w)).symm ▸ ho
  have hsmul (c : ℝ) (v : OriginalTensorSobolevModule S 2 0) : W (c • v) = c • W v := by
    have hi := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) c v (B v) (hB v)
    have ho := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) c (W v)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric (B v)) (hW v)
    apply originalUnweightedPhysical_injective S hS 2 0 (W (c • v)) (c • W v)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric (c • B v))
      (hphysical (c • v) _ hi)
    exact (actualH0_nativeSelfDualOutput_smul S c (B v)).symm ▸ ho
  let L : OriginalTensorSobolevModule S 2 0 →ₗ[ℝ] OriginalTensorSobolevModule S 2 0 :=
    { toFun := W, map_add' := hadd, map_smul' := hsmul }
  exact ⟨L.mkContinuous 2 hnorm,hphysical,hnorm⟩

def actualH0SelfDualOutputMap :
    OriginalTensorSobolevModule S 2 0 →L[ℝ] OriginalTensorSobolevModule S 2 0 :=
  (actualH0SelfDualOutput_boundedLinear S hS).choose

theorem actualH0SelfDualOutputMap_physical
    (v : OriginalTensorSobolevModule S 2 0) (T : ASDAdjoint.CovariantTensor S.bundle 2)
    (hT : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v T) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) (actualH0SelfDualOutputMap S hS v)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) :=
  (actualH0SelfDualOutput_boundedLinear S hS).choose_spec.1 v T hT

theorem actualH0SelfDualOutputMap_norm (v : OriginalTensorSobolevModule S 2 0) :
    ‖actualH0SelfDualOutputMap S hS v‖ ≤ 2*‖v‖ :=
  (actualH0SelfDualOutput_boundedLinear S hS).choose_spec.2 v

#print axioms actualH0_nativeSelfDualOutput_add
#print axioms actualH0_nativeSelfDualOutput_smul
#print axioms actualH0SelfDualOutput_boundedLinear
#print axioms actualH0SelfDualOutputMap_physical
#print axioms actualH0SelfDualOutputMap_norm
end KnotHolonomy.ContractRevision20261030.ActualH0SelfDualOutputMap
end
