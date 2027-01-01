import KnotHolonomy.ContractRevision20261021.CompletedReindex
import KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreAlternation

/-! SOURCE-ONLY E21 DRAFT. The literal actual exterior antisymmetrization
is represented by one E21 completed tensor with its bound on that SAME
whole-jet array. The old module is used only for its literal actual tensor
exterior operation. No old global vector norm or coefficient carrier is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.CompletedAlternation
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeOriginalCoreAlternation
open KnotHolonomy.ContractRevision20261021.CompletedReindex
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.TensorReconstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance nativeOriginalCompletedAlternationMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalSobolevExterior_exists_bound (k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k)
    (a : ASDAdjoint.CovariantTensor S.bundle 2)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) u a) :
    ∃ v : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k,
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) v
          (fun q => (nativeTensorExteriorOutput S.bundle a q).toContinuousMultilinearMap) ∧
      ‖v.val‖ₑ ≤ (1+((k+1 : ℕ) : ℝ≥0∞)) * ‖u.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let e := Equiv.swap (0 : Fin 2) 1
  obtain ⟨w,hw,hnorm⟩ := originalSobolevReindex_exists_bound S 2 2 e k u a ha
  let v : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k :=
    ⟨u.val-w.val,(revisedSobolevSubmodule S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k).sub_mem u.property w.property⟩
  refine ⟨v,?_,?_⟩
  · have hv : KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k v =
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k u -
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k w := rfl
    change weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (a-nativeTensorReindex e a) =ᵐ[S.measure]
      (fun q => (1 : ℝ) • KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k v q)
    rw [KnotHolonomy.ContractRevision20261021.TensorReconstruction.weightedTensor_sub,hv]
    filter_upwards [ha,hw,Lp.coeFn_sub
      (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k u)
      (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k w)] with q haq hwq hq
    change weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) a q -
      weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (nativeTensorReindex e a) q = _
    rw [haq,hwq,hq]
    simp only [one_smul,Pi.sub_apply]
  · change ‖u.val-w.val‖ₑ ≤ _
    calc
      _ ≤ ‖u.val‖ₑ+‖w.val‖ₑ := enorm_sub_le
      _ ≤ ‖u.val‖ₑ+((k+1 : ℕ) : ℝ≥0∞)*‖u.val‖ₑ := add_le_add le_rfl hnorm
      _ = _ := by rw [add_mul,one_mul]

#print axioms originalSobolevExterior_exists_bound

end KnotHolonomy.ContractRevision20261021.CompletedAlternation
