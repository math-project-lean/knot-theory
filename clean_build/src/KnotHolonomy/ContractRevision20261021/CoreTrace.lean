import KnotHolonomy.ContractRevision20261021.ActualTensorOperationsLp
import KnotHolonomy.ContractRevision20261021.ASDDomains
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorTrace
import KnotHolonomy.ContractRevision20261021.CoreFiniteJetNorm

/-! Metric trace stays in the exact original orbifold core. All-order
Lp bounds, same-tensor smoothness and the actual full-cover lift are
derived, and the whole original jet product has an explicit bound. -/

/-!
E21 UNVERIFIED DRAFT. The actual metric contraction/slot permutation and full
orbifold lift are unchanged. ActualTensorOperationsLp derives the new output
jet's measurability from its smooth tensor before using pointwise norm bounds.
Old vector Lp membership is never used to admit a new core tensor.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261021.CoreTrace
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates KnotHolonomy.ContractRevision20261020.NativeTensorTraceJets
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorTrace KnotHolonomy.ContractRevision20261021.CoreFiniteJetNorm KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalCoreTraceMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

def originalCoreTensorTrace (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  refine ⟨⟨nativeTensorTraceLast S.metricData.metric b.val.val,
    nativeTensorTraceLast_smooth S.metricData.metric ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis b.val.val b.val.property.1,?_⟩,?_⟩
  · intro j
    apply lt_of_le_of_lt (KnotHolonomy.ContractRevision20261021.ActualTensorOperationsLp.actualWeightedJet_trace_eLpNorm_bound S.bundle S.adjoint KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.metricData.metric S.measure S.nativeAdjoint.val S.nativeAdjoint.property.1 b.val.val b.val.property.1 j.val 2)
    exact ENNReal.mul_lt_top (by norm_num) (b.val.property.2 j).eLpNorm_lt_top
  · intro s
    exact originalOrbifoldTensor_trace_inChart S hS s p b.val.val (b.property s)

theorem originalCoreTensorTrace_value (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    (originalCoreTensorTrace S hS p k b).val.val =
      nativeTensorTraceLast S.metricData.metric b.val.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rfl

theorem originalCoreTensorTrace_component_norm_bound (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k) (j : Fin (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (originalCoreTensorTrace S hS p k b) j‖ₑ ≤
      2 * eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b.val.val j.val) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have heq := Lp.enorm_toLp ((originalCoreTensorTrace S hS p k b).val.property.2 j)
  apply le_of_eq_of_le heq
  exact KnotHolonomy.ContractRevision20261021.ActualTensorOperationsLp.actualWeightedJet_trace_eLpNorm_bound S.bundle S.adjoint KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.metricData.metric S.measure S.nativeAdjoint.val S.nativeAdjoint.property.1 b.val.val b.val.property.1 j.val 2

theorem originalCoreTensorTrace_jetMap_norm_bound (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+2) k) :
    ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (originalCoreTensorTrace S hS p k b)‖ₑ ≤
      ((k+1 : ℕ) : ℝ≥0∞) * 2 *
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint (p+2) k b‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  calc
    _ ≤ ∑ j : Fin (k+1), ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (originalCoreTensorTrace S hS p k b) j‖ₑ :=
      nativeFiniteJet_enorm_le_sum _
    _ ≤ ∑ _j : Fin (k+1), 2 *
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint (p+2) k b‖ₑ := by
      apply Finset.sum_le_sum
      intro j hj
      exact (originalCoreTensorTrace_component_norm_bound S hS p k b j).trans
        (mul_le_mul_right (originalCoreJet_L2_le_jet_norm S (p+2) k j b) 2)
    _ = _ := by simp [mul_assoc]

#print axioms originalCoreTensorTrace
#print axioms originalCoreTensorTrace_jetMap_norm_bound

end KnotHolonomy.ContractRevision20261021.CoreTrace
