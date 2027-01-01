import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A01
import P036OriginalDifferentialPhysical
import P036OriginalCorePhysicalRealization
import P036OriginalGraphCoreValue

/-! Actual original consumer A12 (unchanged exported types, P039 source-map body integration): both physical output factors and the exact
original CoreGraph membership, for the actual weighted native reference
differential. The weight readback is the same original phi. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open NativePositiveWeights
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalGlobalNormalization
open KnotHolonomy.P036OriginalDifferentialCore
open KnotHolonomy.P036OriginalDifferentialPhysical
open KnotHolonomy.P036OriginalCorePhysicalRealization
open KnotHolonomy.P036OriginalCoreWeightReadback
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open P036OriginalTargetDensity
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (w : BaseWeight (originalNativeAtlas S))
  (hw : ∀ q : ASDGeometry.Complement S.completion, w.val q.val = S.weight q)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
attribute [local instance] originalComplementMeasurableSpace originalComplementBorelSpace
local notation "Src" => OriginalCore S 1 R1
local notation "op" => operatorCore S hS R0 R1 R2 Ra w
local notation "output" => originalTargetOutput S hS R0 R1 R2 Ra w
local notation "raw" => toRaw S R0 Ra (hodge S hS)
local notation "J" => weightedFirst S R1 w

/-- The actual I13 core differential in the analytic normalization. -/
def P_A_core : Src →ₗ[ℝ] A07.targetCore S hS R0 Ra := op

include hw in
theorem physical_scalar_factor (s : Src) :
    (A07.scalarCore S hS R0 Ra (op s)).val.val =
      fun q => (S.weight q)⁻¹ • nativeTensorTraceLast S.metricData.metric (J s) q := by
  rw [scalar_physical S hS R0 R1 R2 Ra w s]
  funext q
  rw [hw]

include hw in
theorem physical_selfDual_factor (s : Src) :
    (A07.twoCore S hS R0 Ra R2 (op s)).val.val =
      fun q => (S.weight q)⁻¹ • nativeTensorSelfDualOutput S.bundle S.metricData.metric (J s) q := by
  rw [two_physical S hS R0 R1 R2 Ra w s]
  funext q
  rw [hw]

include hw in
theorem physical_input (s : Src) :
    physicalTensor S R1 (weightedInput S R1 w s) =
      KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint
        S.order S.weight (physicalCore S hS R1 S.order s) :=
  physicalTensor_original_weight S R1 w hw s

def scalarWitness (s : Src) :=
  fun q : ASDGeometry.Complement S.completion =>
    S.weight q • (A07.scalarCore S hS R0 Ra (op s)).val.val q

def twoWitness (s : Src) :=
  fun q : ASDGeometry.Complement S.completion =>
    S.weight q • (A07.twoCore S hS R0 Ra R2 (op s)).val.val q

include hw in
theorem scalarWitness_eq (s : Src) :
    scalarWitness S hS R0 R1 R2 Ra w s = nativeTensorTraceLast S.metricData.metric (J s) := by
  funext q
  change S.weight q • (A07.scalarCore S hS R0 Ra (op s)).val.val q = _
  rw [physical_scalar_factor S hS R0 R1 R2 Ra w hw s]
  have hn : S.weight q ≠ 0 := by rw [← hw q]; exact ne_of_gt (w.pos q.val)
  exact smul_inv_smul₀ hn (nativeTensorTraceLast S.metricData.metric (J s) q)

include hw in
theorem twoWitness_eq (s : Src) :
    twoWitness S hS R0 R1 R2 Ra w s = nativeTensorSelfDualOutput S.bundle S.metricData.metric (J s) := by
  funext q
  change S.weight q • (A07.twoCore S hS R0 Ra R2 (op s)).val.val q = _
  rw [physical_selfDual_factor S hS R0 R1 R2 Ra w hw s]
  have hn : S.weight q ≠ 0 := by rw [← hw q]; exact ne_of_gt (w.pos q.val)
  exact smul_inv_smul₀ hn (nativeTensorSelfDualOutput S.bundle S.metricData.metric (J s) q)

include hw in
/-- Actual original CoreGraph witnesses, with the unchanged original jets. -/
theorem core_graph (s : Src) :
    ((retainedSourceCoreMap S hS R1 s).val,(output s).val) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order S.weight 0 := by
  refine ⟨physicalCore S hS R1 S.order s,
    originalOrderedCoreMap S hS 0 (S.order-1) R0 (raw (op s)).1,
    originalOrderedCoreMap S hS 2 (S.order-1) R2
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS) (raw (op s)).2),
    scalarWitness S hS R0 R1 R2 Ra w s, twoWitness S hS R0 R1 R2 Ra w s,
    nativeTensorExteriorOutput S.bundle (J s), rfl, rfl, (output s).property, ?_, ?_, ?_, ?_, ?_⟩
  · exact originalNativeCore_physicalRealization S hS 0 (S.order-1) R0 (raw (op s)).1 S.weight
  · exact originalNativeCore_physicalRealization S hS 2 (S.order-1) R2
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS) (raw (op s)).2) S.weight
  · have h := KnotHolonomy.P036OriginalPhysicalActions.exterior_represents S
        (physicalTensor S R1 (weightedInput S R1 w s))
        (physicalTensor_smooth S R1 (weightedInput S R1 w s))
    change ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
      S.measure S.reference S.nativeAdjoint 0 (physicalTensor S R1 (weightedInput S R1 w s))
      (nativeTensorExteriorOutput S.bundle (J s)) at h
    rw [physical_input S hS R1 w hw s] at h
    exact h
  · rw [scalarWitness_eq S hS R0 R1 R2 Ra w hw s]
    apply Filter.Eventually.of_forall
    intro q z
    have h := KnotHolonomy.P036OriginalPhysicalActions.trace_action S
      (physicalTensor S R1 (weightedInput S R1 w s))
      (physicalTensor_smooth S R1 (weightedInput S R1 w s)) q z
    change ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
        (nativeTensorTraceLast S.metricData.metric (J s) q Fin.elim0) z =
      ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint 0 (physicalTensor S R1 (weightedInput S R1 w s)) q z at h
    rw [physical_input S hS R1 w hw s] at h
    exact h
  · rw [twoWitness_eq S hS R0 R1 R2 Ra w hw s]
    exact Filter.Eventually.of_forall (fun _ => rfl)

include hw in
theorem every_realizing_operator_core_value
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S 0 D0) (s : Src) :
    D0 (retainedSourceCoreMap S hS R1 s) = output s :=
  KnotHolonomy.P036OriginalGraphCoreValue.value_of_coreGraph S 0 D0 hD0
    (A01.sourceCoreMap S hS R1 s) (output s)
    (core_graph S hS R0 R1 R2 Ra w hw s)

#print axioms P_A_core
#print axioms physical_scalar_factor
#print axioms physical_selfDual_factor
#print axioms core_graph
#print axioms every_realizing_operator_core_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
