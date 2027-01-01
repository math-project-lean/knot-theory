import KnotHolonomy.ContractRevision20261030.ActualGenuineTargetSelfDualL2
import KnotHolonomy.ContractRevision20261030.ActualNativeSelfDualPairing
import KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetH0Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The logarithmic term in the actual adjoint equation is an original H0
one-tensor source. It is the adjoint of the SAME defined W0 multiplier,
applied to Trace0.adjoint(y0)+2*y2 in the original H0 spaces. The exact
ordered self-dual factor two is proved in the physical pairing caller.

This uses the existing bounded logarithmic multiplier for the GIVEN
approved Regular weight. It assumes no smooth extension of dlog(phi)
at the axis, no new adjoint domain and no replacement physical norm.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceLogAdjointSource
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.TraceLinearMap
open KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorLinearMap
open KnotHolonomy.ContractRevision20261021.ActualWeightLogGraphTerm
open KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure
open KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetH0Linear
open KnotHolonomy.ContractRevision20261030.ActualGenuineTargetSelfDualL2
open KnotHolonomy.ContractRevision20261030.ActualNativeSelfDualPairing

private theorem singletonPiLp_inner {E : Fin 1 → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (v w : PiLp 2 E) : inner ℝ v w = inner ℝ (v 0) (w 0) := by
  rw [PiLp.inner_apply]
  simp only [Finset.univ_unique,Finset.sum_singleton,
    show (default : Fin 1) = 0 from Subsingleton.elim _ _]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance actualH0_complete (p : ℕ) : CompleteSpace (OriginalTensorSobolevModule S p 0) :=
  (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p 0).completeSpace_coe

private theorem actualH0_inner (p : ℕ) (v w : OriginalTensorSobolevModule S p 0) :
    inner ℝ v w = inner ℝ (v.val 0) (w.val 0) := by
  change inner ℝ v.val w.val = _
  exact singletonPiLp_inner v.val w.val

variable (hS : S.GeometryConditions) {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

/-- The same original target, with its trace dual and ordered SD factor. -/
def actualAuxiliaryTargetDualTwoH0Map :
    actualAuxiliaryTarget S →L[ℝ] OriginalTensorSobolevModule S 2 0 :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ)
    (E := OriginalTensorSobolevModule S 2 0) (F := OriginalTensorSobolevModule S 0 0)
    (originalSobolevTraceMap S hS 0 0)).comp (actualLowerTargetScalarH0Map S) +
    (2 : ℝ) • actualLowerTargetTwoH0Map S

/-- A bounded map into the original rank-one H0 closure, fixed before y.
The multiplier is exactly the defined original W0, not a fresh choice. -/
def actualReferenceLogAdjointSourceMap :
    actualAuxiliaryTarget S →L[ℝ] OriginalTensorSobolevModule S 1 0 :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ)
    (E := OriginalTensorSobolevModule S 1 0) (F := OriginalTensorSobolevModule S 2 0)
    (actualWeightLogTensorMap S hphi hS 0)).comp (actualAuxiliaryTargetDualTwoH0Map S hS)

theorem actualReferenceLogAdjointSource_pairing
    (v : OriginalTensorSobolevModule S 1 0) (y : actualAuxiliaryTarget S) :
    inner ℝ v (actualReferenceLogAdjointSourceMap S hS hphi y) =
      inner ℝ (originalSobolevTraceMap S hS 0 0 (actualWeightLogTensorMap S hphi hS 0 v))
        (actualLowerTargetScalarH0Map S y) +
      2 * inner ℝ (actualWeightLogTensorMap S hphi hS 0 v) (actualLowerTargetTwoH0Map S y) := by
  change inner ℝ v (ContinuousLinearMap.adjoint (𝕜 := ℝ)
    (E := OriginalTensorSobolevModule S 1 0) (F := OriginalTensorSobolevModule S 2 0)
    (actualWeightLogTensorMap S hphi hS 0)
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)
      (E := OriginalTensorSobolevModule S 2 0) (F := OriginalTensorSobolevModule S 0 0)
      (originalSobolevTraceMap S hS 0 0) (actualLowerTargetScalarH0Map S y) +
      (2 : ℝ) • actualLowerTargetTwoH0Map S y)) = _
  rw [ContinuousLinearMap.adjoint_inner_right (𝕜 := ℝ),inner_add_right,
    ContinuousLinearMap.adjoint_inner_right (𝕜 := ℝ),real_inner_smul_right]

def actualReferenceLogPhysicalPairing
    (b : ASDAdjoint.CovariantTensor S.bundle 1) (y : actualAuxiliaryTarget S)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  let T := nativeLogTensor S.bundle S.weight b
  inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (nativeTensorTraceLast S.metricData.metric T) q) (y.val.ofLp.1 q) +
  inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q) (y.val.ofLp.2 q)

include hS hphi in
/-- The actual physical logarithmic pairing has the stated original H0
adjoint source. All target representatives and the SD condition are
supplied from the same genuine target; no new input on y is imposed. -/
theorem actualReferenceLogPhysicalPairing_integral
    (v : OriginalTensorSobolevModule S 1 0)
    (b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) v b)
    (y : actualAuxiliaryTarget S) :
    Integrable (actualReferenceLogPhysicalPairing S b y) S.measure ∧
      (∫ q, actualReferenceLogPhysicalPairing S b y q ∂S.measure) =
        inner ℝ v (actualReferenceLogAdjointSourceMap S hS hphi y) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let w := actualWeightLogTensorMap S hphi hS 0 v
  let T := nativeLogTensor S.bundle S.weight b
  have hw := actualWeightLogTensorMap_physical S hphi hS 0 v b hb
  rw [actualWeightLogTensorProduct_eq_nativeLogTensor] at hw
  have ht := originalSobolevTraceMap_physical S hS 0 0 w T hw
  have hwcoef : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T =ᵐ[S.measure]
      (fun q => w.val 0 q) := by
    filter_upwards [hw] with q hq
    change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q =
      (1 : ℝ) • w.val 0 q at hq
    simpa only [one_smul] using hq
  have htcoef : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) =ᵐ[S.measure]
        (fun q => (originalSobolevTraceMap S hS 0 0 w).val 0 q) := by
    filter_upwards [ht] with q hq
    change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) q =
        (1 : ℝ) • (originalSobolevTraceMap S hS 0 0 w).val 0 q at hq
    simpa only [one_smul] using hq
  obtain ⟨F,hF,hFcoef⟩ := actualAuxiliaryTarget_exists_selfDual_representative S y
  let Q := fun q =>
    inner ℝ ((originalSobolevTraceMap S hS 0 0 w).val 0 q) (y.val.ofLp.1 q) +
      2 * inner ℝ (w.val 0 q) (y.val.ofLp.2 q)
  have hPQ : actualReferenceLogPhysicalPairing S b y =ᵐ[S.measure] Q := by
    filter_upwards [hwcoef,htcoef,hFcoef] with q hwq htq hFq
    change inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) q) (y.val.ofLp.1 q) +
      inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q) (y.val.ofLp.2 q) = _
    rw [htq,←hFq,actualNativeSelfDualOutput_inner S T F q (hF q),hwq,hFq]
  have h0 := L2.integrable_inner (𝕜 := ℝ)
    ((originalSobolevTraceMap S hS 0 0 w).val 0) y.val.ofLp.1
  have h2 := L2.integrable_inner (𝕜 := ℝ) (w.val 0) y.val.ofLp.2
  have hQ : Integrable Q S.measure := h0.add (h2.const_mul 2)
  refine ⟨hQ.congr hPQ.symm,?_⟩
  rw [integral_congr_ae hPQ,integral_add h0 (h2.const_mul 2),integral_const_mul]
  calc
    _ = inner ℝ (originalSobolevTraceMap S hS 0 0 w) (actualLowerTargetScalarH0Map S y) +
        2 * inner ℝ w (actualLowerTargetTwoH0Map S y) := by
      rw [actualH0_inner,actualH0_inner,(actualLowerTargetH0Map_zeroJets S y).1,
        (actualLowerTargetH0Map_zeroJets S y).2]
      rfl
    _ = _ := (actualReferenceLogAdjointSource_pairing S hS hphi v y).symm

#print axioms actualReferenceLogAdjointSource_pairing
#print axioms actualReferenceLogPhysicalPairing_integral
end KnotHolonomy.ContractRevision20261030.ActualReferenceLogAdjointSource
end
