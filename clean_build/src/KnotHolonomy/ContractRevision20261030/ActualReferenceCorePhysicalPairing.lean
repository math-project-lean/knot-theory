import KnotHolonomy.ContractRevision20261030.ActualReferenceCoreTargetReadout
import KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure
import KnotHolonomy.ContractRevision20261030.ActualCompactOffAxisCore
import Mathlib.MeasureTheory.Function.L2Space

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The physical compact-test equation depends only on annihilation of the
SAME original m-core outputs. This module imports neither an auxiliary
H1 adjoint nor the graph-pair adjoint. Those actual nullspaces can consume
the same core-output annihilator once their own equivalence is checked.

The literal scalar plus ordered self-dual coefficient pairing and the
original physical measure are retained. The compact tests are admitted
to the original orbifold core, including its normal extension condition.
No actual transpose weak equation, local gain, adjoint domain equality,
Fredholm property or finite-cokernel result is assumed or asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceCorePhysicalPairing
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualBackgroundBracketInterior
open ActualReferenceCoreTargetReadout ActualCompactOffAxisCore

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def actualReferenceCoreOutputAnnihilator
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (y : actualAuxiliaryTarget S) : Prop :=
  ∀ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint S.order,
    inner ℝ (actualHighToBaseTarget S (D0 (actualBracketCoreElement S 1 S.order b))) y = 0

/-- Actual reference expression, paired with the two original target L2
classes. The entire logarithmic multiplier remains inside this tensor. -/
def actualReferencePhysicalPairing
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a)
    (y : actualAuxiliaryTarget S) : ASDGeometry.Complement S.completion → ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let T := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint (fun _ => 0) a ha S.weight
  exact fun q =>
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) q) (y.val.ofLp.1 q) +
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q) (y.val.ofLp.2 q)

variable (hS : S.GeometryConditions) {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
/-- Actual core output pairing, before imposing an annihilator condition. -/
theorem actualReferenceCore_physical_pairing_integral
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) :
    Integrable (actualReferencePhysicalPairing S b.val.val b.val.property.1 y) S.measure ∧
      (∫ q, actualReferencePhysicalPairing S b.val.val b.val.property.1 y q ∂S.measure) =
        inner ℝ (actualHighToBaseTarget S (D0 (actualBracketCoreElement S 1 S.order b))) y := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let T := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint (fun _ => 0) b.val.val b.val.property.1 S.weight
  let x := actualBracketCoreElement S 1 S.order b
  obtain ⟨u0,u2,hdec,hu0,hu2⟩ := actualReferenceCore_targetReadout S hS hphi D0 hD0 b
  let Q := fun q => inner ℝ (u0.val 0 q) (y.val.ofLp.1 q) +
    inner ℝ (u2.val 0 q) (y.val.ofLp.2 q)
  have hPQ : actualReferencePhysicalPairing S b.val.val b.val.property.1 y =ᵐ[S.measure] Q := by
    filter_upwards [hu0,hu2] with q hq0 hq2
    change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) q = (1 : ℝ) • u0.val 0 q at hq0
    change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q = (1 : ℝ) • u2.val 0 q at hq2
    simp only [one_smul] at hq0 hq2
    change inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) q) (y.val.ofLp.1 q) +
      inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q) (y.val.ofLp.2 q) = _
    rw [hq0,hq2]
  have h0 := L2.integrable_inner (𝕜 := ℝ) (u0.val 0) y.val.ofLp.1
  have h2 := L2.integrable_inner (𝕜 := ℝ) (u2.val 0) y.val.ofLp.2
  have hQ : Integrable Q S.measure := h0.add h2
  refine ⟨hQ.congr hPQ.symm,?_⟩
  rw [integral_congr_ae hPQ,integral_add h0 h2]
  change _ = inner ℝ (WithLp.toLp 2 ((D0 x).val.ofLp.1 0,(D0 x).val.ofLp.2 0)) y.val
  rw [hdec,WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_toLp,L2.inner_def]

include hS hphi in
theorem actualReferenceCore_annihilator_integral_zero
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S) (hy : actualReferenceCoreOutputAnnihilator S D0 y)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) :
    Integrable (actualReferencePhysicalPairing S b.val.val b.val.property.1 y) S.measure ∧
      (∫ q, actualReferencePhysicalPairing S b.val.val b.val.property.1 y q ∂S.measure) = 0 := by
  obtain ⟨hi,he⟩ := actualReferenceCore_physical_pairing_integral S hS hphi D0 hD0 y b
  exact ⟨hi,he.trans (hy b)⟩

include hS hphi in
/-- Every compact smooth physical one-form test is used in the actual
original core, with no off-axis closure or arbitrary H1-density premise. -/
theorem actualReference_annihilator_compact_test_integral_zero
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S) (hy : actualReferenceCoreOutputAnnihilator S D0 y)
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hzero : ∀ q ∉ C, a q = 0) :
    Integrable (actualReferencePhysicalPairing S a ha y) S.measure ∧
      (∫ q, actualReferencePhysicalPairing S a ha y q ∂S.measure) = 0 := by
  exact actualReferenceCore_annihilator_integral_zero S hS hphi D0 hD0 y hy
    (actualCompactOffAxisOriginalCore S hS a ha C hC hzero S.order)

#print axioms actualReferenceCore_physical_pairing_integral
#print axioms actualReferenceCore_annihilator_integral_zero
#print axioms actualReference_annihilator_compact_test_integral_zero
end KnotHolonomy.ContractRevision20261030.ActualReferenceCorePhysicalPairing
end
