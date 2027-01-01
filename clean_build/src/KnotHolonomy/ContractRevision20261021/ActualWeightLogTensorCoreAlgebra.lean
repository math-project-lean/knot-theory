import KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorMultiplier
import KnotHolonomy.ContractRevision20261021.CoreSubtraction

/-! SOURCE ONLY. The actual logarithmic covector multiplier respects
literal differences in the SAME orbifold core. A finite bound is selected
before every input core element and every pair of input elements. No
physical tensor, weight, connection, measure, or jet carrier is replaced.
Completion, actual graph realization, and Fredholm/index claims are separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorCoreAlgebra
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualWeightLogTensorRegularity ActualWeightLogTensorMultiplier CoreSubtraction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi)

local instance actualWeightLogAlgebraMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualWeightLogTensorProduct_sub
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualWeightLogTensorProduct S hphi (a-b) =
      actualWeightLogTensorProduct S hphi a-actualWeightLogTensorProduct S hphi b := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.sub_apply,ContinuousMultilinearMap.sub_apply,
    actualWeightLogTensorProduct_apply,smul_sub]

theorem actualWeightLogTensorProduct_add
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualWeightLogTensorProduct S hphi (a+b) =
      actualWeightLogTensorProduct S hphi a+actualWeightLogTensorProduct S hphi b := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.add_apply,ContinuousMultilinearMap.add_apply,
    actualWeightLogTensorProduct_apply,smul_add]

theorem actualWeightLogTensorProduct_smul
    (c : ℝ) (a : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualWeightLogTensorProduct S hphi (c • a) =
      c • actualWeightLogTensorProduct S hphi a := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.smul_apply,ContinuousMultilinearMap.smul_apply,
    actualWeightLogTensorProduct_apply,smul_smul]
  rw [mul_comm]

variable (hS : S.GeometryConditions)

/-- This constant is a conclusion of the actual all-jet estimate. It may
depend on the GIVEN regular weight and order, but never on the input b. -/
def actualWeightLogTensorBound (k : ℕ) : ℝ≥0∞ :=
  (actualWeightLogTensorCore_jetMap_bound S hphi hS k).choose

theorem actualWeightLogTensorBound_lt_top (k : ℕ) :
    actualWeightLogTensorBound S hphi hS k < ⊤ :=
  (actualWeightLogTensorCore_jetMap_bound S hphi hS k).choose_spec.1

theorem actualWeightLogTensorCore_bound (k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) :
    ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k
      (actualWeightLogTensorCore S hphi hS k b)‖ₑ ≤
    actualWeightLogTensorBound S hphi hS k *
      ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k b‖ₑ :=
  (actualWeightLogTensorCore_jetMap_bound S hphi hS k).choose_spec.2 b

theorem actualWeightLogTensorCore_jetMap_difference (k : ℕ)
    (b b' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 k (actualWeightLogTensorCore S hphi hS k b) -
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 k (actualWeightLogTensorCore S hphi hS k b') =
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k
      (actualWeightLogTensorCore S hphi hS k (originalBracketCoreSubtract S 1 k b b')) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hc : actualWeightLogTensorCore S hphi hS k (originalBracketCoreSubtract S 1 k b b') =
      originalBracketCoreSubtract S 2 k
        (actualWeightLogTensorCore S hphi hS k b) (actualWeightLogTensorCore S hphi hS k b') := by
    apply Subtype.ext
    apply Subtype.ext
    rw [actualWeightLogTensorCore_value,originalBracketCoreSubtract_value]
    simp only [originalBracketCoreSubtract_value,actualWeightLogTensorCore_value]
    exact actualWeightLogTensorProduct_sub S hphi b.val.val b'.val.val
  have h := congrArg (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 k) hc
  rw [originalBracketCoreSubtract_jetMap] at h
  exact h.symm

theorem actualWeightLogTensorCore_difference_bound (k : ℕ)
    (b b' : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) :
    ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 k (actualWeightLogTensorCore S hphi hS k b) -
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 k (actualWeightLogTensorCore S hphi hS k b')‖ₑ ≤
    actualWeightLogTensorBound S hphi hS k *
      ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 k b -
        KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 k b'‖ₑ := by
  rw [actualWeightLogTensorCore_jetMap_difference]
  have h := actualWeightLogTensorCore_bound S hphi hS k
    (originalBracketCoreSubtract S 1 k b b')
  rw [originalBracketCoreSubtract_jetMap] at h
  exact h

#print axioms actualWeightLogTensorProduct_sub
#print axioms actualWeightLogTensorProduct_add
#print axioms actualWeightLogTensorProduct_smul
#print axioms actualWeightLogTensorBound_lt_top
#print axioms actualWeightLogTensorCore_difference_bound
end KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorCoreAlgebra
