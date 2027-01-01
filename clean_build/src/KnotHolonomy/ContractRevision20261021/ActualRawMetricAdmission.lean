import KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability

/-!
Actual all-Raw/all-regular-weight suppliers for the E21 coefficient layer.
The native derivative smoothness comes from the existing NativeAdjointConnection
or NativeEndConnection value.  Weight measurability comes from the existing
RegularEndWeightConditions on that very weight.  No new geometric or analytic
admission hypothesis is added, and every tensor witness is the same input T.

These theorems supply measurable coordinates, not Fredholmness, index/bulk
comparison, existence of Raw objects, or the full repaired 03.06 contract.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.LocalEndMetricCoordinates
open KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)

theorem rawAdjoint_unweightedJet_measurable :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
      borel (ASDGeometry.Complement S.completion)
    ∀ (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T → ∀ k : ℕ,
      Measurable (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
    borel (ASDGeometry.Complement S.completion)
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro p T hT k
  exact weightedJet_measurable_of_fixed_fiber_gram
    ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
    S.nativeAdjoint.val S.nativeAdjoint.property.1
    (basisFiberGram ASDDomains.coefficientBasis)
    (fixedAdjointFiberGram_constant S.bundle S.adjoint ASDDomains.coefficientBasis)
    (fun _ => 1) measurable_const T hT k

theorem rawAdjoint_weightedJet_measurable
    (reducibleEnds : Bool → Prop)
    (hweight : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      S reducibleEnds) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
      borel (ASDGeometry.Complement S.completion)
    ∀ (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T → ∀ k : ℕ,
      Measurable (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight T k) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
    borel (ASDGeometry.Complement S.completion)
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro p T hT k
  exact weightedJet_measurable_of_fixed_fiber_gram
    ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
    S.nativeAdjoint.val S.nativeAdjoint.property.1
    (basisFiberGram ASDDomains.coefficientBasis)
    (fixedAdjointFiberGram_constant S.bundle S.adjoint ASDDomains.coefficientBasis)
    S.weight hweight.1.1.continuous.measurable T hT k

/-- The full End(E) carrier used by the original gauge group receives the
same automatic repair; the adjoint subbundle is not substituted for it. -/
theorem rawEnd_unweightedJet_measurable :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.endGeometry.fiberBundle; letI := S.endGeometry.vectorBundle
    letI := S.endGeometry.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
      borel (ASDGeometry.Complement S.completion)
    ∀ (p : ℕ)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber S.bundle) p),
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T → ∀ k : ℕ,
      Measurable (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDWeightedGauge.EndModel S.metricData.metric S.nativeEnd.val
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.endGeometry.fiberBundle; letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
    borel (ASDGeometry.Complement S.completion)
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro p T hT k
  exact weightedJet_measurable_of_fixed_fiber_gram
    ASDWeightedGauge.EndModel S.metricData.metric ASDWeightedGauge.endCoefficientBasis
    S.nativeEnd.val S.nativeEnd.property.1
    (basisFiberGram ASDWeightedGauge.endCoefficientBasis)
    (fixedEndFiberGram_constant S.bundle S.endGeometry ASDWeightedGauge.endCoefficientBasis)
    (fun _ => 1) measurable_const T hT k

theorem rawEnd_weightedJet_measurable
    (reducibleEnds : Bool → Prop)
    (hweight : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      S reducibleEnds) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.endGeometry.fiberBundle; letI := S.endGeometry.vectorBundle
    letI := S.endGeometry.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
      borel (ASDGeometry.Complement S.completion)
    ∀ (p : ℕ)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber S.bundle) p),
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T → ∀ k : ℕ,
      Measurable (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDWeightedGauge.EndModel S.metricData.metric S.nativeEnd.val
        ASDWeightedGauge.endCoefficientBasis S.weight T k) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.endGeometry.fiberBundle; letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
    borel (ASDGeometry.Complement S.completion)
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro p T hT k
  exact weightedJet_measurable_of_fixed_fiber_gram
    ASDWeightedGauge.EndModel S.metricData.metric ASDWeightedGauge.endCoefficientBasis
    S.nativeEnd.val S.nativeEnd.property.1
    (basisFiberGram ASDWeightedGauge.endCoefficientBasis)
    (fixedEndFiberGram_constant S.bundle S.endGeometry ASDWeightedGauge.endCoefficientBasis)
    S.weight hweight.1.1.continuous.measurable T hT k

#print axioms rawAdjoint_unweightedJet_measurable
#print axioms rawAdjoint_weightedJet_measurable
#print axioms rawEnd_unweightedJet_measurable
#print axioms rawEnd_weightedJet_measurable

end KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
