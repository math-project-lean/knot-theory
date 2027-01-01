import KnotHolonomy.ContractRevision20261029.ActualEndNativeTestCore
import KnotHolonomy.ContractRevision20261029.ActualEndSignedL2Readback
import KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldBound
import KnotHolonomy.ContractRevision20261021.CoreDerivative
import KnotHolonomy.ContractRevision20261030.NativeBoundedSmoothMinimal

/-! The SAME original core variation on an actual compact spatial slice.
The divisor is retained in the ambient compactness argument. The full
scalar/time coordinate is kept; no temporal gauge or orthogonality is
imposed. The signed readout has the exact original Borel coefficient norm.

SOURCE_ONLY until a matching kernel-on receipt exists. The first-jet bound
is supplied by the actual original lower-order derivative core. This file
does not yet identify its Hessian output/time derivative or assert the
arbitrary-variation closed graph/time equation or Fredholm conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualVariationSliceBounds
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeEndParameterGeometry PositiveWeightSupply
open NativeProductEndSmoothOneForm NativeFredholm NativeEndTranslation NativeProductEndInverse
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldBound
open KnotHolonomy.ContractRevision20261029.ActualEndNativeTestCore
open KnotHolonomy.ContractRevision20261029.ActualEndSmoothTestReadout
open KnotHolonomy.ContractRevision20261029.ActualEndSignedL2Readback
open KnotHolonomy.ContractRevision20261029.ActualProductEndTimeComponent

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Exactly the scalar/time section and spatial one-form of this same
original variation, with only the original scalar sign normalization. -/
def actualCoreVariationSmoothSlice (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (c : ℝ) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (t : Completion.PositiveTime) : SmoothExtended (ASDGeometry.endKnot (K := K) side) :=
  (c • actualProductEndTimeSmoothSection S.bundle S.adjoint side anchor
      b.val.val b.val.property.1 t,
    nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint
      b.val.val b.val.property.1 side t)

include hS in
/-- The same ambient compact slice bounds both the original variation
and its genuine derivative core when this lemma is applied to each. -/
theorem actualOrbifoldCoreSlice_coefficient_bound (p k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (side : Bool) (t : Completion.PositiveTime) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Complement (ASDGeometry.endKnot (K := K) side),
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val
        (nativeProductEndPoint S.completion side (x,t))‖ ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let L : Set (Completion.Ambient d) :=
    range (fun x : UnitS3 => ASDGeometry.openEndMap (d := d) side (x,t))
  have hL : IsCompact L := isCompact_range
    ((actualOpenEnd_isOpenEmbedding S.completion side).continuous.comp
      (continuous_id.prodMk continuous_const))
  obtain ⟨B,hB,hbound⟩ := locallyBoundedAlongComplement_compact_bound S
    (actualOrbifoldTensorScalarEnergy S b.val.val)
    (actualOrbifoldTensorScalarEnergy_locallyBoundedAlongComplement S hS
      b.val.val b.property b.val.property.1) L hL
  refine ⟨B+1,by positivity,?_⟩
  intro x
  let q := nativeProductEndPoint S.completion side (x,t)
  have hs : ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val q‖^2
      ≤ B := hbound q ⟨x.val,rfl⟩
  nlinarith [sq_nonneg
    (‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val q‖-1)]

include hS in
/-- An equality of the SAME scalar norms, retaining all four components.
No old potentially nonmeasurable vector coefficient carrier is imported. -/
theorem actualCoreVariationSlice_norm_eq (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (c : ℝ) (hc : c*c=1) (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    ‖fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _ (actualCoreVariationSmoothSlice S k b c side anchor t)) x‖ =
    ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val
      (nativeProductEndPoint S.completion side (x,t))‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  dsimp only [actualCoreVariationSmoothSlice]
  rw [← actualEndSignedTestReadout_slice S.bundle S.adjoint nu z0 c side anchor
    b.val.val b.val.property.1 t x]
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property
  change ‖actualScalarSignCoordinates c
    (actualOneFormCoordinates S.completion nu z0 side (x.val,t) hp S.bundle
      (oneFormLinear b.val.val (nativeProductEndPoint S.completion side (x,t))))‖ = _
  rw [actualScalarSignCoordinates_norm c hc]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [actualOneFormCoordinates_norm_sq]
  exact (actualOneForm_revised_norm_sq_productEnd nu S hS b.val.val z0 side
    (x.val,t) hp ht).symm

include hS in
theorem actualCoreVariationSlice_coefficient_bound (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (c : ℝ) (hc : c*c=1) (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (t : Completion.PositiveTime) (ht : 1 < t.val) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Complement (ASDGeometry.endKnot (K := K) side),
      ‖fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (smoothNativeField _ (actualCoreVariationSmoothSlice S k b c side anchor t)) x‖ ≤ B := by
  obtain ⟨B,hB,hbound⟩ := actualOrbifoldCoreSlice_coefficient_bound S hS 1 k b side t
  refine ⟨B,hB,?_⟩
  intro x
  rw [actualCoreVariationSlice_norm_eq S hS k b c hc z0 side anchor t ht x]
  exact hbound x

include hS in
/-- Actual input L2 admission on each tail slice, from the physical
bound and the proved finite ORIGINAL spatial measure. -/
theorem actualCoreVariationSlice_memL2 (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (c : ℝ) (hc : c*c=1) (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (t : Completion.PositiveTime) (ht : 1 < t.val) :
    NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _ (actualCoreVariationSmoothSlice S k b c side anchor t)) := by
  letI : IsFiniteMeasure (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :=
    patchedConeMeasure_isFinite _ (Nat.cast_pos.mpr hS.metric.1)
  obtain ⟨B,hB,hbound⟩ := actualCoreVariationSlice_coefficient_bound S hS k b c hc
    z0 side anchor t ht
  exact MemLp.of_bound
    (smoothNativeField_coordinates_continuous _ (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
      (actualCoreVariationSmoothSlice S k b c side anchor t)).aestronglyMeasurable
    B (Eventually.of_forall hbound)

include hS in
/-- First-jet bounds are obtained from the literal original derivative
core. They are not assumed for a chosen boundary Hessian output. -/
theorem actualCoreVariationFirstJetSlice_coefficient_bound (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (side : Bool) (t : Completion.PositiveTime) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Complement (ASDGeometry.endKnot (K := K) side),
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis b.val.val)
        (nativeProductEndPoint S.completion side (x,t))‖ ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have h := actualOrbifoldCoreSlice_coefficient_bound S hS 2 k
    (originalCoreCovariantDerivative S hS 1 k b) side t
  rw [actualFirstJetTensor_eq_nativeCovariantTensor AdjointModel S.metricData.metric
    S.nativeAdjoint.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    b.val.val b.val.property.1]
  simpa only [originalCoreCovariantDerivative_value] using h

#print axioms actualOrbifoldCoreSlice_coefficient_bound
#print axioms actualCoreVariationSlice_norm_eq
#print axioms actualCoreVariationSlice_coefficient_bound
#print axioms actualCoreVariationSlice_memL2
#print axioms actualCoreVariationFirstJetSlice_coefficient_bound
end KnotHolonomy.ContractRevision20261030.ActualVariationSliceBounds
end
