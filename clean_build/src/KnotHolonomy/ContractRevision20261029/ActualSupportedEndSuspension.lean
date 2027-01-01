import KnotHolonomy.ContractRevision20261029.ActualEndSignedL2Readback
import KnotHolonomy.ContractRevision20261029.ActualMaximalEndTailWeak
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The same rough end suspension, extended by zero outside its actual
physical tail, has GLOBAL original unweighted L2. This permits the existing
normal-cover L2 estimates to be applied once their measurability is derived.
No derivative or H1 admission is inferred from this zero extension. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open ActualEndSuspensionL2 ActualEndSuspensionTensor ActualEndSignedL2Readback
open ActualEndTargetTensor ActualEndSmoothTestReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualPhysicalTailSet (side : Bool) : Set (ASDGeometry.Complement S.completion) :=
  nativeProductEndPoint S.completion side '' nativeProductEndTail K side

theorem actualPhysicalTailSet_measurable (side : Bool) :
    MeasurableSet (actualPhysicalTailSet S side) :=
  (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding.measurableSet_image.mpr
    (nativeProductEndTail_measurable K side)

/-- This only fixes auxiliary values outside the one physical tail. -/
def actualEndTailZeroExtension (side : Bool) {p : ℕ} (T : CovariantTensor S.bundle p) :
    CovariantTensor S.bundle p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  exact fun q => if q ∈ actualPhysicalTailSet S side then T q else 0

theorem actualEndTailZeroExtension_atPoint (side : Bool) {p : ℕ}
    (T : CovariantTensor S.bundle p) (x : NativeEndProduct K side) (ht : 1 < x.2.val) :
    actualEndTailZeroExtension S side T (nativeProductEndPoint S.completion side x) =
      T (nativeProductEndPoint S.completion side x) := by
  classical
  exact if_pos ⟨x,ht,rfl⟩

theorem actualEndTailZeroExtension_coefficients (side : Bool) {p : ℕ}
    (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndTailZeroExtension S side T) =
      (actualPhysicalTailSet S side).indicator
        (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
          AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  funext q
  by_cases hq : q ∈ actualPhysicalTailSet S side
  · simp only [Set.indicator_of_mem hq,
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient,
      KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates.normalizedTensorCoefficient,
      actualEndTailZeroExtension,if_pos hq]
  · rw [Set.indicator_of_notMem hq]
    have he : KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (actualEndTailZeroExtension S side T) q =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (0 : CovariantTensor S.bundle p) q := by
      simp only [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
        KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,
        KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient,
        KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates.normalizedTensorCoefficient,
        actualEndTailZeroExtension,if_neg hq,Pi.zero_apply]
    rw [he,weightedTensor_zero]
    rfl

theorem actualEndTailZeroExtension_memLp (side : Bool) {p : ℕ}
    (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T) 2
      (S.measure.restrict (actualPhysicalTailSet S side)) →
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndTailZeroExtension S side T)) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT
  rw [actualEndTailZeroExtension_coefficients]
  exact (memLp_indicator_iff_restrict (actualPhysicalTailSet_measurable S side)).mpr hT

/-- Actual globally L2 signed suspension of the original boundary value. -/
def actualSignedBoundarySuspension (c : ℝ) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ) :
    CovariantTensor S.bundle 1 :=
  actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor
    (fun p => actualScalarSignCoordinates c (chi p.2.val • u p.1)))

theorem actualSignedBoundarySuspension_global_L2 (hS : S.GeometryConditions) (hnu : 0 < nu)
    (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hsupp : HasCompactSupport chi) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualSignedBoundarySuspension S c z₀ side anchor u chi)) 2 S.measure := by
  apply actualEndTailZeroExtension_memLp S side
  apply actualEndSignedReconstructedTensor_memLp S hS hnu c hc z₀ side anchor
  have hm := actualConeProductField_compact_memLp (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hnu) u chi hchi hsupp
  exact (hm.mono_measure (Measure.prod_mono (le_refl _)
    (Measure.restrict_le_self (s := Ioi (1 : ℝ))))).comp_measurePreserving
      (actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side)

/-- Exact readback of the SAME unknown on every actual tail point. -/
theorem actualSignedBoundarySuspension_readback (hS : S.GeometryConditions)
    (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndSignedTestReadout S.bundle nu z₀ c side
      (actualSignedBoundarySuspension S c z₀ side anchor u chi) p = chi p.2.val • u p.1 := by
  have he : actualEndSignedTestReadout S.bundle nu z₀ c side
      (actualSignedBoundarySuspension S c z₀ side anchor u chi) p =
      actualEndSignedTestReadout S.bundle nu z₀ c side
        (actualEndReconstructedTensor S z₀ side anchor
          (fun r => actualScalarSignCoordinates c (chi r.2.val • u r.1))) p := by
    unfold actualEndSignedTestReadout oneFormLinear actualSignedBoundarySuspension
    rw [actualEndTailZeroExtension_atPoint S side _ p ht]
  exact he.trans (actualEndSignedReconstructedTensor_readback S hS c hc z₀ side anchor _ p ht)

#print axioms actualEndTailZeroExtension_memLp
#print axioms actualSignedBoundarySuspension_global_L2
#print axioms actualSignedBoundarySuspension_readback
end KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension
end
