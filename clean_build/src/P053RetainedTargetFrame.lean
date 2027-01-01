import P053RetainedHodgeReadback
import P053SignedSelfDualAlgebra
import P053RetainedNativeCore

/-! Exact signed coefficient readback for the actual retained full-axis Hodge.
The smooth orthonormal frame is positively oriented, while the original
ambient orientation sign stays in the six-slot Hodge formula. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped ContDiff Topology BigOperators Matrix Manifold
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P026Hodge P038Geometry P030ExactHodge
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceOrientedHodgeModel SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalFullCoverOrientation NativeNormalCoverHodge
open NativeNormalCoverMetricGram NativeNormalCoverSignedDensity
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
namespace P053.RetainedFrame
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  [T2Space (Completion.Ambient d)]
local instance retainedColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance retainedColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance retainedColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace
local instance retainedFormNorm : NormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
local instance retainedFormSeminorm : SeminormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  retainedFormNorm.toSeminormedAddCommGroup
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace

abbrev OriginalSD (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) (hz : z ∈ ((originalNativeAtlas S)).domain i) :=
  Geometry.GG37.GenuineSDMetric (originalNativeAtlas S) (OriginalNativeColour S) (RetainedHodge.hodgeTwo S hS) i z
    (Geometry.GG37.nativeMetricFrameCLE (originalNativeAtlas S) (originalNativeMetric S hS) i z hz)
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i)

/-- Actual rank-nine self-dual coordinates in the constructed positively
oriented orthonormal frame, with the original six-pair order. -/
def originalSelfDualCoordinates (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) (hz : z ∈ ((originalNativeAtlas S)).domain i) :
    OriginalSD S hS i z hz ≃ₗ[ℝ] (Fin 3 → (OriginalNativeColour S) i) where
  toFun T := firstThree (actualTwoFormFrameCoefficient T.val (actualTangentBasis (originalNativeMetric S hS) i z))
  invFun a := ⟨formOfCoefficients (actualTangentBasis (originalNativeMetric S hS) i z) (SignedSelfDual.coefficients (RetainedHodge.sign S i z) a), by
    change ((RetainedHodge.hodgeTwo S hS)).star i z (formOfCoefficients (actualTangentBasis (originalNativeMetric S hS) i z) (SignedSelfDual.coefficients (RetainedHodge.sign S i z) a)) = _
    apply actualTwoFormFrameCoefficient_injective (actualTangentBasis (originalNativeMetric S hS) i z)
    erw [RetainedHodge.hodge_smoothFrame S hS i z hz,
      formOfCoefficients_readback]
    exact SignedSelfDual.coefficients_fixed (RetainedHodge.sign S i z) (RetainedHodge.sign_square S i z) a⟩
  left_inv T := by
    apply Subtype.ext
    apply actualTwoFormFrameCoefficient_injective (actualTangentBasis (originalNativeMetric S hS) i z)
    erw [formOfCoefficients_readback]
    apply SignedSelfDual.coefficients_firstThree (RetainedHodge.sign S i z)
    erw [← RetainedHodge.hodge_smoothFrame S hS i z hz]
    have hT := T.property
    change ((RetainedHodge.hodgeTwo S hS)).star i z T.val = T.val at hT
    erw [hT]
  right_inv a := by
    change firstThree (actualTwoFormFrameCoefficient
      (formOfCoefficients (actualTangentBasis (originalNativeMetric S hS) i z) (SignedSelfDual.coefficients (RetainedHodge.sign S i z) a))
        (actualTangentBasis (originalNativeMetric S hS) i z)) = a
    erw [formOfCoefficients_readback, SignedSelfDual.firstThree_coefficients]
  map_add' := by intro T U; funext j; fin_cases j <;> rfl
  map_smul' := by intro t T; funext j; fin_cases j <;> rfl

def originalTargetLinearEquiv (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) (hz : z ∈ ((originalNativeAtlas S)).domain i) :
    NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i ⟨z,hz⟩ ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 12) := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toLinearMap (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).injective
  exact ((LinearEquiv.refl ℝ ((OriginalNativeColour S) i)).prodCongr
    (originalSelfDualCoordinates S hS i z hz)).trans
      (normalizedTargetComponents (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i)).toLinearEquiv

/-- The true I06 target fibre (scalar plus genuine half-ordered SD), rank12. -/
def originalTargetFrame (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i) :
    NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z ≃L[ℝ]
      EuclideanSpace ℝ (Fin 12) := by
  let L := originalTargetLinearEquiv S hS i z.val z.property
  letI : FiniteDimensional ℝ (NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z) :=
    FiniteDimensional.of_injective L.toLinearMap L.injective
  exact L.toContinuousLinearEquiv

/-- Same metric, same D28 and actual source/genuine target frames passed
literally into the accepted I06 constructor. -/
def originalI06 : I06Data (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) :=
  I06.actual (fun _ => 12) (fun _ => 12)
    (fun i z => actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z)
    (originalTargetFrame S hS)


#print axioms originalSelfDualCoordinates
#print axioms originalTargetFrame
#print axioms originalI06
end P053.RetainedFrame
