import P053RetainedTargetMetric
import P053RetainedSourcePhysicalFrames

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
local instance physicalFrameColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance physicalFrameColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance physicalFrameColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace
local instance physicalFrameFormNorm : NormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
local instance physicalFrameFormSeminorm : SeminormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  physicalFrameFormNorm.toSeminormedAddCommGroup
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace

def originalPhysicalTarget (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) :
    ((OriginalNativeColour S) i × NativeAlternating 4 2 ((OriginalNativeColour S) i)) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  NormalizedChartDensity.half (originalNativeMetric S hS) i z •
    originalTargetReadout S hS i z

def originalPhysicalTargetInverse (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] ((OriginalNativeColour S) i × NativeAlternating 4 2 ((OriginalNativeColour S) i)) :=
  NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z •
    originalTargetInverse S hS i z

theorem originalPhysicalTarget_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (originalPhysicalTarget S hS i)
      (((originalNativeAtlas S)).domain i) :=
  physical_smooth_smul_clm (NormalizedChartDensity.half_smooth (originalNativeMetric S hS) i)
    (originalTargetReadout_smooth S hS i)

theorem originalPhysicalTargetInverse_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (originalPhysicalTargetInverse S hS i)
      (((originalNativeAtlas S)).domain i) :=
  physical_smooth_smul_clm (NormalizedChartDensity.inverseHalf_smooth (originalNativeMetric S hS) i)
    (originalTargetInverse_smooth S hS i)

theorem originalPhysicalTarget_finiteJetBound (i : ((originalNativeAtlas S)).Chart)
    (K : Set (NativeE 4)) (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalPhysicalTarget S hS i) z‖ ≤ C :=
  smooth_compact_finiteJetBound (((originalNativeAtlas S)).domain_open i) hK hKU
    (originalPhysicalTarget_smooth S hS i) m

theorem originalPhysicalTargetInverse_finiteJetBound (i : ((originalNativeAtlas S)).Chart)
    (K : Set (NativeE 4)) (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalPhysicalTargetInverse S hS i) z‖ ≤ C :=
  smooth_compact_finiteJetBound (((originalNativeAtlas S)).domain_open i) hK hKU
    (originalPhysicalTargetInverse_smooth S hS i) m

theorem originalPhysicalTarget_norm_sq (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i)
    (p : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z) :
    ‖originalPhysicalTarget S hS i z.val (p.1,p.2.val)‖ ^ 2 =
      NormalizedChartDensity.density (originalNativeMetric S hS) i z.val * ‖p‖ ^ 2 := by
  change ‖NormalizedChartDensity.half (originalNativeMetric S hS) i z.val •
    originalTargetReadout S hS i z.val (p.1,p.2.val)‖ ^ 2 = _
  rw [← originalTargetFrame_readout S hS i z p,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    NormalizedChartDensity.half_square (originalNativeMetric S hS) i z.val z.property,
    originalTargetFrame_norm_sq S hS i z p]



#print axioms originalPhysicalTarget_norm_sq
#print axioms originalPhysicalTargetInverse_smooth
end P053.RetainedFrame
