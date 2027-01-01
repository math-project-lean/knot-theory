import P053RetainedHodgeData
import P053NormalizedChartDensity
import P053RetainedDensityReadback
import GeometryNativeHodge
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
local instance sourcePhysicalColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance sourcePhysicalColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance sourcePhysicalColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace
local instance sourcePhysicalOrderedNorm : NormedAddCommGroup (NativeOrdered 4 1 AdjointModel) :=
  inferInstanceAs (NormedAddCommGroup ((NativeE 4) [×1]→L[ℝ] AdjointModel))
local instance sourcePhysicalOrderedSeminorm : SeminormedAddCommGroup (NativeOrdered 4 1 AdjointModel) :=
  sourcePhysicalOrderedNorm.toSeminormedAddCommGroup
local instance sourcePhysicalOrderedSpace : NormedSpace ℝ (NativeOrdered 4 1 AdjointModel) :=
  inferInstanceAs (NormedSpace ℝ ((NativeE 4) [×1]→L[ℝ] AdjointModel))
local instance sourcePhysicalFormNorm : NormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
local instance sourcePhysicalFormSeminorm : SeminormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  sourcePhysicalFormNorm.toSeminormedAddCommGroup
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace

theorem physical_smooth_smul_clm {X E G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set X} {a : X → ℝ} {L : X → E →L[ℝ] G}
    (ha : ContDiffOn ℝ ∞ a U) (hL : ContDiffOn ℝ ∞ L U) :
    ContDiffOn ℝ ∞ (fun z => a z • L z) U := by
  letI : IsBoundedSMul ℝ (E →L[ℝ] G) :=
    .of_norm_smul_le (fun c T => norm_smul_le c T)
  exact ha.smul hL

/-- The actual physical source chart coefficient map. The W04 normalized
chart density, including its single deck-order factor, occurs once. -/
def originalPhysicalSource (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) :
    NativeOrdered 4 1 ((OriginalNativeColour S) i) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  NormalizedChartDensity.half (originalNativeMetric S hS) i z •
    (actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z).toContinuousLinearMap

def originalPhysicalSourceInverse (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] NativeOrdered 4 1 ((OriginalNativeColour S) i) :=
  NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z •
    (actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z).symm.toContinuousLinearMap

/-- This ambient target map first takes the actual positive Hodge projection. -/
theorem originalPhysicalSource_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (originalPhysicalSource S hS i)
      (((originalNativeAtlas S)).domain i) :=
  physical_smooth_smul_clm (NormalizedChartDensity.half_smooth (originalNativeMetric S hS) i)
    (actualSourceFrame_smooth (originalNativeMetric S hS) (originalNativeAdjoint S) i)

theorem originalPhysicalSourceInverse_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (originalPhysicalSourceInverse S hS i)
      (((originalNativeAtlas S)).domain i) :=
  physical_smooth_smul_clm (NormalizedChartDensity.inverseHalf_smooth (originalNativeMetric S hS) i)
    (actualSourceFrame_inverse_smooth (originalNativeMetric S hS) (originalNativeAdjoint S) i)

theorem originalPhysicalSource_finiteJetBound (i : ((originalNativeAtlas S)).Chart)
    (K : Set (NativeE 4)) (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalPhysicalSource S hS i) z‖ ≤ C :=
  smooth_compact_finiteJetBound (((originalNativeAtlas S)).domain_open i) hK hKU
    (originalPhysicalSource_smooth S hS i) m

theorem originalPhysicalSourceInverse_finiteJetBound (i : ((originalNativeAtlas S)).Chart)
    (K : Set (NativeE 4)) (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalPhysicalSourceInverse S hS i) z‖ ≤ C :=
  smooth_compact_finiteJetBound (((originalNativeAtlas S)).domain_open i) hK hKU
    (originalPhysicalSourceInverse_smooth S hS i) m

theorem originalPhysicalSource_inverse_source (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4)
    (hz : z ∈ ((originalNativeAtlas S)).domain i) (T : NativeOrdered 4 1 ((OriginalNativeColour S) i)) :
    originalPhysicalSourceInverse S hS i z
      (originalPhysicalSource S hS i z T) = T := by
  change NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z •
    (actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z).symm
      (NormalizedChartDensity.half (originalNativeMetric S hS) i z • actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z T) = T
  rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul]
  change (_⁻¹ * _) • T = T
  rw [inv_mul_cancel₀ (NormalizedChartDensity.half_pos (originalNativeMetric S hS) i z hz).ne', one_smul]

theorem originalPhysicalSource_source_inverse (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4)
    (hz : z ∈ ((originalNativeAtlas S)).domain i) (w : EuclideanSpace ℝ (Fin 12)) :
    originalPhysicalSource S hS i z
      (originalPhysicalSourceInverse S hS i z w) = w := by
  change NormalizedChartDensity.half (originalNativeMetric S hS) i z •
    (actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z)
      (NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z • (actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z).symm w) = w
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
    NormalizedChartDensity.half_mul_inverse (originalNativeMetric S hS) i z hz, one_smul]

theorem originalPhysicalSource_norm_sq (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4)
    (hz : z ∈ ((originalNativeAtlas S)).domain i) (T : NativeOrdered 4 1 ((OriginalNativeColour S) i)) :
    ‖originalPhysicalSource S hS i z T‖ ^ 2 =
      NormalizedChartDensity.density (originalNativeMetric S hS) i z *
        NativeFiniteJets.orderedCoefficientEnergy
          (Geometry.GG37.nativeMetricFrame (originalNativeAtlas S) (originalNativeMetric S hS) i z) T := by
  change ‖NormalizedChartDensity.half (originalNativeMetric S hS) i z • actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z T‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    NormalizedChartDensity.half_square (originalNativeMetric S hS) i z hz,
    actualSourceFrame_norm_sq (originalNativeMetric S hS) (originalNativeAdjoint S) i z hz]


#print axioms originalPhysicalSource_norm_sq
#print axioms originalPhysicalSource_inverse_source
end P053.RetainedFrame
