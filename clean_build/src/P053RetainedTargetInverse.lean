import P053RetainedPhysicalFrames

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
local instance inverseTargetColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance inverseTargetColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance inverseTargetColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace
local instance inverseTargetFormNorm : NormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
local instance inverseTargetFormSeminorm : SeminormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  inverseTargetFormNorm.toSeminormedAddCommGroup
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace

theorem originalTarget_readout_inverse (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i)
    (w : EuclideanSpace ℝ (Fin 12)) :
    originalTargetReadout S hS i z.val
      (originalTargetInverse S hS i z.val w) = w := by
  let p := (originalTargetFrame S hS i z).symm w
  have hr := originalTargetFrame_readout S hS i z p
  have hv := originalTargetFrame_inverse_value S hS i z w
  change (p.1,p.2.val) = _ at hv
  rw [hv] at hr
  exact hr.symm.trans ((originalTargetFrame S hS i z).apply_symm_apply w)

theorem originalTarget_inverse_readout (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i)
    (p : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z) :
    originalTargetInverse S hS i z.val
      (originalTargetReadout S hS i z.val (p.1,p.2.val)) =
      (p.1,p.2.val) := by
  rw [← originalTargetFrame_readout S hS i z p,
    ← originalTargetFrame_inverse_value S hS i z,
    ContinuousLinearEquiv.symm_apply_apply]

theorem originalPhysicalTarget_target_inverse (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i)
    (w : EuclideanSpace ℝ (Fin 12)) :
    originalPhysicalTarget S hS i z.val
      (originalPhysicalTargetInverse S hS i z.val w) = w := by
  change NormalizedChartDensity.half (originalNativeMetric S hS) i z.val •
    originalTargetReadout S hS i z.val
      (NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z.val •
        originalTargetInverse S hS i z.val w) = w
  rw [map_smul, originalTarget_readout_inverse S hS i z,
    smul_smul, NormalizedChartDensity.half_mul_inverse (originalNativeMetric S hS) i z.val z.property, one_smul]

theorem originalPhysicalTarget_inverse_target (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i)
    (p : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z) :
    originalPhysicalTargetInverse S hS i z.val
      (originalPhysicalTarget S hS i z.val (p.1,p.2.val)) =
      (p.1,p.2.val) := by
  change NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z.val •
    originalTargetInverse S hS i z.val
      (NormalizedChartDensity.half (originalNativeMetric S hS) i z.val •
        originalTargetReadout S hS i z.val (p.1,p.2.val)) = _
  rw [map_smul, originalTarget_inverse_readout S hS i z,
    smul_smul]
  change (_⁻¹ * _) • (p.1,p.2.val) = _
  rw [inv_mul_cancel₀ (NormalizedChartDensity.half_pos (originalNativeMetric S hS) i z.val z.property).ne', one_smul]


/-- The actual inverse target frame takes values in the original genuine
self-dual fibre, before its physical half-density scaling. -/
theorem originalTargetInverse_selfDual (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4)
    (hz : z ∈ ((originalNativeAtlas S)).domain i) (w : EuclideanSpace ℝ (Fin 12)) :
    ((RetainedHodge.hodgeTwo S hS)).star i z (originalTargetInverse S hS i z w).2 =
      (originalTargetInverse S hS i z w).2 := by
  let p := (originalTargetFrame S hS i ⟨z,hz⟩).symm w
  have h := originalTargetFrame_inverse_value S hS i ⟨z,hz⟩ w
  change (p.1,p.2.val) = originalTargetInverse S hS i z w at h
  rw [← h]
  exact p.2.property

/-- The physical inverse, with the SAME single inverse half-density, is
still in the literal original GG35 self-dual fibre. -/
theorem originalPhysicalTargetInverse_selfDual (i : ((originalNativeAtlas S)).Chart) (z : NativeE 4)
    (hz : z ∈ ((originalNativeAtlas S)).domain i) (w : EuclideanSpace ℝ (Fin 12)) :
    ((RetainedHodge.hodgeTwo S hS)).star i z (originalPhysicalTargetInverse S hS i z w).2 =
      (originalPhysicalTargetInverse S hS i z w).2 := by
  change ((RetainedHodge.hodgeTwo S hS)).star i z (NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z •
    (originalTargetInverse S hS i z w).2) =
      NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z •
        (originalTargetInverse S hS i z w).2
  rw [map_smul,originalTargetInverse_selfDual S hS i z hz w]


#print axioms originalPhysicalTargetInverse_selfDual
#print axioms originalPhysicalTarget_inverse_target
end P053.RetainedFrame
