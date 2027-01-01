import P053RetainedTargetRegularity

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
local instance targetMetricColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance targetMetricColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance targetMetricColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace
local instance targetMetricFormNorm : NormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
local instance targetMetricFormSeminorm : SeminormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  targetMetricFormNorm.toSeminormedAddCommGroup
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace

theorem originalExterior_norm_six_smoothFrame (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i)
    (p : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z) :
    ‖p‖ ^ 2 = ‖p.1‖ ^ 2 + ∑ k : Fin 6,
      ‖actualTwoFormFrameCoefficient p.2.val (actualTangentBasis (originalNativeMetric S hS) i z) k‖ ^ 2 := by
  have hb : (fun j => actualTangentBasis (originalNativeMetric S hS) i z j) =
      actualTangentFrame (originalNativeMetric S hS) i z := by
    funext j
    erw [actualTangentBasis_on (originalNativeMetric S hS) i z z.property,
      metricUnitBasis_apply, actualTangentFrame_on (originalNativeMetric S hS) i z z.property]
  have hN := Geometry.GG37.actualGenuineMetric_norm_sq (originalNativeAtlas S) (OriginalNativeColour S) (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z z.property p.2
  change ‖p.2‖ ^ 2 = NativeFiniteJets.orderedCoefficientEnergy
    (Geometry.GG37.nativeMetricFrame (originalNativeAtlas S) (originalNativeMetric S hS) i z) p.2.val.toContinuousMultilinearMap at hN
  have hm := actualTangentFrame_energy (originalNativeMetric S hS) i z z.property p.2.val.toContinuousMultilinearMap
  have hslots := P030PointwiseTarget.function_slots_eq_double (originalNativeAtlas S) (OriginalNativeColour S) i
    (actualTangentFrame (originalNativeMetric S hS) i z) p.2.val
  have hsix := actualTwoForm_ordered_norm_sq p.2.val (actualTangentFrame (originalNativeMetric S hS) i z)
  have htwo : ‖p.2‖ ^ 2 = 2 * ∑ k : Fin 6,
      ‖actualTwoFormFrameCoefficient p.2.val (actualTangentBasis (originalNativeMetric S hS) i z) k‖ ^ 2 := by
    erw [hN, ← hm]
    change (∑ s : Fin 2 → Fin 4, ‖p.2.val (fun j => actualTangentFrame (originalNativeMetric S hS) i z (s j))‖ ^ 2) = _
    erw [hslots, hsix]
    exact congrArg (fun e : Fin 4 → NativeE 4 =>
      2 * ∑ k : Fin 6, ‖actualTwoFormFrameCoefficient p.2.val e k‖^2) hb.symm
  have hex := KnotHolonomy.ContractRevision20261114.NormalizedTarget058.exterior_norm_sq
    ((OriginalNativeColour S) i) (OriginalSD S hS i z.val z.property) p
  erw [hex, htwo]
  ring

theorem originalTargetFrame_norm_sq (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i)
    (p : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z) :
    ‖originalTargetFrame S hS i z p‖ ^ 2 = ‖p‖ ^ 2 := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toLinearMap (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).injective
  let c := actualTwoFormFrameCoefficient p.2.val (actualTangentBasis (originalNativeMetric S hS) i z)
  have hc : RetainedHodge.sign S i z.val • actualTwoFormCoefficientHodge c = c := by
    erw [← RetainedHodge.hodge_smoothFrame S hS i z.val z.property]
    have hp := p.2.property
    change ((RetainedHodge.hodgeTwo S hS)).star i z p.2.val = p.2.val at hp
    erw [hp]
  have hcsum : (∑ k : Fin 6, ‖c k‖ ^ 2) = 2 * ∑ j : Fin 3, ‖firstThree c j‖ ^ 2 := by
    calc
      _ = ∑ k : Fin 6, ‖SignedSelfDual.coefficients (RetainedHodge.sign S i z.val) (firstThree c) k‖ ^ 2 :=
        congrArg (fun f : Fin 6 → (OriginalNativeColour S) i => ∑ k, ‖f k‖ ^ 2) (SignedSelfDual.coefficients_firstThree (RetainedHodge.sign S i z.val) c hc).symm
      _ = _ := SignedSelfDual.coefficients_norm_sq (RetainedHodge.sign S i z.val) (RetainedHodge.sign_square S i z.val) (firstThree c)
  change ‖normalizedTargetComponents (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i) (p.1,firstThree c)‖ ^ 2 = _
  erw [normalizedTargetComponents_norm_sq,
    originalExterior_norm_six_smoothFrame S hS i z p]
  exact congrArg (fun t : ℝ => ‖p.1‖ ^ 2 + t) hcsum.symm

/-- An actual isometry of the genuine half-ordered target, not a rank-only proxy. -/
def originalTargetIsometry (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i) :
    NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 12) :=
  { (originalTargetFrame S hS i z).toLinearEquiv with
    norm_map' := fun p => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (originalTargetFrame_norm_sq S hS i z p) }

theorem originalTargetFrame_pairing (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).domain i)
    (p q : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i z) :
    inner ℝ (originalTargetFrame S hS i z p)
      (originalTargetFrame S hS i z q) = inner ℝ p q :=
  (originalTargetIsometry S hS i z).inner_map_map p q


#print axioms originalTargetFrame_norm_sq
#print axioms originalTargetFrame_pairing
end P053.RetainedFrame
