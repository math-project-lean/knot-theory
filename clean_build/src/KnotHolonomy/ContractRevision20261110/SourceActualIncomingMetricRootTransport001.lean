import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricWindows001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricPhysical001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallSheets001
import KnotHolonomy.ContractRevision20261110.SourcePartialMetricCompatibility001

/-!
Transport of the qualified full-axis root tensor to the SAME incoming ball
tangent bundle. The actual punctured root-ball chart supplies a common
E4-model source for comparison with the original physical collar. Both
maps and all their derivatives are literal inclusions or the fixed C_n
physical map. No metric-matching supplier is added to SOURCE hypotheses.

NEW_UNBUILT: no kernel or recursive-axiom credit until a same-source receipt.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricRootTransport001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open SourceActualCapAttachment SourceActualCapAttachmentSmooth
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingRootCollar001 SourceActualIncomingRootMetric001
open SourceActualIncomingRootMetricMatch001 SourceActualIncomingRootBallPhysical001
open SourceActualIncomingRootBallSheets001 SourceActualIncomingMetricWindows001
open SourceActualIncomingOriginalMeasure001 SourceActualIncomingMetricPhysical001
open SourceOpenInclusionSmooth001 SourcePartialMetricPullback001
open SourcePartialMetricCompatibility001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (hn : 0 < n) (s₀ : Circle)

def incomingMetricRootAnchor : incomingRootCollarImage x d n hn s₀ :=
  incomingRootCollarDiffeomorph x d n hn s₀
    (incomingMetricAxisParameter x d s₀
      ⟨capAttachmentWidth x d / 2, by
        change 0 < capAttachmentWidth x d / 2 ∧
          capAttachmentWidth x d / 2 < capAttachmentWidth x d
        constructor <;> linarith [capAttachmentWidth_pos x d]⟩)

def incomingMetricRootInclusion :
    PartialDiffeomorph (𝓡 4) (𝓡 4)
      (incomingRootCollarImage x d n hn s₀) incomingCapBall ∞ :=
  openInclusionPartialDiffeomorph (𝓡 4) (incomingRootCollarImage x d n hn s₀)
    (incomingMetricRootAnchor x d n hn s₀)

theorem incomingMetricRootInclusion_target :
    (incomingMetricRootInclusion x d n hn s₀).target =
      (incomingRootCollarImage x d n hn s₀ : Set incomingCapBall) :=
  openInclusionPartialDiffeomorph_target (𝓡 4) (incomingRootCollarImage x d n hn s₀)
    (incomingMetricRootAnchor x d n hn s₀)

def incomingMetricRootTensor (y : incomingCapBall) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ :=
  partialInverseMetric (𝓡 4) (incomingMetricRootInclusion x d n hn s₀)
    (incomingRootBallTensor x d s₀ n hn) y

theorem incomingMetricRootTensor_symmetric (y : incomingCapBall)
    (u v : TangentSpace (𝓡 4) y) :
    incomingMetricRootTensor x d n hn s₀ y u v =
      incomingMetricRootTensor x d n hn s₀ y v u :=
  partialInverseMetric_symmetric (𝓡 4) (incomingMetricRootInclusion x d n hn s₀)
    (incomingRootBallTensor x d s₀ n hn)
    (incomingRootBallTensor_symmetric x d s₀ n hn) y u v

theorem incomingMetricRootTensor_positive (y : incomingCapBall)
    (hy : y ∈ incomingRootCollarImage x d n hn s₀)
    (u : TangentSpace (𝓡 4) y) (hu : u ≠ 0) :
    0 < incomingMetricRootTensor x d n hn s₀ y u u := by
  apply partialInverseMetric_positive (𝓡 4) (incomingMetricRootInclusion x d n hn s₀)
    (incomingRootBallTensor x d s₀ n hn)
    (incomingRootBallTensor_positive x d s₀ n hn) y _ u hu
  rwa [incomingMetricRootInclusion_target]

theorem incomingMetricRootTensor_quadratic_smoothOn :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall =>
        incomingMetricRootTensor x d n hn s₀ z.proj z.2 z.2)
      {z | z.proj ∈ incomingRootCollarImage x d n hn s₀} := by
  have h : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall =>
        incomingMetricRootTensor x d n hn s₀ z.proj z.2 z.2)
      {z | z.proj ∈ (incomingMetricRootInclusion x d n hn s₀).target} :=
    partialInverseMetric_quadratic_smoothOn (𝓡 4)
      (incomingMetricRootInclusion x d n hn s₀) (incomingRootBallTensor x d s₀ n hn)
      (incomingRootBallTensor_quadratic_smooth x d s₀ n hn)
  rw [incomingMetricRootInclusion_target] at h
  exact h

theorem incomingMetricRootTensor_readback
    (q : incomingRootCollarImage x d n hn s₀) (u v : TangentSpace (𝓡 4) q) :
    incomingMetricRootTensor x d n hn s₀ q.val
      (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : incomingRootCollarImage x d n hn s₀ → incomingCapBall) q u)
      (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : incomingRootCollarImage x d n hn s₀ → incomingCapBall) q v) =
      incomingRootBallTensor x d s₀ n hn q u v :=
  partialInverseMetric_actual_readback (𝓡 4) (incomingMetricRootInclusion x d n hn s₀)
    (incomingRootBallTensor x d s₀ n hn) q (mem_univ _) u v

/-- The common source really is the restricted root-ball chart, mapped by
literal inclusion to the same original off-axis collar. -/
def incomingMetricBallToPhysicalCollar (q : incomingMetricBallOpen x d s₀ n hn) :
    incomingOriginalMeasureCollarOpen x d :=
  ⟨q.val.val, (incomingRootImageToAttachment x d n hn s₀ q.val).property,
    incomingMetricBall_not_divisor x d s₀ n hn q⟩

theorem incomingMetricBallToPhysicalCollar_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingMetricBallToPhysicalCollar x d n hn s₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingOriginalMeasureCollarOpen x d) _).mp
  exact (contMDiff_subtype_val (U := incomingRootCollarImage x d n hn s₀)).comp
    (contMDiff_subtype_val (U := incomingMetricBallOpen x d s₀ n hn))

theorem incomingMetricBallAmbientInclusion_derivative_bijective
    (q : incomingMetricBallOpen x d s₀ n hn) :
    Bijective (mfderiv (𝓡 4) (𝓡 4)
      (fun y : incomingMetricBallOpen x d s₀ n hn => y.val.val) q) := by
  change Bijective (mfderiv (𝓡 4) (𝓡 4)
    ((Subtype.val : incomingRootCollarImage x d n hn s₀ → incomingCapBall) ∘
      (Subtype.val : incomingMetricBallOpen x d s₀ n hn →
        incomingRootCollarImage x d n hn s₀)) q)
  rw [mfderiv_comp q
    ((contMDiff_subtype_val (I := 𝓡 4) (n := ∞) q.val).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓡 4) (n := ∞) q).mdifferentiableAt (by simp))]
  exact (open_inclusion_derivative_bijective (𝓡 4)
    (incomingRootCollarImage x d n hn s₀) q.val).comp
    (open_inclusion_derivative_bijective (𝓡 4) (incomingMetricBallOpen x d s₀ n hn) q)

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
  (hS : S.GeometryConditions) (hnu : 0 < nu)

theorem incomingMetricBallToPhysicalCollar_readback :
    incomingMetricCoveredPhysical x d S ∘ incomingMetricBallToPhysicalCollar x d nu hnu s₀ =
      incomingMetricBallPhysical x d s₀ S hnu := by
  funext q
  apply Subtype.ext
  exact (incomingMetricCoveredPhysical_readback x d S
    (incomingMetricBallToPhysicalCollar x d nu hnu s₀ q)).trans
    (incomingMetricBallPhysical_readback x d s₀ S hnu q).2.symm

include hS in
theorem incomingMetricBallTensor_coveredTensor :
    incomingMetricBallTensor x d s₀ nu hnu =
      smoothTensorPullback (𝓡 4) (𝓡 4)
        (incomingMetricBallToPhysicalCollar x d nu hnu s₀)
        (incomingMetricCoveredTensor x d S) := by
  rw [incomingMetricBallTensor_original_pullback x d s₀ S hS hnu]
  change smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricBallPhysical x d s₀ S hnu)
    S.metricData.metric.tensor = smoothTensorPullback (𝓡 4) (𝓡 4)
      (incomingMetricBallToPhysicalCollar x d nu hnu s₀)
      (smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricCoveredPhysical x d S)
        S.metricData.metric.tensor)
  rw [smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4)
    (incomingMetricBallToPhysicalCollar x d nu hnu s₀) (incomingMetricCoveredPhysical x d S)
    S.metricData.metric.tensor
    ((incomingMetricBallToPhysicalCollar_smooth x d nu hnu s₀).mdifferentiable (by simp))
    ((incomingMetricCoveredPhysical_smooth x d S hnu).mdifferentiable (by simp))]
  rw [incomingMetricBallToPhysicalCollar_readback]

include hS in
theorem incomingMetricRootTensor_physical_on_punctured
    (q : incomingMetricBallOpen x d s₀ nu hnu) :
    incomingMetricRootTensor x d nu hnu s₀ q.val.val =
      incomingMetricPhysicalTensor x d S q.val.val := by
  apply partialInverseMetric_eq_of_common_pullback (𝓡 4)
    (incomingMetricRootInclusion x d nu hnu s₀) (incomingMetricCollarInclusion x d)
    (incomingRootBallTensor x d s₀ nu hnu) (incomingMetricCoveredTensor x d S)
    (Subtype.val : incomingMetricBallOpen x d s₀ nu hnu →
      incomingRootCollarImage x d nu hnu s₀)
    (incomingMetricBallToPhysicalCollar x d nu hnu s₀)
    contMDiff_subtype_val (incomingMetricBallToPhysicalCollar_smooth x d nu hnu s₀)
    (fun _ => mem_univ _) (fun _ => mem_univ _) (fun _ => rfl) ?_ q
    (incomingMetricBallAmbientInclusion_derivative_bijective x d nu hnu s₀ q).2
  intro y u v
  exact congrArg (fun T => T y u v) (incomingMetricBallTensor_coveredTensor x d s₀ S hS hnu)

include hS in
theorem incomingMetricRootTensor_physical_on_fullOpen_offAxis (y : incomingCapBall)
    (hy : y ∈ incomingRootMetricFullOpen x d nu hnu s₀)
    (haxis : y ∉ incomingCapDivisor) :
    incomingMetricRootTensor x d nu hnu s₀ y = incomingMetricPhysicalTensor x d S y := by
  obtain ⟨hyroot, hpunctured⟩ :=
    incomingRootMetricFullOpen_offAxis x d nu hnu s₀ y hy haxis
  exact incomingMetricRootTensor_physical_on_punctured x d s₀ S hS hnu
    ⟨⟨y, hyroot⟩, hpunctured⟩

#print axioms incomingMetricRootTensor_quadratic_smoothOn
#print axioms incomingMetricBallTensor_coveredTensor
#print axioms incomingMetricRootTensor_physical_on_fullOpen_offAxis
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricRootTransport001
