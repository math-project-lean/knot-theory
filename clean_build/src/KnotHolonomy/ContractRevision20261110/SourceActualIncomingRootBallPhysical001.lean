import KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootMetricMatch001

/-!
The actual punctured incoming root collar is read in its literal E4 ball
chart. Its inverse is the already constructed root-collar inverse, with
only the original open-subtype restriction. The original physical map is
the same incoming overlap after C_n. Pullback composition transfers the
proved product-source metric equality to every actual ball tangent.

No product-model/E4 identification, new cap metric, or extra SOURCE
hypothesis is used. DRAFT_UNCOMPILED: parent and owner audits are pending.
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

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallPhysical001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus
open SourceActualCapAttachment SourceActualCapAttachmentSmooth
open SourceActualIncomingAttachment001 SourceActualIncomingAttachmentSmooth001
open SourceActualIncomingBallNative001 SourceActualIncomingRootTube001
open SourceActualIncomingRootCollar001 SourceActualIncomingRootMetric001
open SourceActualIncomingRootMetricMatch001

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (s₀ : Circle)
  (n : ℕ) (hn : 0 < n)

def incomingMetricBallOpen : TopologicalSpace.Opens (incomingRootCollarImage x d n hn s₀) where
  carrier := {y | ((incomingRootCollarDiffeomorph x d n hn s₀).symm y).1.val ∈
    incomingRootMetricPuncturedTube s₀}
  is_open' := (incomingRootMetricPuncturedTube s₀).isOpen.preimage
    ((continuous_subtype_val.comp continuous_fst).comp
      (incomingRootCollarDiffeomorph x d n hn s₀).symm.continuous)

def incomingMetricBallPoint (q : IncomingRootMetricPuncturedSource x d s₀) :
    incomingMetricBallOpen x d s₀ n hn :=
  ⟨incomingMetricRootPoint x d s₀ n hn q, by
    change ((incomingRootCollarDiffeomorph x d n hn s₀).symm
      (incomingRootCollarDiffeomorph x d n hn s₀ (incomingMetricToRoot x d s₀ q))).1.val ∈
        incomingRootMetricPuncturedTube s₀
    rw [Diffeomorph.symm_apply_apply]
    exact q.1.property⟩

def incomingMetricBallInverse (y : incomingMetricBallOpen x d s₀ n hn) :
    IncomingRootMetricPuncturedSource x d s₀ :=
  (⟨((incomingRootCollarDiffeomorph x d n hn s₀).symm y.val).1.val, y.property⟩,
    ((incomingRootCollarDiffeomorph x d n hn s₀).symm y.val).2)

theorem incomingMetricBallInverse_toRoot (y : incomingMetricBallOpen x d s₀ n hn) :
    incomingMetricToRoot x d s₀ (incomingMetricBallInverse x d s₀ n hn y) =
      (incomingRootCollarDiffeomorph x d n hn s₀).symm y.val := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · rfl

theorem incomingMetricBallInverse_rootPoint (y : incomingMetricBallOpen x d s₀ n hn) :
    incomingMetricRootPoint x d s₀ n hn (incomingMetricBallInverse x d s₀ n hn y) = y.val := by
  change incomingRootCollarDiffeomorph x d n hn s₀
    (incomingMetricToRoot x d s₀ (incomingMetricBallInverse x d s₀ n hn y)) = y.val
  rw [incomingMetricBallInverse_toRoot, Diffeomorph.apply_symm_apply]

theorem incomingMetricBallInverse_point (q : IncomingRootMetricPuncturedSource x d s₀) :
    incomingMetricBallInverse x d s₀ n hn (incomingMetricBallPoint x d s₀ n hn q) = q := by
  have h := (incomingRootCollarDiffeomorph x d n hn s₀).symm_apply_apply
    (incomingMetricToRoot x d s₀ q)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun p : IncomingRootCollarSource x d s₀ => p.1.val) h
  · exact congrArg (fun p : IncomingRootCollarSource x d s₀ => p.2) h

theorem incomingMetricBallPoint_inverse (y : incomingMetricBallOpen x d s₀ n hn) :
    incomingMetricBallPoint x d s₀ n hn (incomingMetricBallInverse x d s₀ n hn y) = y := by
  apply Subtype.ext
  exact incomingMetricBallInverse_rootPoint x d s₀ n hn y

theorem incomingMetricBallPoint_smooth :
    ContMDiff IncomingRootCollarModel (𝓡 4) ∞ (incomingMetricBallPoint x d s₀ n hn) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingMetricBallOpen x d s₀ n hn) _).mp
  exact incomingMetricRootPoint_smooth x d s₀ n hn

theorem incomingMetricBallInverse_smooth :
    ContMDiff (𝓡 4) IncomingRootCollarModel ∞ (incomingMetricBallInverse x d s₀ n hn) := by
  have he : ContMDiff (𝓡 4) IncomingRootCollarModel ∞
      (fun y : incomingMetricBallOpen x d s₀ n hn =>
        (incomingRootCollarDiffeomorph x d n hn s₀).symm y.val) :=
    (incomingRootCollarDiffeomorph x d n hn s₀).symm.contMDiff.comp contMDiff_subtype_val
  have hf : ContMDiff (𝓡 4) sourceModel ∞
      (fun y : incomingMetricBallOpen x d s₀ n hn =>
        (incomingMetricBallInverse x d s₀ n hn y).1) := by
    apply (ContMDiff.subtypeVal_comp_iff (incomingRootMetricPuncturedTube s₀) _).mp
    exact (contMDiff_subtype_val (U := incomingRootTubeDomain s₀)).comp he.fst
  exact hf.prodMk he.snd

def incomingMetricBallDiffeomorph :
    Diffeomorph IncomingRootCollarModel (𝓡 4)
      (IncomingRootMetricPuncturedSource x d s₀) (incomingMetricBallOpen x d s₀ n hn) ∞ where
  toEquiv :=
    { toFun := incomingMetricBallPoint x d s₀ n hn
      invFun := incomingMetricBallInverse x d s₀ n hn
      left_inv := incomingMetricBallInverse_point x d s₀ n hn
      right_inv := incomingMetricBallPoint_inverse x d s₀ n hn }
  contMDiff_toFun := incomingMetricBallPoint_smooth x d s₀ n hn
  contMDiff_invFun := incomingMetricBallInverse_smooth x d s₀ n hn

/-- The existing root-ball metric restricted with the actual inclusion
differential, not a newly supplied tensor on a replacement model. -/
def incomingMetricBallTensor (y : incomingMetricBallOpen x d s₀ n hn) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ :=
  smoothTensorPullback (𝓡 4) (𝓡 4)
    (Subtype.val : incomingMetricBallOpen x d s₀ n hn → incomingRootCollarImage x d n hn s₀)
    (incomingRootBallTensor x d s₀ n hn) y

theorem incomingMetricBallTensor_positive (y : incomingMetricBallOpen x d s₀ n hn)
    (u : TangentSpace (𝓡 4) y) (hu : u ≠ 0) :
    0 < incomingMetricBallTensor x d s₀ n hn y u u := by
  unfold incomingMetricBallTensor
  rw [smoothTensorPullback_apply]
  apply incomingRootBallTensor_positive x d s₀ n hn
  intro hzero
  exact hu ((open_inclusion_derivative_bijective (𝓡 4)
    (incomingMetricBallOpen x d s₀ n hn) y).1 (hzero.trans (map_zero _).symm))

theorem incomingMetricBallTensor_quadratic_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun y : TangentBundle (𝓡 4) (incomingMetricBallOpen x d s₀ n hn) =>
        incomingMetricBallTensor x d s₀ n hn y.proj y.2 y.2) :=
  smoothTensorPullback_quadratic_smooth (𝓡 4) (𝓡 4)
    (Subtype.val : incomingMetricBallOpen x d s₀ n hn → incomingRootCollarImage x d n hn s₀)
    contMDiff_subtype_val (incomingRootBallTensor x d s₀ n hn)
    (incomingRootBallTensor_quadratic_smooth x d s₀ n hn)

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
  (hS : S.GeometryConditions) (hnu : 0 < nu)

def incomingMetricBallPhysical (y : incomingMetricBallOpen x d s₀ nu hnu) :
    ASDGeometry.Complement S.completion :=
  incomingMetricPhysicalPoint x d s₀ S (incomingMetricBallInverse x d s₀ nu hnu y)

theorem incomingMetricBallPhysical_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingMetricBallPhysical x d s₀ S hnu) :=
  (incomingMetricPhysicalPoint_smooth x d s₀ S).comp
    (incomingMetricBallInverse_smooth x d s₀ nu hnu)

theorem incomingMetricBallPhysical_readback (y : incomingMetricBallOpen x d s₀ nu hnu) :
    incomingNativeBallMap nu y.val.val ∈ (actualIncomingOverlap x d S.completion).source ∧
      (incomingMetricBallPhysical x d s₀ S hnu y).val =
        (actualIncomingOverlap x d S.completion (incomingNativeBallMap nu y.val.val)).val := by
  have h := incomingMetricPhysicalPoint_readback x d s₀ S hnu
    (incomingMetricBallInverse x d s₀ nu hnu y)
  rw [incomingMetricBallInverse_rootPoint] at h
  exact h

include hS in
theorem incomingMetricBallTensor_original_pullback :
    incomingMetricBallTensor x d s₀ nu hnu =
      smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricBallPhysical x d s₀ S hnu)
        S.metricData.metric.tensor := by
  let f := incomingMetricRootPoint x d s₀ nu hnu
  let j := incomingMetricBallInverse x d s₀ nu hnu
  let P := incomingMetricPhysicalPoint x d s₀ S
  let g := incomingRootBallTensor x d s₀ nu hnu
  have hf := (incomingMetricRootPoint_smooth x d s₀ nu hnu).mdifferentiable (by simp)
  have hj := (incomingMetricBallInverse_smooth x d s₀ nu hnu).mdifferentiable (by simp)
  have hP := (incomingMetricPhysicalPoint_smooth x d s₀ S).mdifferentiable (by simp)
  have hread : f ∘ j =
      (Subtype.val : incomingMetricBallOpen x d s₀ nu hnu → incomingRootCollarImage x d nu hnu s₀) :=
    funext (incomingMetricBallInverse_rootPoint x d s₀ nu hnu)
  have hsource : smoothTensorPullback IncomingRootCollarModel (𝓡 4) f g =
      smoothTensorPullback IncomingRootCollarModel (𝓡 4) P S.metricData.metric.tensor := by
    funext q
    ext u v
    exact incomingRootBallTensor_original_metric x d s₀ S hS hnu q u v
  change smoothTensorPullback (𝓡 4) (𝓡 4)
    (Subtype.val : incomingMetricBallOpen x d s₀ nu hnu → incomingRootCollarImage x d nu hnu s₀) g = _
  calc
    _ = smoothTensorPullback (𝓡 4) (𝓡 4) (f ∘ j) g := by rw [hread]
    _ = smoothTensorPullback (𝓡 4) IncomingRootCollarModel j
        (smoothTensorPullback IncomingRootCollarModel (𝓡 4) f g) :=
      (smoothTensorPullback_comp (𝓡 4) IncomingRootCollarModel (𝓡 4) j f g hj hf).symm
    _ = smoothTensorPullback (𝓡 4) IncomingRootCollarModel j
        (smoothTensorPullback IncomingRootCollarModel (𝓡 4) P S.metricData.metric.tensor) := by
      rw [hsource]
    _ = smoothTensorPullback (𝓡 4) (𝓡 4) (P ∘ j) S.metricData.metric.tensor :=
      smoothTensorPullback_comp (𝓡 4) IncomingRootCollarModel (𝓡 4) j P
        S.metricData.metric.tensor hj hP
    _ = _ := rfl

include hS in
theorem incomingMetricBallTensor_original_metric (y : incomingMetricBallOpen x d s₀ nu hnu)
    (u v : TangentSpace (𝓡 4) y) :
    incomingMetricBallTensor x d s₀ nu hnu y u v =
      S.metricData.metric.tensor (incomingMetricBallPhysical x d s₀ S hnu y)
        (mfderiv (𝓡 4) (𝓡 4) (incomingMetricBallPhysical x d s₀ S hnu) y u)
        (mfderiv (𝓡 4) (𝓡 4) (incomingMetricBallPhysical x d s₀ S hnu) y v) :=
  congrArg (fun T => T y u v) (incomingMetricBallTensor_original_pullback x d s₀ S hS hnu)

#print axioms incomingMetricBallDiffeomorph
#print axioms incomingMetricBallPhysical_readback
#print axioms incomingMetricBallTensor_original_metric
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallPhysical001
