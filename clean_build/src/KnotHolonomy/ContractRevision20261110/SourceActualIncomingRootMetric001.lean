import KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootCollar001
import KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
import KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus

/-!
The full-axis positive smooth tensor in an actual incoming root-ball
chart. It is defined from the original explicit unknot native tensor and
the independently constructed root-collar diffeomorphism. Neither the
nonlinear lift to S.atlas nor an unproved global cap metric is used.
Matching to the original physical metric is a separate theorem.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Function Filter Topology Manifold Metric Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootMetric001

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceActualCapCoveredCollar
open KnotHolonomy.ContractRevision20261109.SourceActualCapNativeFullMetric
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus
open SourceActualCapAttachment SourceActualCapAttachmentSmooth
open SourceActualIncomingRootTube001 SourceActualIncomingRootCollar001

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (s₀ : Circle)

def incomingRootFullInclusion (q : IncomingRootCollarSource x d s₀) : NativeFullCollarSource :=
  (q.1.val, q.2.val)

theorem incomingRootFullInclusion_smooth :
    ContMDiff IncomingRootCollarModel CoveredCollarModel ∞ (incomingRootFullInclusion x d s₀) :=
  ((contMDiff_subtype_val (U := incomingRootTubeDomain s₀)).comp contMDiff_fst).prodMk
    ((contMDiff_subtype_val (U := capAttachmentTimeOpen x d)).comp contMDiff_snd)

theorem incomingRootFullInclusion_derivative (q : IncomingRootCollarSource x d s₀)
    (u : TangentSpace IncomingRootCollarModel q) :
    mfderiv IncomingRootCollarModel CoveredCollarModel (incomingRootFullInclusion x d s₀) q u =
      (mfderiv sourceModel sourceModel
        (Subtype.val : incomingRootTubeDomain s₀ → Source) q.1 u.1,
       mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (Subtype.val : capAttachmentTimeOpen x d → ℝ) q.2 u.2) := by
  change mfderiv IncomingRootCollarModel CoveredCollarModel
    (Prod.map (Subtype.val : incomingRootTubeDomain s₀ → Source)
      (Subtype.val : capAttachmentTimeOpen x d → ℝ)) q u = _
  rw [mfderiv_prodMap
    ((contMDiff_subtype_val (n := ∞) q.1).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) q.2).mdifferentiableAt (by simp))]
  rfl

theorem incomingRootFullInclusion_derivative_injective (q : IncomingRootCollarSource x d s₀) :
    Injective (mfderiv IncomingRootCollarModel CoveredCollarModel
      (incomingRootFullInclusion x d s₀) q) := by
  intro u v huv
  rw [incomingRootFullInclusion_derivative, incomingRootFullInclusion_derivative] at huv
  exact Prod.ext
    ((open_inclusion_derivative_bijective sourceModel (incomingRootTubeDomain s₀) q.1).1
      (congrArg Prod.fst huv))
    ((open_inclusion_derivative_bijective 𝓘(ℝ, ℝ) (capAttachmentTimeOpen x d) q.2).1
      (congrArg Prod.snd huv))

def incomingRootSourceTensor (q : IncomingRootCollarSource x d s₀) :
    TangentSpace IncomingRootCollarModel q →L[ℝ]
      TangentSpace IncomingRootCollarModel q →L[ℝ] ℝ :=
  smoothTensorPullback IncomingRootCollarModel CoveredCollarModel
    (incomingRootFullInclusion x d s₀) (nativeFullCollarTensor unknotRepresentative) q

theorem incomingRootSourceTensor_symmetric (q : IncomingRootCollarSource x d s₀)
    (u v : TangentSpace IncomingRootCollarModel q) :
    incomingRootSourceTensor x d s₀ q u v = incomingRootSourceTensor x d s₀ q v u :=
  smoothTensorPullback_symmetric IncomingRootCollarModel CoveredCollarModel
    (incomingRootFullInclusion x d s₀) (nativeFullCollarTensor unknotRepresentative)
    (nativeFullCollarTensor_symmetric unknotRepresentative) q u v

theorem incomingRootSourceTensor_positive (q : IncomingRootCollarSource x d s₀)
    (u : TangentSpace IncomingRootCollarModel q) (hu : u ≠ 0) :
    0 < incomingRootSourceTensor x d s₀ q u u := by
  unfold incomingRootSourceTensor
  rw [smoothTensorPullback_apply]
  apply nativeFullCollarTensor_positive unknotRepresentative (incomingRootFullInclusion x d s₀ q)
  intro hzero
  exact hu ((incomingRootFullInclusion_derivative_injective x d s₀ q)
    (hzero.trans (map_zero _).symm))

theorem incomingRootSourceTensor_quadratic_smooth :
    ContMDiff IncomingRootCollarModel.tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle IncomingRootCollarModel (IncomingRootCollarSource x d s₀) =>
        incomingRootSourceTensor x d s₀ q.proj q.2 q.2) :=
  smoothTensorPullback_quadratic_smooth IncomingRootCollarModel CoveredCollarModel
    (incomingRootFullInclusion x d s₀) (incomingRootFullInclusion_smooth x d s₀)
    (nativeFullCollarTensor unknotRepresentative)
    (nativeFullCollarTensor_quadratic_smooth unknotRepresentative)

variable (n : ℕ) (hn : 0 < n)

theorem incomingRootCollarInverse_derivative_injective (y : incomingRootCollarImage x d n hn s₀) :
    Injective (mfderiv (𝓡 4) IncomingRootCollarModel
      (incomingRootCollarDiffeomorph x d n hn s₀).symm y) := by
  let e := incomingRootCollarDiffeomorph x d n hn s₀
  have he : e ∘ e.symm = id := funext e.apply_symm_apply
  have hD := mfderiv_comp y (e.contMDiff.mdifferentiable (by simp) _)
    (e.symm.contMDiff.mdifferentiable (by simp) y)
  rw [he, mfderiv_id] at hD
  intro u v huv
  have h := congrArg (mfderiv IncomingRootCollarModel (𝓡 4) e (e.symm y)) huv
  have hDu := congrArg (fun L => L u) hD
  have hDv := congrArg (fun L => L v) hD
  exact hDu.trans (h.trans hDv.symm)

def incomingRootBallTensor (y : incomingRootCollarImage x d n hn s₀) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ :=
  smoothTensorPullback (𝓡 4) IncomingRootCollarModel
    (incomingRootCollarDiffeomorph x d n hn s₀).symm (incomingRootSourceTensor x d s₀) y

theorem incomingRootBallTensor_symmetric (y : incomingRootCollarImage x d n hn s₀)
    (u v : TangentSpace (𝓡 4) y) :
    incomingRootBallTensor x d s₀ n hn y u v = incomingRootBallTensor x d s₀ n hn y v u :=
  smoothTensorPullback_symmetric (𝓡 4) IncomingRootCollarModel
    (incomingRootCollarDiffeomorph x d n hn s₀).symm (incomingRootSourceTensor x d s₀)
    (incomingRootSourceTensor_symmetric x d s₀) y u v

theorem incomingRootBallTensor_positive (y : incomingRootCollarImage x d n hn s₀)
    (u : TangentSpace (𝓡 4) y) (hu : u ≠ 0) :
    0 < incomingRootBallTensor x d s₀ n hn y u u := by
  unfold incomingRootBallTensor
  rw [smoothTensorPullback_apply]
  apply incomingRootSourceTensor_positive x d s₀
  intro hzero
  exact hu ((incomingRootCollarInverse_derivative_injective x d s₀ n hn y)
    (hzero.trans (map_zero _).symm))

theorem incomingRootBallTensor_quadratic_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun y : TangentBundle (𝓡 4) (incomingRootCollarImage x d n hn s₀) =>
        incomingRootBallTensor x d s₀ n hn y.proj y.2 y.2) :=
  smoothTensorPullback_quadratic_smooth (𝓡 4) IncomingRootCollarModel
    (incomingRootCollarDiffeomorph x d n hn s₀).symm
    (incomingRootCollarDiffeomorph x d n hn s₀).symm.contMDiff
    (incomingRootSourceTensor x d s₀) (incomingRootSourceTensor_quadratic_smooth x d s₀)

theorem incomingRootBallTensor_pullback :
    smoothTensorPullback IncomingRootCollarModel (𝓡 4)
      (incomingRootCollarDiffeomorph x d n hn s₀)
      (incomingRootBallTensor x d s₀ n hn) = incomingRootSourceTensor x d s₀ := by
  let e := incomingRootCollarDiffeomorph x d n hn s₀
  change smoothTensorPullback IncomingRootCollarModel (𝓡 4) e
    (smoothTensorPullback (𝓡 4) IncomingRootCollarModel e.symm
      (incomingRootSourceTensor x d s₀)) = _
  rw [smoothTensorPullback_comp IncomingRootCollarModel (𝓡 4) IncomingRootCollarModel
    e e.symm (incomingRootSourceTensor x d s₀)
    (e.contMDiff.mdifferentiable (by simp)) (e.symm.contMDiff.mdifferentiable (by simp))]
  have he : e.symm ∘ e = id := funext e.symm_apply_apply
  rw [he, smoothTensorPullback_id]

#print axioms incomingRootBallTensor_positive
#print axioms incomingRootBallTensor_quadratic_smooth
#print axioms incomingRootBallTensor_pullback

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootMetric001
end
