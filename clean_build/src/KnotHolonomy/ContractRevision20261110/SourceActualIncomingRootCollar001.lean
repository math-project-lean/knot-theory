import KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootTube001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachmentSmooth001

/-!
The actual fixed incoming root-ball collar chart is a diffeomorphism onto
its open image, including the original planar axis. The inverse uses the
already qualified original radial collar inverse and the explicit local
frame twist inverse. It is independent of a nonlinear lift to S.atlas.
The attachment width and inward radial time are the original retained ones.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology Manifold Metric
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootCollar001

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity
open SourceActualCapAttachment SourceActualCapAttachmentSmooth
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingRootTube001
open SourceActualIncomingRootBallParameter001 SourceActualIncomingBallNative001
open SourceNativeComplexCover
local instance : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) :=
  ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩

abbrev IncomingRootCollarModel := sourceModel.prod 𝓘(ℝ, ℝ)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev IncomingRootCollarSource (s₀ : Circle) :=
  incomingRootTubeDomain s₀ × capAttachmentTimeOpen x d

variable (n : ℕ) (hn : 0 < n) (s₀ : Circle)

def incomingRootCollarSphereTime (q : IncomingRootCollarSource x d s₀) :
    UnitS3 × capAttachmentTimeOpen x d :=
  ((incomingRootSphereDiffeomorph n hn s₀ q.1).val, q.2)

theorem incomingRootCollarSphereTime_smooth :
    ContMDiff IncomingRootCollarModel SphereTimeModel ∞
      (incomingRootCollarSphereTime x d n hn s₀) :=
  (((contMDiff_subtype_val (U := incomingRootSphereImage s₀)).comp
    (incomingRootSphereDiffeomorph n hn s₀).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd

theorem incomingRootCollarSphereTime_isOpenEmbedding :
    IsOpenEmbedding (incomingRootCollarSphereTime x d n hn s₀) :=
  (((incomingRootSphereImage s₀).isOpen.isOpenEmbedding_subtypeVal).comp
    (incomingRootSphereDiffeomorph n hn s₀).toHomeomorph.isOpenEmbedding).prodMap IsOpenEmbedding.id

def incomingRootCollarPoint (q : IncomingRootCollarSource x d s₀) : incomingCapBall :=
  incomingAttachmentCapPoint x d (incomingRootCollarSphereTime x d n hn s₀ q)

theorem incomingRootCollarPoint_smooth :
    ContMDiff IncomingRootCollarModel (𝓡 4) ∞ (incomingRootCollarPoint x d n hn s₀) :=
  (incomingAttachmentCapPoint_smooth x d).comp (incomingRootCollarSphereTime_smooth x d n hn s₀)

theorem incomingRootCollarPoint_isOpenEmbedding :
    IsOpenEmbedding (incomingRootCollarPoint x d n hn s₀) :=
  (incomingAttachmentCapPoint_isOpenEmbedding x d).comp
    (incomingRootCollarSphereTime_isOpenEmbedding x d n hn s₀)

def incomingRootCollarImage : TopologicalSpace.Opens incomingCapBall :=
  ⟨range (incomingRootCollarPoint x d n hn s₀),
    (incomingRootCollarPoint_isOpenEmbedding x d n hn s₀).isOpen_range⟩

def incomingRootCollarIntoImage (q : IncomingRootCollarSource x d s₀) :
    incomingRootCollarImage x d n hn s₀ :=
  ⟨incomingRootCollarPoint x d n hn s₀ q, ⟨q, rfl⟩⟩

def incomingRootImageToAttachment (y : incomingRootCollarImage x d n hn s₀) :
    incomingAttachmentCapImage x d :=
  ⟨y.val, by
    obtain ⟨q, hq⟩ := y.property
    exact ⟨incomingRootCollarSphereTime x d n hn s₀ q, hq⟩⟩

theorem incomingRootImageToAttachment_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingRootImageToAttachment x d n hn s₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingAttachmentCapImage x d) _).mp
  exact contMDiff_subtype_val

theorem incomingRootImage_attachment_inverse (q : IncomingRootCollarSource x d s₀) :
    incomingAttachmentCapInverse x d
      (incomingRootImageToAttachment x d n hn s₀ (incomingRootCollarIntoImage x d n hn s₀ q)) =
      incomingRootCollarSphereTime x d n hn s₀ q := by
  change (incomingAttachmentCapChart x d).symm
      (incomingAttachmentCapPoint x d (incomingRootCollarSphereTime x d n hn s₀ q)) = _
  exact (incomingAttachmentCapChart x d).left_inv (mem_univ _)

def incomingRootImageSphere (y : incomingRootCollarImage x d n hn s₀) :
    incomingRootSphereImage s₀ :=
  ⟨(incomingAttachmentCapInverse x d (incomingRootImageToAttachment x d n hn s₀ y)).1, by
    rcases y with ⟨y, q, rfl⟩
    change (incomingAttachmentCapInverse x d
      (incomingRootImageToAttachment x d n hn s₀ (incomingRootCollarIntoImage x d n hn s₀ q))).1 ∈ _
    rw [incomingRootImage_attachment_inverse]
    exact (incomingRootSphereDiffeomorph n hn s₀ q.1).property⟩

theorem incomingRootImageSphere_smooth :
    ContMDiff (𝓡 4) (𝓡 3) ∞ (incomingRootImageSphere x d n hn s₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingRootSphereImage s₀) _).mp
  exact ((incomingAttachmentCapInverse_smooth x d).comp
    (incomingRootImageToAttachment_smooth x d n hn s₀)).fst

def incomingRootCollarInverse (y : incomingRootCollarImage x d n hn s₀) :
    IncomingRootCollarSource x d s₀ :=
  ((incomingRootSphereDiffeomorph n hn s₀).symm (incomingRootImageSphere x d n hn s₀ y),
    (incomingAttachmentCapInverse x d (incomingRootImageToAttachment x d n hn s₀ y)).2)

theorem incomingRootCollarInverse_smooth :
    ContMDiff (𝓡 4) IncomingRootCollarModel ∞ (incomingRootCollarInverse x d n hn s₀) :=
  ((incomingRootSphereDiffeomorph n hn s₀).symm.contMDiff.comp
    (incomingRootImageSphere_smooth x d n hn s₀)).prodMk
      (((incomingAttachmentCapInverse_smooth x d).comp
        (incomingRootImageToAttachment_smooth x d n hn s₀)).snd)

theorem incomingRootCollarInverse_point (q : IncomingRootCollarSource x d s₀) :
    incomingRootCollarInverse x d n hn s₀ (incomingRootCollarIntoImage x d n hn s₀ q) = q := by
  have hs : incomingRootImageSphere x d n hn s₀ (incomingRootCollarIntoImage x d n hn s₀ q) =
      incomingRootSphereDiffeomorph n hn s₀ q.1 := by
    apply Subtype.ext
    exact congrArg Prod.fst (incomingRootImage_attachment_inverse x d n hn s₀ q)
  apply Prod.ext
  · change (incomingRootSphereDiffeomorph n hn s₀).symm
      (incomingRootImageSphere x d n hn s₀ (incomingRootCollarIntoImage x d n hn s₀ q)) = q.1
    rw [hs, Diffeomorph.symm_apply_apply]
  · change (incomingAttachmentCapInverse x d
      (incomingRootImageToAttachment x d n hn s₀ (incomingRootCollarIntoImage x d n hn s₀ q))).2 = q.2
    exact congrArg (Prod.snd : UnitS3 × capAttachmentTimeOpen x d → capAttachmentTimeOpen x d)
      (incomingRootImage_attachment_inverse x d n hn s₀ q)

def incomingRootCollarDiffeomorph :
    Diffeomorph IncomingRootCollarModel (𝓡 4)
      (IncomingRootCollarSource x d s₀) (incomingRootCollarImage x d n hn s₀) ∞ where
  toEquiv :=
    { toFun := incomingRootCollarIntoImage x d n hn s₀
      invFun := incomingRootCollarInverse x d n hn s₀
      left_inv := incomingRootCollarInverse_point x d n hn s₀
      right_inv := by
        rintro ⟨y, q, rfl⟩
        change incomingRootCollarIntoImage x d n hn s₀
          (incomingRootCollarInverse x d n hn s₀ (incomingRootCollarIntoImage x d n hn s₀ q)) = _
        rw [incomingRootCollarInverse_point]
        rfl }
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (incomingRootCollarImage x d n hn s₀) _).mp
    (incomingRootCollarPoint_smooth x d n hn s₀)
  contMDiff_invFun := incomingRootCollarInverse_smooth x d n hn s₀

theorem incomingRootCollarPoint_value (q : IncomingRootCollarSource x d s₀) :
    (incomingRootCollarPoint x d n hn s₀ q).val =
      (1 - q.2.val / (2 * capAttachmentWidth x d)) •
        incomingRootSphereVector n hn s₀ q.1.val.1 (Complex.orthonormalBasisOneI.repr.symm q.1.val.2) := by
  calc
    _ = (1 - q.2.val / (2 * capAttachmentWidth x d)) •
        ((incomingRootSphereDiffeomorph n hn s₀ q.1).val : E4) :=
      incomingCapPoint_value (capAttachmentWidth x d) (capAttachmentWidth_pos x d)
        (incomingRootCollarSphereTime x d n hn s₀ q)
    _ = _ := by rw [incomingRootSphereDiffeomorph_value]

theorem incomingRootCollarPoint_projection (q : IncomingRootCollarSource x d s₀) :
    incomingNativeCover n (incomingRootCollarPoint x d n hn s₀ q).val =
      (incomingAttachmentCapPoint x d
        (tubeMap unknotRepresentative (q.1.val.1,
          Complex.orthonormalBasisOneI.repr
            (nativeComplexCover n (Complex.orthonormalBasisOneI.repr.symm q.1.val.2))), q.2)).val := by
  have hρ : 0 < 1 - q.2.val / (2 * capAttachmentWidth x d) :=
    lt_trans (by norm_num)
      (incomingRadiusClock (capAttachmentWidth x d) (capAttachmentWidth_pos x d) q.2).property.1
  rw [incomingRootCollarPoint_value, incomingNativeCover_nonneg_smul n _ hρ.le,
    incomingRootSphereVector_cover n hn s₀ _ q.1.property.2,
    incomingAttachmentCapPoint, incomingCapPoint_value]
  rfl

#print axioms incomingRootCollarDiffeomorph
#print axioms incomingRootCollarPoint_projection

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootCollar001
end
