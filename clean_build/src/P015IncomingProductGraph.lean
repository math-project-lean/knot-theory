import Incoming800LiftEmbeddingV2
import Incoming773NativeDeck

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001
open SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

/-- The original native upstairs sphere, before the branched physical projection. -/
abbrev IncomingNativeProduct := UnitS3 × capAttachmentTimeOpen x d

/-- The original inward cap-radius clock, retaining the attachment parameter. -/
def incomingProductRadius (s : capAttachmentTimeOpen x d) : ℝ :=
  1 - s.val / (2 * capAttachmentWidth x d)

theorem incomingProductRadius_bounds (s : capAttachmentTimeOpen x d) :
    (1/2 : ℝ) < incomingProductRadius x d s ∧ incomingProductRadius x d s < 1 :=
  (incomingRadiusClock (capAttachmentWidth x d) (capAttachmentWidth_pos x d) s).property

theorem incomingProductRadius_pos (s : capAttachmentTimeOpen x d) :
    0 < incomingProductRadius x d s :=
  lt_trans (by norm_num) (incomingProductRadius_bounds x d s).1

theorem incomingProductCap_value (p : IncomingNativeProduct x d) :
    (incomingAttachmentCapPoint x d p).val = incomingProductRadius x d p.2 • p.1.val :=
  incomingCapPoint_value (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p

private theorem originalNormalCoordinate_readout (v : E4) :
    incomingNormalCoordinate v =
      Complex.orthonormalBasisOneI.repr.symm (unknotNormalReadout v) := rfl

/-- Native projection commutes with the exact original positive radial clock. -/
theorem incomingProductCap_projection (p : IncomingNativeProduct x d) :
    incomingNativeCover n (incomingAttachmentCapPoint x d p).val =
      (incomingAttachmentCapPoint x d (incomingNativeSphereMap n p.1,p.2)).val := by
  rw [incomingProductCap_value,incomingProductCap_value,
    incomingNativeCover_nonneg_smul n _ (incomingProductRadius_pos x d p.2).le]
  rfl

/-- The full original radial graph; no axis point or native sheet is removed. -/
def incomingProductToSeam (p : IncomingNativeProduct x d) : IncomingNativeFilledSeam x d n :=
  ⟨((incomingNativeSphereMap n p.1,p.2),
      unknotNormalReadout (incomingAttachmentCapPoint x d p).val),by
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    have h := congrArg incomingNormalCoordinate (incomingProductCap_projection x d n p)
    rw [incomingNativeCover_normal] at h
    change Complex.orthonormalBasisOneI.repr.symm
      (coverMap n (Complex.orthonormalBasisOneI.repr
        (Complex.orthonormalBasisOneI.repr.symm
          (unknotNormalReadout (incomingAttachmentCapPoint x d p).val)))) = _ at h
    rw [LinearIsometryEquiv.apply_symm_apply,originalNormalCoordinate_readout] at h
    exact h⟩

theorem incomingProductToSeam_base (p : IncomingNativeProduct x d) :
    (incomingProductToSeam x d n p).val.1 = (incomingNativeSphereMap n p.1,p.2) := rfl

theorem incomingProductToSeam_normal (p : IncomingNativeProduct x d) :
    (incomingProductToSeam x d n p).val.2 =
      incomingProductRadius x d p.2 • unknotNormalReadout p.1.val := by
  change unknotNormalReadout (incomingAttachmentCapPoint x d p).val = _
  rw [incomingProductCap_value,map_smul]

theorem incomingProductToSeam_lift (p : IncomingNativeProduct x d) :
    incoming773LiftPoint x d n (incomingProductToSeam x d n p) =
      incomingAttachmentCapPoint x d p := by
  apply Subtype.ext
  have h := congrArg incomingPlaneProjection (incomingProductCap_projection x d n p)
  rw [incomingNativeCover_plane] at h
  change incomingPlaneProjection
      (incomingAttachmentCapPoint x d (incomingNativeSphereMap n p.1,p.2)).val +
    incomingNormalEmbedding (normalComplexCLM
      (unknotNormalReadout (incomingAttachmentCapPoint x d p).val)) = _
  rw [←h]
  exact incomingPlane_normal_split _

theorem incomingSeamLift_norm (z : IncomingNativeFilledSeam x d n) :
    ‖(incoming773LiftPoint x d n z).val‖ = incomingProductRadius x d z.val.1.2 := by
  rw [← incomingNativeCover_norm n (incoming773LiftPoint x d n z).val]
  have h := congrArg Subtype.val (incoming773LiftPoint_projection x d n z)
  change incomingNativeCover n (incoming773LiftPoint x d n z).val =
    (incomingAttachmentCapPoint x d z.val.1).val at h
  rw [h,incomingProductCap_value,norm_smul,
    Real.norm_of_nonneg (incomingProductRadius_pos x d z.val.1.2).le,
    mem_sphere_zero_iff_norm.mp z.val.1.1.property,mul_one]

/-- The same original native lift, divided by the positive original radius. -/
def incomingSeamNativeBoundary (z : IncomingNativeFilledSeam x d n) : UnitS3 :=
  ⟨(incomingProductRadius x d z.val.1.2)⁻¹ • (incoming773LiftPoint x d n z).val,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (incomingProductRadius_pos x d z.val.1.2).le),
      incomingSeamLift_norm,inv_mul_cancel₀ (incomingProductRadius_pos x d z.val.1.2).ne']⟩

def incomingSeamToProduct (z : IncomingNativeFilledSeam x d n) : IncomingNativeProduct x d :=
  (incomingSeamNativeBoundary x d n z,z.val.1.2)

theorem incomingSeamToProduct_clock (z : IncomingNativeFilledSeam x d n) :
    (incomingSeamToProduct x d n z).2 = z.val.1.2 := rfl

theorem incomingSeamToProduct_cap (z : IncomingNativeFilledSeam x d n) :
    incomingAttachmentCapPoint x d (incomingSeamToProduct x d n z) =
      incoming773LiftPoint x d n z := by
  apply Subtype.ext
  rw [incomingProductCap_value]
  change incomingProductRadius x d z.val.1.2 •
    ((incomingProductRadius x d z.val.1.2)⁻¹ • (incoming773LiftPoint x d n z).val) = _
  rw [smul_smul,mul_inv_cancel₀ (incomingProductRadius_pos x d z.val.1.2).ne',one_smul]

theorem incomingProductToSeam_rightInv (z : IncomingNativeFilledSeam x d n) :
    incomingProductToSeam x d n (incomingSeamToProduct x d n z) = z := by
  apply incoming773LiftPoint_injective x d n
  rw [incomingProductToSeam_lift,incomingSeamToProduct_cap]

theorem incomingProductToSeam_leftInv (p : IncomingNativeProduct x d) :
    incomingSeamToProduct x d n (incomingProductToSeam x d n p) = p := by
  apply (incomingAttachmentCapPoint_isOpenEmbedding x d).injective
  rw [incomingSeamToProduct_cap,incomingProductToSeam_lift]

theorem incomingProductToSeam_continuous : Continuous (incomingProductToSeam x d n) := by
  apply (incoming800LiftPoint_openEmbedding x d n).isEmbedding.isInducing.continuous_iff.mpr
  have h : incoming773LiftPoint x d n ∘ incomingProductToSeam x d n =
      incomingAttachmentCapPoint x d := funext (incomingProductToSeam_lift x d n)
  rw [h]
  exact (incomingAttachmentCapPoint_smooth x d).continuous

theorem incomingSeamToProduct_continuous : Continuous (incomingSeamToProduct x d n) := by
  apply (incomingAttachmentCapPoint_isOpenEmbedding x d).isEmbedding.isInducing.continuous_iff.mpr
  have h : incomingAttachmentCapPoint x d ∘ incomingSeamToProduct x d n =
      incoming773LiftPoint x d n := funext (incomingSeamToProduct_cap x d n)
  rw [h]
  exact incoming787LiftPoint_continuous x d n

/-- Explicit full-axis homeomorphism with the original filled seam. -/
def incomingNativeProductHomeomorph : IncomingNativeProduct x d ≃ₜ IncomingNativeFilledSeam x d n where
  toFun := incomingProductToSeam x d n
  invFun := incomingSeamToProduct x d n
  left_inv := incomingProductToSeam_leftInv x d n
  right_inv := incomingProductToSeam_rightInv x d n
  continuous_toFun := incomingProductToSeam_continuous x d n
  continuous_invFun := incomingSeamToProduct_continuous x d n

#print axioms incomingNativeProductHomeomorph
#print axioms incomingProductToSeam_lift

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
