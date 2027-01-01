import P015IncomingProductGraph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001
open GG01

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem incomingAnnulus_norm_bounds (v : incomingAnnulus) :
    (1/2 : ℝ) < ‖v.val‖ ∧ ‖v.val‖ < 1 := by
  have h : dist v.val (0 : E4) ∈ Ioo (1/2 : ℝ) 1 := v.property
  simpa only [mem_Ioo,dist_zero_right] using h

theorem incomingAnnulus_ne_zero (v : incomingAnnulus) : v.val ≠ 0 := by
  exact norm_pos_iff.mp (lt_trans (by norm_num) (incomingAnnulus_norm_bounds v).1)

/-- The full native radial inverse, defined on the original annulus including its axis. -/
def incomingAnnulusBoundary (v : incomingAnnulus) : UnitS3 :=
  ⟨‖v.val‖⁻¹ • v.val,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (incomingAnnulus_ne_zero v))]⟩

def incomingAnnulusTime (v : incomingAnnulus) : capAttachmentTimeOpen x d :=
  ⟨2 * capAttachmentWidth x d * (1-‖v.val‖),by
    change 0 < 2 * capAttachmentWidth x d * (1-‖v.val‖) ∧
      2 * capAttachmentWidth x d * (1-‖v.val‖) < capAttachmentWidth x d
    have hb := capAttachmentWidth_pos x d
    have hv := incomingAnnulus_norm_bounds v
    constructor <;> nlinarith⟩

def incomingAnnulusToProduct (v : incomingAnnulus) : IncomingNativeProduct x d :=
  (incomingAnnulusBoundary v,incomingAnnulusTime x d v)

theorem incomingAnnulusToProduct_radius (v : incomingAnnulus) :
    incomingProductRadius x d (incomingAnnulusToProduct x d v).2 = ‖v.val‖ := by
  change 1 - (2 * capAttachmentWidth x d * (1-‖v.val‖)) /
    (2 * capAttachmentWidth x d) = ‖v.val‖
  field_simp [(capAttachmentWidth_pos x d).ne']
  <;> ring

theorem incomingAnnulusToProduct_cap (v : incomingAnnulus) :
    (incomingAttachmentCapPoint x d (incomingAnnulusToProduct x d v)).val = v.val := by
  rw [incomingProductCap_value,incomingAnnulusToProduct_radius]
  change ‖v.val‖ • (‖v.val‖⁻¹ • v.val) = v.val
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (incomingAnnulus_ne_zero v)),one_smul]

theorem incomingAnnulusToProduct_eq_original_inverse :
    incomingAnnulusToProduct x d =
      (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm := by
  funext v
  apply (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  exact incomingAnnulusToProduct_cap x d v

theorem incomingAnnulusNorm_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun v : incomingAnnulus => ‖v.val‖) := by
  intro v
  exact (contDiffAt_norm ℝ (incomingAnnulus_ne_zero v)).comp_contMDiffAt
    (contMDiff_subtype_val (U := incomingAnnulus) v)

theorem incomingAnnulusBoundary_smooth :
    ContMDiff (𝓡 4) (𝓡 3) ∞ incomingAnnulusBoundary := by
  have hi := incomingAnnulusNorm_smooth.inv₀
    (fun v => norm_ne_zero_iff.mpr (incomingAnnulus_ne_zero v))
  have hv := hi.smul (contMDiff_subtype_val (U := incomingAnnulus))
  exact hv.codRestrict_sphere (fun v => (incomingAnnulusBoundary v).property)

theorem incomingAnnulusTime_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (incomingAnnulusTime x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
  exact contMDiff_const.mul (contMDiff_const.sub incomingAnnulusNorm_smooth)

theorem incomingAnnulusToProduct_smooth :
    ContMDiff (𝓡 4) SphereTimeModel ∞ (incomingAnnulusToProduct x d) :=
  incomingAnnulusBoundary_smooth.prodMk (incomingAnnulusTime_smooth x d)

/-- The original radial homeomorphism has a smooth inverse on all native annulus points. -/
theorem incomingOriginalCollar_inverse_smooth :
    ContMDiff (𝓡 4) SphereTimeModel ∞
      (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)).symm := by
  rw [←incomingAnnulusToProduct_eq_original_inverse]
  exact incomingAnnulusToProduct_smooth x d

theorem incomingOriginalCollar_forward_smooth :
    ContMDiff SphereTimeModel (𝓡 4) ∞
      (incomingCollarHomeomorph (capAttachmentWidth x d) (capAttachmentWidth_pos x d)) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingAnnulus _).mp
  exact (contMDiff_subtype_val (U := incomingCapBall)).comp (incomingAttachmentCapPoint_smooth x d)

#print axioms incomingAnnulusToProduct_smooth
#print axioms incomingOriginalCollar_inverse_smooth
#print axioms incomingOriginalCollar_forward_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
