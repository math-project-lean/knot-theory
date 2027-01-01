import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapComplement

/-!
The SAME incoming cap complement of the existing two-cap quotient maps
to the SAME original unknot complement by literal radial normalization.
Zero is excluded by the actual planar divisor, not by a new hypothesis.
The map is smooth and recovers the actual sphere coordinate on the entire
retained incoming attachment collar.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open Set Function Manifold Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingRadialProjection001

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapAttachment
open SourceUnknotNormalCoordinates
open SourceActualIncomingUnknotCollar001 SourceActualTwoCapComplement
open SourceActualIncomingAttachment001

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

theorem incomingComplement_value_ne_zero (q : incomingComplementOpen) :
    q.val.val ≠ (0 : E4) := by
  intro h
  apply q.property
  change q.val.val 2 = 0 ∧ q.val.val 3 = 0
  simp only [h, PiLp.zero_apply, and_self]

theorem incomingComplement_value_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (fun q : incomingComplementOpen => q.val.val) :=
  (contMDiff_subtype_val (U := incomingCapBall)).comp
    (contMDiff_subtype_val (U := incomingComplementOpen))

def incomingRadialSphere (q : incomingComplementOpen) : UnitS3 :=
  ⟨‖q.val.val‖⁻¹ • q.val.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀
        (norm_ne_zero_iff.mpr (incomingComplement_value_ne_zero q))]⟩

theorem incomingRadialSphere_not_divisor (q : incomingComplementOpen) :
    incomingRadialSphere q ∉ range unknotRepresentative := by
  intro h
  apply q.property
  have hz : ‖q.val.val‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (incomingComplement_value_ne_zero q))
  have hc := (sphere_unknot_image_iff (incomingRadialSphere q)).mp h
  change (‖q.val.val‖⁻¹ • q.val.val) 2 = 0 ∧
    (‖q.val.val‖⁻¹ • q.val.val) 3 = 0 at hc
  change q.val.val 2 = 0 ∧ q.val.val 3 = 0
  simpa only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hz, false_or] using hc

theorem incomingRadialSphere_smooth :
    ContMDiff (𝓡 4) (𝓡 3) ∞ incomingRadialSphere := by
  have h := contMDiff_normalize_of_ne_zero incomingComplement_value_smooth
    incomingComplement_value_ne_zero
  exact h.codRestrict_sphere (fun q => (incomingRadialSphere q).property)

def incomingRadialProjection :
    C(incomingComplementOpen, Complement unknotRepresentative) where
  toFun q := ⟨incomingRadialSphere q, incomingRadialSphere_not_divisor q⟩
  continuous_toFun := incomingRadialSphere_smooth.continuous.subtype_mk _

theorem incomingRadialProjection_value (q : incomingComplementOpen) :
    ((incomingRadialProjection q).val : E4) = ‖q.val.val‖⁻¹ • q.val.val := rfl

theorem incomingRadialProjection_smooth :
    ContMDiff (𝓡 4) (𝓡 3) ∞ incomingRadialProjection := by
  apply (ContMDiff.subtypeVal_comp_iff (complementOpen unknotRepresentative) _).mp
  exact incomingRadialSphere_smooth

def incomingComplementCollarPoint (b : ℝ) (hb : 0 < b)
    (p : Complement unknotRepresentative × incomingTimeOpen b) : incomingComplementOpen :=
  ⟨incomingCapPoint b hb (p.1.val, p.2),
    fun h => p.1.property ((incomingCapPoint_divisor_iff b hb (p.1.val, p.2)).mp h)⟩

theorem incomingComplementCollarPoint_value (b : ℝ) (hb : 0 < b)
    (p : Complement unknotRepresentative × incomingTimeOpen b) :
    (incomingComplementCollarPoint b hb p).val.val =
      (1 - p.2.val / (2*b)) • (p.1.val : E4) :=
  incomingCapPoint_value b hb (p.1.val, p.2)

theorem incomingRadialProjection_collar (b : ℝ) (hb : 0 < b)
    (p : Complement unknotRepresentative × incomingTimeOpen b) :
    incomingRadialProjection (incomingComplementCollarPoint b hb p) = p.1 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [incomingRadialProjection_value, incomingComplementCollarPoint_value]
  have hr : 0 < 1 - p.2.val / (2*b) :=
    lt_trans (by norm_num) (incomingRadiusClock b hb p.2).property.1
  rw [norm_smul, Real.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.mp p.1.val.property, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

/-- The retained global attachment uses exactly the same point and clock. -/
def incomingAttachmentComplementPoint (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : Complement unknotRepresentative × capAttachmentTimeOpen x d) : incomingComplementOpen :=
  incomingComplementCollarPoint (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p

theorem incomingAttachmentComplementPoint_readback
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : Complement unknotRepresentative × capAttachmentTimeOpen x d) :
    (incomingAttachmentComplementPoint x d p).val =
      incomingAttachmentCapPoint x d (p.1.val, p.2) := rfl

theorem incomingRadialProjection_attachment
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : Complement unknotRepresentative × capAttachmentTimeOpen x d) :
    incomingRadialProjection (incomingAttachmentComplementPoint x d p) = p.1 :=
  incomingRadialProjection_collar (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p

#print axioms incomingRadialProjection_smooth
#print axioms incomingRadialProjection_collar
#print axioms incomingRadialProjection_attachment

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingRadialProjection001
end
