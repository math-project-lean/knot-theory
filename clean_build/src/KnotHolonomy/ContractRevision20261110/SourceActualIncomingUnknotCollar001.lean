import KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
import KnotHolonomy.Dots.Development.ImmersedCobordism.RadialBandHomeomorphism

/-! The genuine standard incoming unknot cap uses the unit four-ball with
the plane v2=v3=0. Its inward collar is the literal positive radial map
(p,t) ↦ (1-t/(2b)) p. The actual fixed unknot is preserved, including its
axis, and the map embeds openly with its explicit inverse. A SOURCE Seifert
cap is not substituted for the incoming unknot cap. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates

def incomingTimeOpen (b : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (0 : ℝ) b,isOpen_Ioo⟩

def incomingCapBall : TopologicalSpace.Opens E4 := ⟨ball (0 : E4) 1,isOpen_ball⟩

def incomingAnnulus : TopologicalSpace.Opens E4 :=
  ⟨radialBand (0 : E4) (Ioo (1/2 : ℝ) 1),
    isOpen_Ioo.preimage (continuous_id.dist continuous_const)⟩

def incomingRadiusClock (b : ℝ) (hb : 0<b) : incomingTimeOpen b ≃ₜ Ioo (1/2 : ℝ) 1 where
  toFun t := ⟨1-t.val/(2*b),by
    have h2 : 0<2*b := by linarith
    have ht : t.val/(2*b)<(1/2 : ℝ) := (div_lt_iff₀ h2).mpr (by
      have h := t.property.2; nlinarith)
    have hp := div_pos t.property.1 h2
    change (1/2 : ℝ)<1-t.val/(2*b) ∧ 1-t.val/(2*b)<1
    constructor <;> linarith⟩
  invFun r := ⟨2*b*(1-r.val),by
    change 0<2*b*(1-r.val) ∧ 2*b*(1-r.val)<b
    constructor <;> nlinarith [r.property.1,r.property.2]⟩
  left_inv t := by
    apply Subtype.ext
    change 2*b*(1-(1-t.val/(2*b)))=t.val
    field_simp
    <;> ring
  right_inv r := by
    apply Subtype.ext
    change 1-(2*b*(1-r.val))/(2*b)=r.val
    field_simp
    <;> ring
  continuous_toFun := (continuous_const.sub (continuous_subtype_val.div_const _)).subtype_mk _
  continuous_invFun := (continuous_const.mul (continuous_const.sub continuous_subtype_val)).subtype_mk _

def incomingCollarHomeomorph (b : ℝ) (hb : 0<b) :
    (UnitS3 × incomingTimeOpen b) ≃ₜ incomingAnnulus :=
  ((Homeomorph.refl UnitS3).prodCongr (incomingRadiusClock b hb)).trans
    (radialBandHomeomorph (0 : E4) (Ioo (1/2 : ℝ) 1) (by intro r hr; linarith [hr.1]))

theorem incomingCollarHomeomorph_value (b : ℝ) (hb : 0<b)
    (p : UnitS3 × incomingTimeOpen b) :
    (incomingCollarHomeomorph b hb p).val=(1-p.2.val/(2*b)) • p.1.val := by
  change (0 : E4)+(1-p.2.val/(2*b)) • p.1.val=_
  exact zero_add _

def incomingCapPoint (b : ℝ) (hb : 0<b) (p : UnitS3 × incomingTimeOpen b) : incomingCapBall :=
  ⟨(incomingCollarHomeomorph b hb p).val,by
    change (incomingCollarHomeomorph b hb p).val ∈ ball (0 : E4) 1
    exact (incomingCollarHomeomorph b hb p).property.2⟩

theorem incomingCapPoint_value (b : ℝ) (hb : 0<b)
    (p : UnitS3 × incomingTimeOpen b) :
    (incomingCapPoint b hb p).val=(1-p.2.val/(2*b)) • p.1.val :=
  incomingCollarHomeomorph_value b hb p

theorem incomingCapPoint_isOpenEmbedding (b : ℝ) (hb : 0<b) :
    IsOpenEmbedding (incomingCapPoint b hb) := by
  apply IsOpenEmbedding.of_comp (incomingCapPoint b hb)
    incomingCapBall.isOpen.isOpenEmbedding_subtypeVal
  exact incomingAnnulus.isOpen.isOpenEmbedding_subtypeVal.comp
    (incomingCollarHomeomorph b hb).isOpenEmbedding

def incomingCapDivisor : Set incomingCapBall := {p | p.val 2=0 ∧ p.val 3=0}

theorem incomingCapPoint_divisor_iff (b : ℝ) (hb : 0<b)
    (p : UnitS3 × incomingTimeOpen b) :
    incomingCapPoint b hb p ∈ incomingCapDivisor ↔ p.1 ∈ range unknotRepresentative := by
  have hr : 0<1-p.2.val/(2*b) :=
    lt_trans (by norm_num) (incomingRadiusClock b hb p.2).property.1
  rw [sphere_unknot_image_iff]
  change (incomingCapPoint b hb p).val 2=0 ∧ (incomingCapPoint b hb p).val 3=0 ↔ _
  rw [incomingCapPoint_value]
  simp only [PiLp.smul_apply,smul_eq_mul,mul_eq_zero,hr.ne',false_or]

#print axioms incomingCapPoint_isOpenEmbedding
#print axioms incomingCapPoint_divisor_iff
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
