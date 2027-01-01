import KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootMetricMatch001
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Operator.Banach

/-!
The genuine incoming metric windows lie in the SAME fixed open unit ball.
The full-axis windows use the independently proved root-collar inverse,
shrunk only to the original inner tube radius. Their union with the actual
off-axis collar covers the complete radial collar. The cutoff is a smooth
function of the actual squared Euclidean norm; it is exactly one on the
fixed outer collar and exactly zero on the inner ball.

No global root of the moving original frame is selected. No metric, gauge,
physical measure or SOURCE input is assumed in these geometric statements.
UNBUILT: exact same-source compilation and recursive owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricWindows001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalFrame
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SourceActualCapAttachment SourceActualCapAttachmentSmooth
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001
open SourceActualIncomingFrameRoot001 SourceActualIncomingRootBallParameter001
open SourceActualIncomingRootTube001 SourceActualIncomingRootCollar001
open SourceActualIncomingRootMetricMatch001
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

local instance : Fact (Module.finrank ℝ V4 = 3 + 1) :=
  ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩

theorem incomingOffAxis_dense : Dense {p : incomingCapBall | p ∉ incomingCapDivisor} := by
  have hs : Surjective incomingNormalCoordinate := fun w =>
    ⟨incomingNormalEmbedding w, incomingNormalCoordinate_embedding w⟩
  have h : Dense {v : V4 | incomingNormalCoordinate v ≠ 0} :=
    (dense_compl_singleton (0 : ℂ)).preimage (incomingNormalCoordinate.isOpenMap hs)
  have hball := h.preimage incomingCapBall.isOpen.isOpenMap_subtype_val
  convert hball using 1
  ext p
  exact not_congr (incomingNormalCoordinate_zero_iff p.val).symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem incomingAttachmentCapImage_norm_iff (y : incomingCapBall) :
    y ∈ incomingAttachmentCapImage x d ↔ (1 / 2 : ℝ) < ‖y.val‖ := by
  constructor
  · intro hy
    have h := (incomingAttachmentCapImageToAnnulus x d ⟨y, hy⟩).property.1
    simpa only [incomingAttachmentCapImageToAnnulus, dist_zero_right] using h
  · intro hy
    let a : incomingAnnulus := ⟨y.val, by
      change (1 / 2 : ℝ) < dist y.val 0 ∧ dist y.val 0 < 1
      exact ⟨by simpa only [dist_zero_right] using hy, y.property⟩⟩
    let q := (incomingCollarHomeomorph (capAttachmentWidth x d)
      (capAttachmentWidth_pos x d)).symm a
    refine ⟨q, ?_⟩
    apply Subtype.ext
    exact congrArg (fun z : incomingAnnulus => z.val) ((incomingCollarHomeomorph (capAttachmentWidth x d)
      (capAttachmentWidth_pos x d)).apply_symm_apply a)

def incomingRootMetricInnerOpen (n : ℕ) (hn : 0 < n) (s₀ : Circle) :
    TopologicalSpace.Opens (incomingRootCollarImage x d n hn s₀) where
  carrier := {y | ‖((incomingRootCollarDiffeomorph x d n hn s₀).symm y).1.val.2‖ <
    innerRadius unknotRepresentative}
  is_open' := isOpen_lt
    ((continuous_snd.comp continuous_subtype_val).comp
      (continuous_fst.comp (incomingRootCollarDiffeomorph x d n hn s₀).symm.continuous)).norm
    continuous_const

def incomingRootMetricFullOpen (n : ℕ) (hn : 0 < n) (s₀ : Circle) :
    TopologicalSpace.Opens incomingCapBall :=
  ⟨Subtype.val '' (incomingRootMetricInnerOpen x d n hn s₀),
    (incomingRootCollarImage x d n hn s₀).isOpen.isOpenMap_subtype_val _
      (incomingRootMetricInnerOpen x d n hn s₀).isOpen⟩

theorem incomingRootMetricFullOpen_iff (n : ℕ) (hn : 0 < n) (s₀ : Circle)
    (y : incomingCapBall) :
    y ∈ incomingRootMetricFullOpen x d n hn s₀ ↔
      ∃ hy : y ∈ incomingRootCollarImage x d n hn s₀,
        ‖((incomingRootCollarDiffeomorph x d n hn s₀).symm ⟨y, hy⟩).1.val.2‖ <
          innerRadius unknotRepresentative := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.property, hq⟩
  · rintro ⟨hy, hnorm⟩
    exact ⟨⟨y, hy⟩, hnorm, rfl⟩

theorem incomingRootMetricFullOpen_subset (n : ℕ) (hn : 0 < n) (s₀ : Circle) :
    incomingRootMetricFullOpen x d n hn s₀ ≤ incomingRootCollarImage x d n hn s₀ := by
  rintro y ⟨q, hq, rfl⟩
  exact q.property

theorem incomingRootMetricFullOpen_subset_collar (n : ℕ) (hn : 0 < n) (s₀ : Circle) :
    incomingRootMetricFullOpen x d n hn s₀ ≤ incomingAttachmentCapImage x d := by
  intro y hy
  exact (incomingRootImageToAttachment x d n hn s₀
    ⟨y, incomingRootMetricFullOpen_subset x d n hn s₀ hy⟩).property

def incomingMetricAxisParameter (s₀ : Circle) (t : capAttachmentTimeOpen x d) :
    IncomingRootCollarSource x d s₀ :=
  (⟨(s₀, 0), by
    change ‖(0 : E2)‖ < tubeRadius unknotRepresentative ∧ s₀ ∈ incomingCircleRootDomain s₀
    exact ⟨by simpa only [norm_zero] using tubeRadius_pos unknotRepresentative,
      incomingCircleRootDomain_center s₀⟩⟩, t)

theorem incomingMetricAxisParameter_mem (n : ℕ) (hn : 0 < n)
    (s₀ : Circle) (t : capAttachmentTimeOpen x d) :
    incomingRootCollarPoint x d n hn s₀ (incomingMetricAxisParameter x d s₀ t) ∈
      incomingRootMetricFullOpen x d n hn s₀ := by
  apply (incomingRootMetricFullOpen_iff x d n hn s₀ _).mpr
  let q := incomingMetricAxisParameter x d s₀ t
  refine ⟨⟨q, rfl⟩, ?_⟩
  change ‖((incomingRootCollarDiffeomorph x d n hn s₀).symm
    (incomingRootCollarDiffeomorph x d n hn s₀ q)).1.val.2‖ < _
  rw [Diffeomorph.symm_apply_apply]
  simpa only [q, incomingMetricAxisParameter, norm_zero] using innerRadius_pos unknotRepresentative

theorem incomingRootMetricFullOpen_axis_cover (n : ℕ) (hn : 0 < n)
    (y : incomingCapBall) (hy : y ∈ incomingAttachmentCapImage x d)
    (haxis : y ∈ incomingCapDivisor) :
    ∃ s₀ : Circle, y ∈ incomingRootMetricFullOpen x d n hn s₀ := by
  obtain ⟨p, hp⟩ := hy
  have hpaxis : incomingCapPoint (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p ∈
      incomingCapDivisor := by
    change incomingAttachmentCapPoint x d p ∈ incomingCapDivisor
    rw [hp]
    exact haxis
  obtain ⟨s, hs⟩ := (incomingCapPoint_divisor_iff (capAttachmentWidth x d)
    (capAttachmentWidth_pos x d) p).mp hpaxis
  have he : incomingRootCollarPoint x d n hn s (incomingMetricAxisParameter x d s p.2) = y := by
    rw [←hp]
    apply Subtype.ext
    rw [incomingRootCollarPoint_value]
    change (1 - p.2.val / (2 * capAttachmentWidth x d)) •
      incomingRootSphereVector n hn s s (Complex.orthonormalBasisOneI.repr.symm 0) = _
    rw [map_zero, incomingRootSphereVector_axis, incomingAttachmentCapPoint, incomingCapPoint_value]
    rw [←hs]
    rfl
  exact ⟨s, he ▸ incomingMetricAxisParameter_mem x d n hn s p.2⟩

theorem incomingRootMetricFullOpen_offAxis (n : ℕ) (hn : 0 < n) (s₀ : Circle)
    (y : incomingCapBall) (hy : y ∈ incomingRootMetricFullOpen x d n hn s₀)
    (haxis : y ∉ incomingCapDivisor) :
    ∃ hyroot : y ∈ incomingRootCollarImage x d n hn s₀,
      ((incomingRootCollarDiffeomorph x d n hn s₀).symm ⟨y, hyroot⟩).1.val ∈
        incomingRootMetricPuncturedTube s₀ := by
  obtain ⟨hyroot, hinner⟩ := (incomingRootMetricFullOpen_iff x d n hn s₀ y).mp hy
  let q := (incomingRootCollarDiffeomorph x d n hn s₀).symm ⟨y, hyroot⟩
  have he : incomingRootCollarPoint x d n hn s₀ q = y :=
    congrArg Subtype.val ((incomingRootCollarDiffeomorph x d n hn s₀).apply_symm_apply ⟨y, hyroot⟩)
  have hnormal : q.1.val.2 ≠ 0 := by
    intro hz
    apply haxis
    apply (incomingNormalCoordinate_zero_iff y.val).mp
    rw [←he, incomingRootCollarPoint_value, hz, map_zero, incomingRootSphereVector_axis,
      map_smul, incomingNormalCoordinate_position, smul_zero]
  refine ⟨hyroot, q.1.property, ?_, hinner⟩
  exact ⟨q.1.property.1, hnormal⟩

def incomingMetricInnerBall : TopologicalSpace.Opens incomingCapBall :=
  ⟨{y | ‖y.val‖ < (5 / 8 : ℝ)}, isOpen_lt continuous_subtype_val.norm continuous_const⟩

def incomingMetricOuterCollar : TopologicalSpace.Opens incomingCapBall :=
  ⟨{y | (3 / 4 : ℝ) < ‖y.val‖}, isOpen_lt continuous_const continuous_subtype_val.norm⟩

def incomingMetricCutoff (y : incomingCapBall) : ℝ :=
  Real.smoothTransition ((64 * ⟪y.val, y.val⟫_ℝ - 25) / 11)

theorem incomingMetricCutoff_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ incomingMetricCutoff := by
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun y : incomingCapBall => ⟪y.val, y.val⟫_ℝ) :=
    (contDiff_inner (𝕜 := ℝ) (E := V4)).comp_contMDiff
      (contMDiff_subtype_val.prodMk_space contMDiff_subtype_val)
  exact Real.smoothTransition.contDiff.contMDiff.comp
    (((contMDiff_const.mul hi).sub contMDiff_const).div_const 11)

theorem incomingMetricCutoff_nonneg (y : incomingCapBall) : 0 ≤ incomingMetricCutoff y :=
  Real.smoothTransition.nonneg _

theorem incomingMetricCutoff_le_one (y : incomingCapBall) : incomingMetricCutoff y ≤ 1 :=
  Real.smoothTransition.le_one _

theorem incomingMetricCutoff_zero (y : incomingCapBall) (hy : ‖y.val‖ ≤ (5 / 8 : ℝ)) :
    incomingMetricCutoff y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [real_inner_self_eq_norm_sq]
  have hh : 64 * ‖y.val‖ ^ 2 ≤ 25 := by nlinarith [norm_nonneg y.val]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by norm_num)

theorem incomingMetricCutoff_one (y : incomingCapBall) (hy : (3 / 4 : ℝ) ≤ ‖y.val‖) :
    incomingMetricCutoff y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [real_inner_self_eq_norm_sq]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 11)).mpr
  nlinarith [norm_nonneg y.val]

theorem incomingMetricOuterCollar_subset :
    incomingMetricOuterCollar ≤ incomingAttachmentCapImage x d := by
  intro y hy
  apply (incomingAttachmentCapImage_norm_iff x d y).mpr
  change (3 / 4 : ℝ) < ‖y.val‖ at hy
  linarith

def incomingMetricUniformWidth : ℝ := capAttachmentWidth x d / 4

theorem incomingMetricUniformWidth_pos : 0 < incomingMetricUniformWidth x d :=
  div_pos (capAttachmentWidth_pos x d) (by norm_num)

theorem incomingAttachment_smallTime_mem_outer
    (p : UnitS3 × capAttachmentTimeOpen x d)
    (hp : p.2.val < incomingMetricUniformWidth x d) :
    incomingAttachmentCapPoint x d p ∈ incomingMetricOuterCollar := by
  change (3 / 4 : ℝ) < ‖(incomingAttachmentCapPoint x d p).val‖
  rw [incomingAttachmentCapPoint, incomingCapPoint_value, norm_smul,
    mem_sphere_zero_iff_norm.mp p.1.property, mul_one, Real.norm_eq_abs]
  have hr := (incomingRadiusClock (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p.2).property.1
  change (1 / 2 : ℝ) < 1 - p.2.val / (2 * capAttachmentWidth x d) at hr
  rw [abs_of_pos (lt_trans (by norm_num) hr)]
  have h2 : 0 < 2 * capAttachmentWidth x d := by linarith [capAttachmentWidth_pos x d]
  have hq : p.2.val / (2 * capAttachmentWidth x d) < (1 / 8 : ℝ) :=
    (div_lt_iff₀ h2).mpr (by change p.2.val < capAttachmentWidth x d / 4 at hp; nlinarith)
  linarith

#print axioms incomingOffAxis_dense
#print axioms incomingRootMetricFullOpen_axis_cover
#print axioms incomingRootMetricFullOpen_offAxis
#print axioms incomingMetricCutoff_smooth
#print axioms incomingAttachment_smallTime_mem_outer

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricWindows001
