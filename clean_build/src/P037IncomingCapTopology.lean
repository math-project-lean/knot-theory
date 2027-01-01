import P037IncomingCapGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
open P037IncomingAuxiliary
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingBallNative001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def tailRadius (p : ActualIncomingTail x d) : ℝ :=
  1 + p.2.val / (2 * capAttachmentWidth x d)

theorem tailRadius_half_lt (p : ActualIncomingTail x d) :
    (1/2 : ℝ) < tailRadius x d p := by
  have hw := capAttachmentWidth_pos x d
  have hp := p.2.property
  change -capAttachmentWidth x d < p.2.val at hp
  unfold tailRadius
  have hdiv : -(1/2 : ℝ) < p.2.val / (2 * capAttachmentWidth x d) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * capAttachmentWidth x d)).mpr
    linarith
  linarith

theorem tailRadius_pos (p : ActualIncomingTail x d) : 0 < tailRadius x d p :=
  lt_trans (by norm_num) (tailRadius_half_lt x d p)

def tailRadial (p : ActualIncomingTail x d) : E4 :=
  tailRadius x d p • p.1.val

theorem tailRadial_norm (p : ActualIncomingTail x d) :
    ‖tailRadial x d p‖ = tailRadius x d p := by
  rw [tailRadial, norm_smul, Real.norm_of_nonneg (tailRadius_pos x d p).le,
    mem_sphere_zero_iff_norm.mp p.1.property, mul_one]

theorem tailRadial_continuous : Continuous (tailRadial x d) := by
  exact (continuous_const.add
    ((continuous_subtype_val.comp continuous_snd).div_const _)).smul
      (continuous_subtype_val.comp continuous_fst)

theorem original_seam_radial (p : IncomingNativeProduct x d) :
    (incomingAttachmentCapPoint x d p).val = tailRadial x d (productLeg x d p) := by
  rw [incomingProductCap_value]
  unfold tailRadial tailRadius productLeg incomingProductRadius
  congr 1
  ring

theorem cap_tail_radial_exact (a : incomingCapBall) (b : ActualIncomingTail x d) :
    capPoint x d a = tailPoint x d b ↔ a.val = tailRadial x d b := by
  constructor
  · intro h
    obtain ⟨p, rfl, rfl⟩ := (cap_tail_exact x d a b).mp h
    exact original_seam_radial x d p
  · intro h
    have hrad : tailRadius x d b < 1 := by
      have ha := a.property
      change dist a.val (0 : E4) < 1 at ha
      rw [dist_zero_right, h, tailRadial_norm] at ha
      exact ha
    have hb : b.2.val < 0 := by
      have hw := capAttachmentWidth_pos x d
      have hh : b.2.val / (2 * capAttachmentWidth x d) < 0 := by
        unfold tailRadius at hrad
        linarith
      have hh' := (div_lt_iff₀ (by positivity : 0 < 2 * capAttachmentWidth x d)).mp hh
      simpa using hh'
    have hm : b ∈ range (productLeg x d) := by
      rw [productLeg_range]; exact hb
    obtain ⟨p, rfl⟩ := hm
    apply (cap_tail_exact x d a (productLeg x d p)).mpr
    refine ⟨p, ?_, rfl⟩
    apply Subtype.ext
    exact (original_seam_radial x d p).trans h.symm

theorem original_crossGraph_closed : IsClosed (crossGraph (incomingOverlap x d)) := by
  have heq : crossGraph (incomingOverlap x d) =
      {p : incomingCapBall × ActualIncomingTail x d | p.1.val = tailRadial x d p.2} := by
    ext p
    exact (left_right_eq_iff (incomingOverlap x d) p.1 p.2).symm.trans
      (cap_tail_radial_exact x d p.1 p.2)
  rw [heq]
  exact isClosed_eq (continuous_subtype_val.comp continuous_fst)
    ((tailRadial_continuous x d).comp continuous_snd)

instance actualIncoming_t2Space : T2Space (ActualIncomingNativeCap x d) :=
  gluedCollar_t2Space_of_closedCrossGraph (incomingOverlap x d)
    (original_crossGraph_closed x d)

instance actualIncoming_secondCountable : SecondCountableTopology (ActualIncomingNativeCap x d) :=
  gluedCollar_secondCountable (incomingOverlap x d)

def radialCoordinates : ActualIncomingNativeCap x d → E4 :=
  Quotient.lift (Sum.elim Subtype.val (tailRadial x d)) (by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · change a = b at hab
      exact congrArg Subtype.val hab
    · exact (cap_tail_radial_exact x d a b).mp
        ((left_right_eq_iff (incomingOverlap x d) a b).mpr hab)
    · exact ((cap_tail_radial_exact x d b a).mp
        ((left_right_eq_iff (incomingOverlap x d) b a).mpr hab)).symm
    · change a = b at hab
      exact congrArg (tailRadial x d) hab)

theorem radialCoordinates_cap (a : incomingCapBall) :
    radialCoordinates x d (capPoint x d a) = a.val := rfl

theorem radialCoordinates_tail (b : ActualIncomingTail x d) :
    radialCoordinates x d (tailPoint x d b) = tailRadial x d b := rfl

theorem radialCoordinates_continuous : Continuous (radialCoordinates x d) := by
  apply (collarQuotient_isQuotientMap (incomingOverlap x d)).continuous_iff.mpr
  exact Continuous.sumElim continuous_subtype_val (tailRadial_continuous x d)

theorem tailRadial_injective : Injective (tailRadial x d) := by
  intro a b h
  have hn := congrArg norm h
  rw [tailRadial_norm,tailRadial_norm] at hn
  have ht : a.2 = b.2 := by
    apply Subtype.ext
    have hw := capAttachmentWidth_pos x d
    have he : a.2.val / (2 * capAttachmentWidth x d) =
        b.2.val / (2 * capAttachmentWidth x d) := by
      unfold tailRadius at hn
      linarith
    exact (div_left_inj' (by positivity : (2 * capAttachmentWidth x d) ≠ 0)).mp he
  apply Prod.ext ?_ ht
  apply Subtype.ext
  change tailRadius x d a • a.1.val = tailRadius x d b • b.1.val at h
  rw [←hn] at h
  exact (smul_right_injective _ (tailRadius_pos x d a).ne') h

theorem radialCoordinates_injective : Injective (radialCoordinates x d) := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg (capPoint x d) (Subtype.ext hab)
  · exact (cap_tail_radial_exact x d a b).mpr hab
  · exact ((cap_tail_radial_exact x d b a).mpr hab.symm).symm
  · exact congrArg (tailPoint x d) (tailRadial_injective x d hab)

def radiusPoint (t : outwardTime x d) : Ioi (1/2 : ℝ) :=
  ⟨1 + t.val / (2 * capAttachmentWidth x d), by
    have hw := capAttachmentWidth_pos x d
    have ht := t.property
    change -capAttachmentWidth x d < t.val at ht
    have hdiv : -(1/2 : ℝ) < t.val / (2 * capAttachmentWidth x d) := by
      apply (lt_div_iff₀ (by positivity : 0 < 2 * capAttachmentWidth x d)).mpr
      linarith
    change (1/2 : ℝ) < _
    linarith⟩

def clockPoint (r : Ioi (1/2 : ℝ)) : outwardTime x d :=
  ⟨2 * capAttachmentWidth x d * (r.val - 1), by
    have hw := capAttachmentWidth_pos x d
    have hr := r.property
    change (1/2 : ℝ) < r.val at hr
    change -capAttachmentWidth x d < _
    nlinarith⟩

theorem clock_radius_point (t : outwardTime x d) :
    clockPoint x d (radiusPoint x d t) = t := by
  apply Subtype.ext
  dsimp [clockPoint,radiusPoint]
  field_simp [(capAttachmentWidth_pos x d).ne']
  <;> ring

theorem radius_clock_point (r : Ioi (1/2 : ℝ)) :
    radiusPoint x d (clockPoint x d r) = r := by
  apply Subtype.ext
  dsimp [clockPoint,radiusPoint]
  field_simp [(capAttachmentWidth_pos x d).ne']
  <;> ring

def tailRadiusClock : outwardTime x d ≃ₜ Ioi (1/2 : ℝ) where
  toFun := radiusPoint x d
  invFun := clockPoint x d
  left_inv := clock_radius_point x d
  right_inv := radius_clock_point x d
  continuous_toFun :=
    (continuous_const.add (continuous_subtype_val.div_const _)).subtype_mk _
  continuous_invFun :=
    (continuous_const.mul (continuous_subtype_val.sub continuous_const)).subtype_mk _

def outerRadialOpen : TopologicalSpace.Opens E4 :=
  ⟨radialBand 0 (Ioi (1/2 : ℝ)),
    isOpen_lt continuous_const (continuous_id.dist continuous_const)⟩

def tailRadialHomeomorph : ActualIncomingTail x d ≃ₜ outerRadialOpen :=
  ((Homeomorph.refl UnitS3).prodCongr (tailRadiusClock x d)).trans
    (radialBandHomeomorph (0 : E4) (Ioi (1/2 : ℝ))
      (fun _ h => lt_trans (by norm_num) h))

theorem tailRadialHomeomorph_value (b : ActualIncomingTail x d) :
    (tailRadialHomeomorph x d b).val = tailRadial x d b := by
  change 0 + (1 + b.2.val / (2 * capAttachmentWidth x d)) • b.1.val = _
  exact zero_add _

theorem tailRadial_open : IsOpenMap (tailRadial x d) := by
  have h : IsOpenMap (fun b : ActualIncomingTail x d => (tailRadialHomeomorph x d b).val) :=
    outerRadialOpen.isOpen.isOpenMap_subtype_val.comp
    (tailRadialHomeomorph x d).isOpenMap
  have he : (fun b : ActualIncomingTail x d => (tailRadialHomeomorph x d b).val) = tailRadial x d :=
    funext (tailRadialHomeomorph_value x d)
  exact he ▸ h

theorem radialCoordinates_surjective : Surjective (radialCoordinates x d) := by
  intro v
  by_cases hv : ‖v‖ < 1
  · refine ⟨capPoint x d ⟨v, ?_⟩, rfl⟩
    exact mem_ball_zero_iff.mpr hv
  · have hb : v ∈ outerRadialOpen := by
      change (1/2 : ℝ) < dist v (0 : E4)
      rw [dist_zero_right]
      exact lt_of_lt_of_le (by norm_num) (not_lt.mp hv)
    let q : outerRadialOpen := ⟨v,hb⟩
    refine ⟨tailPoint x d ((tailRadialHomeomorph x d).symm q), ?_⟩
    rw [radialCoordinates_tail, ←tailRadialHomeomorph_value]
    exact congrArg Subtype.val ((tailRadialHomeomorph x d).apply_symm_apply q)

theorem radialCoordinates_open : IsOpenMap (radialCoordinates x d) := by
  apply IsOpenMap.of_comp (collarQuotient_isQuotientMap (incomingOverlap x d)).continuous
    (collarQuotient_surjective (incomingOverlap x d))
  exact incomingCapBall.isOpen.isOpenMap_subtype_val.sumElim (tailRadial_open x d)

/-- A proved global topological coordinate, retaining the actual quotient.
The smooth atlas above still consists of all original ball and sphere-time charts. -/
def radialHomeomorph : ActualIncomingNativeCap x d ≃ₜ E4 :=
  (Equiv.ofBijective (radialCoordinates x d)
    ⟨radialCoordinates_injective x d,radialCoordinates_surjective x d⟩).toHomeomorphOfContinuousOpen (radialCoordinates_continuous x d) (radialCoordinates_open x d)

theorem radialHomeomorph_cap (a : incomingCapBall) :
    radialHomeomorph x d (capPoint x d a) = a.val := rfl

theorem radialHomeomorph_tail (b : ActualIncomingTail x d) :
    radialHomeomorph x d (tailPoint x d b) = tailRadial x d b := rfl

#print axioms actualIncoming_t2Space
#print axioms radialCoordinates
#print axioms radialCoordinates_injective
#print axioms radialHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
