import P037IncomingCapTopology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
open Set Function Filter Topology Metric
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
open P037IncomingAuxiliary
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def endHeight (p : ActualIncomingNativeCap x d) : ℝ :=
  max 0 (2 * capAttachmentWidth x d * (‖radialHomeomorph x d p‖ - 1))

theorem endHeight_nonneg (p : ActualIncomingNativeCap x d) : 0 ≤ endHeight x d p :=
  le_max_left _ _

theorem endHeight_continuous : Continuous (endHeight x d) :=
  continuous_const.max (continuous_const.mul
    ((radialHomeomorph x d).continuous.norm.sub continuous_const))

theorem endHeight_cap (a : incomingCapBall) : endHeight x d (capPoint x d a) = 0 := by
  unfold endHeight
  rw [radialHomeomorph_cap]
  apply max_eq_left
  have ha : ‖a.val‖ < 1 := mem_ball_zero_iff.mp a.property
  have hw := capAttachmentWidth_pos x d
  nlinarith

theorem endHeight_tail (q : ActualIncomingTail x d) :
    endHeight x d (tailPoint x d q) = max 0 q.2.val := by
  unfold endHeight
  rw [radialHomeomorph_tail,tailRadial_norm]
  congr 1
  unfold tailRadius
  field_simp [(capAttachmentWidth_pos x d).ne']
  <;> ring

theorem endHeight_sublevel (R : ℝ) (hR : 0 ≤ R) :
    {p : ActualIncomingNativeCap x d | endHeight x d p ≤ R} =
      radialHomeomorph x d ⁻¹' closedBall (0 : E4)
        (1 + R / (2 * capAttachmentWidth x d)) := by
  ext p
  change max 0 (2 * capAttachmentWidth x d * (‖radialHomeomorph x d p‖ - 1)) ≤ R ↔
    dist (radialHomeomorph x d p) 0 ≤ 1 + R / (2 * capAttachmentWidth x d)
  rw [max_le_iff, and_iff_right hR, dist_zero_right]
  have hw : 0 < 2 * capAttachmentWidth x d := by
    have h := capAttachmentWidth_pos x d
    positivity
  have h := (le_div_iff₀ hw (a := ‖radialHomeomorph x d p‖ - 1) (b := R))
  constructor
  · intro hp
    have hq : ‖radialHomeomorph x d p‖ - 1 ≤ R / (2 * capAttachmentWidth x d) := by
      apply h.mpr
      simpa only [mul_comm] using hp
    linarith
  · intro hp
    have hq : ‖radialHomeomorph x d p‖ - 1 ≤ R / (2 * capAttachmentWidth x d) := by linarith
    simpa only [mul_comm] using h.mp hq

theorem endHeight_sublevel_compact (R : ℝ) :
    IsCompact {p : ActualIncomingNativeCap x d | endHeight x d p ≤ R} := by
  by_cases hR : 0 ≤ R
  · rw [endHeight_sublevel x d R hR]
    exact (radialHomeomorph x d).isCompact_preimage.mpr (isCompact_closedBall _ _)
  · have he : {p : ActualIncomingNativeCap x d | endHeight x d p ≤ R} = ∅ := by
      ext p
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro hp
      exact hR ((endHeight_nonneg x d p).trans hp)
    rw [he]
    exact isCompact_empty

/-- The compact retained core includes the whole original closed unit ball. -/
def closedCore : Set (ActualIncomingNativeCap x d) :=
  {p | endHeight x d p = 0}

theorem closedCore_compact : IsCompact (closedCore x d) := by
  have he : closedCore x d = {p | endHeight x d p ≤ 0} := by
    ext p
    exact ⟨fun hp => le_of_eq hp, fun hp => le_antisymm hp (endHeight_nonneg x d p)⟩
  rw [he]
  exact endHeight_sublevel_compact x d 0

theorem closedCore_cap (a : incomingCapBall) : capPoint x d a ∈ closedCore x d :=
  endHeight_cap x d a

theorem closedCore_tail_iff (q : ActualIncomingTail x d) :
    tailPoint x d q ∈ closedCore x d ↔ q.2.val ≤ 0 := by
  change endHeight x d (tailPoint x d q) = 0 ↔ _
  rw [endHeight_tail]
  exact max_eq_left_iff

theorem core_and_positive_tail_cover : closedCore x d ∪
    tailPoint x d '' {q : ActualIncomingTail x d | 0 ≤ q.2.val} = univ := by
  apply eq_univ_iff_forall.mpr
  intro p
  have hp : p ∈ range (capPoint x d) ∪ range (tailPoint x d) := by
    rw [cap_tail_cover]; trivial
  rcases hp with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · exact Or.inl (closedCore_cap x d a)
  · by_cases hq : 0 ≤ q.2.val
    · exact Or.inr ⟨q,hq,rfl⟩
    · exact Or.inl ((closedCore_tail_iff x d q).mpr (not_le.mp hq).le)

instance actualIncoming_locallyCompact : LocallyCompactSpace (ActualIncomingNativeCap x d) :=
  (radialHomeomorph x d).locallyCompactSpace_iff.mpr inferInstance

#print axioms endHeight_tail
#print axioms endHeight_sublevel_compact
#print axioms closedCore_compact
#print axioms core_and_positive_tail_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
