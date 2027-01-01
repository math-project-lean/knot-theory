import CT05CompactCutPair
import Mathlib.Topology.Piecewise
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalInwardPadding
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031045V2 GP031053 CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT05CompactCutPair
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "Clock" => capAttachmentTimeOpen x d
local notation "Domain" => UnitS3 × CollarTime (globalCollarWidth d.disk)

abbrev inwardRadius : ℝ := globalCollarWidth d.disk / 3
private theorem zero_time : (globalCollarTimeZero d.disk).val = 0 := rfl
private theorem radius_pos : 0 < inwardRadius x d := by
  have hp := (globalCollarTimeZero d.disk).property.2
  change (globalCollarTimeZero d.disk).val < globalCollarWidth d.disk at hp
  rw [zero_time] at hp
  dsimp [inwardRadius]
  linarith

def originalBoundaryLabel (b : Bool) (θ : UnitS3) : AmbientBoundary d.disk :=
  if b then outerBoundary d.disk θ else innerBoundary d.disk θ

def originalInwardCollar (b : Bool) : Domain → GlobalBlowup d.disk :=
  if b then globalOuterCollar d.disk else globalInnerCollar d.disk

theorem nativeCollarContinuous (b : Bool) : Continuous (originalInwardCollar x d b) := by
  cases b
  · exact (globalInnerCollar_isOpenEmbedding _).continuous
  · exact (globalOuterCollar_isOpenEmbedding _).continuous

private theorem nativeBoundaryContinuous (b : Bool) : Continuous (originalBoundaryLabel x d b) := by
  apply continuous_induced_rng.mpr
  have h : Continuous (fun θ : UnitS3 => originalInwardCollar x d b (θ,globalCollarTimeZero d.disk)) :=
    (nativeCollarContinuous x d b).comp (continuous_id.prodMk continuous_const)
  cases b <;> exact h

private def insideTime (s : CollarTime (globalCollarWidth d.disk)) :
    CollarTime (globalCollarWidth d.disk) :=
  ⟨max 0 (min s.val (2*s.val-inwardRadius x d)),le_max_left _ _,
    max_lt (lt_of_le_of_lt s.property.1 s.property.2) ((min_le_left _ _).trans_lt s.property.2)⟩

private def outsideTime (t : Clock) (s : CollarTime (globalCollarWidth d.disk)) : EndTime :=
  ⟨min (2+t.val) (max 0 ((2+t.val)*(1-2*s.val/inwardRadius x d))),
    le_min (by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]) (le_max_left _ _)⟩

private theorem inside_at_middle (s : CollarTime (globalCollarWidth d.disk))
    (h : s.val = inwardRadius x d / 2) : insideTime x d s = globalCollarTimeZero d.disk := by
  apply Subtype.ext
  have h' : 2*s.val-inwardRadius x d = 0 := by linarith
  change max 0 (min s.val (2*s.val-inwardRadius x d)) = 0
  rw [h', min_eq_right s.property.1, max_self]

private theorem outside_at_middle (t : Clock) (s : CollarTime (globalCollarWidth d.disk))
    (h : s.val = inwardRadius x d / 2) : outsideTime x d t s = endTimeZero := by
  apply Subtype.ext
  have h' : 1-2*s.val/inwardRadius x d = 0 := by
    rw [h,show 2*(inwardRadius x d/2) = inwardRadius x d by ring,
      div_self (ne_of_gt (radius_pos x d)),sub_self]
  change min (2+t.val) (max 0 ((2+t.val)*(1-2*s.val/inwardRadius x d))) = 0
  rw [h',mul_zero,max_self,min_eq_right (by linarith [t.property.1])]

private def inImage (b : Bool) (t : Clock) : C(Domain,CT05Cut x d t) := by
  have S : Continuous (fun p : Domain => p.2.val) := continuous_subtype_val.comp continuous_snd
  have T : Continuous (fun p : Domain => (insideTime x d p.2).val) :=
    continuous_const.max (S.min ((continuous_const.mul S).sub continuous_const))
  have Ti : Continuous (fun p : Domain => insideTime x d p.2) :=
    T.subtype_mk (fun p => (insideTime x d p.2).property)
  exact ⟨fun p => ⟨ambientCore d.disk (originalInwardCollar x d b (p.1,insideTime x d p.2)),by
    change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]⟩,
    ((core_continuous _).comp ((nativeCollarContinuous x d b).comp
      (continuous_fst.prodMk Ti))).subtype_mk (fun _ => by
        change (0:ℝ) ≤ 2+t.val; linarith [t.property.1])⟩

private def outImage (b : Bool) (t : Clock) : C(Domain,CT05Cut x d t) := by
  have S : Continuous (fun p : Domain => p.2.val) := continuous_subtype_val.comp continuous_snd
  have T : Continuous (fun p : Domain => (outsideTime x d t p.2).val) :=
    continuous_const.min (continuous_const.max (continuous_const.mul
      (continuous_const.sub ((continuous_const.mul S).div_const _))))
  have Ti : Continuous (fun p : Domain => outsideTime x d t p.2) :=
    T.subtype_mk (fun p => (outsideTime x d t p.2).property)
  have e : Continuous (ambientEnd d.disk) := continuous_quot_mk.comp continuous_inr
  exact ⟨fun p => ⟨ambientEnd d.disk (originalBoundaryLabel x d b p.1,outsideTime x d t p.2),
    by change (outsideTime x d t p.2).val ≤ 2+t.val; exact min_le_left _ _⟩,
    (e.comp (((nativeBoundaryContinuous x d b).comp continuous_fst).prodMk Ti)).subtype_mk (fun p => by
      change (outsideTime x d t p.2).val ≤ 2+t.val; exact min_le_left _ _)⟩

private theorem images_match (b : Bool) (t : Clock) (p : Domain)
    (h : p.2.val = inwardRadius x d / 2) :
    outImage x d b t p = inImage x d b t p := by
  apply Subtype.ext
  change ambientEnd d.disk (originalBoundaryLabel x d b p.1,outsideTime x d t p.2) =
    ambientCore d.disk (originalInwardCollar x d b (p.1,insideTime x d p.2))
  rw [outside_at_middle x d t p.2 h,inside_at_middle x d p.2 h]
  cases b
  · exact (core_eq_end_zero _ (innerBoundary d.disk p.1)).symm
  · exact (core_eq_end_zero _ (outerBoundary d.disk p.1)).symm

private def spliceSet : Set Domain := {p | p.2.val ≤ inwardRadius x d / 2}

/-- Continuous actual collar dilation across the original quotient seam:
zero inward-time goes to positive clock, and outside the chosen band
the map is exactly the original core inclusion. -/
def actualInwardPad (b : Bool) (t : Clock) : C(Domain,CT05Cut x d t) := by
  classical
  let f := outImage x d b t
  let g := inImage x d b t
  let S := spliceSet x d
  let T := {p : Domain | inwardRadius x d / 2 ≤ p.2.val}
  have hs : IsClosed S := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have ht : IsClosed T := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have hcov : S ∪ T = univ := eq_univ_of_forall (fun p => le_total p.2.val (inwardRadius x d / 2))
  let k := S.piecewise f g
  have hks : ContinuousOn k S :=
    f.continuous.continuousOn.congr (fun p hp => piecewise_eq_of_mem S (⇑f) (⇑g) hp)
  have hkt : ContinuousOn k T := g.continuous.continuousOn.congr (fun p hp => by
    by_cases hps : p ∈ S
    · rw [show k p = f p from piecewise_eq_of_mem S (⇑f) (⇑g) hps]
      exact images_match x d b t p (le_antisymm hps hp)
    · exact piecewise_eq_of_notMem S (⇑f) (⇑g) hps)
  exact ⟨k,continuousOn_univ.mp (hcov ▸ (continuousOn_union_iff_of_isClosed hs ht).2 ⟨hks,hkt⟩)⟩

theorem actualInwardPad_boundary_at_positive_seam (b : Bool) (t : Clock) (θ : UnitS3) :
    (actualInwardPad x d b t (θ,globalCollarTimeZero d.disk)).val =
      ambientEnd d.disk (originalBoundaryLabel x d b θ,⟨2+t.val,by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]⟩) := by
  classical
  change ((spliceSet x d).piecewise (outImage x d b t) (inImage x d b t)
    (θ,globalCollarTimeZero d.disk)).val = _
  rw [Set.piecewise_eq_of_mem]
  · change ambientEnd d.disk (originalBoundaryLabel x d b θ,outsideTime x d t (globalCollarTimeZero d.disk)) = _
    have hh : outsideTime x d t (globalCollarTimeZero d.disk) =
        (⟨2+t.val,by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]⟩ : EndTime) := by
      apply Subtype.ext
      have h : (0:ℝ) ≤ 2+t.val := by linarith [t.property.1]
      change min (2+t.val) (max 0 ((2+t.val)*(1-2*(globalCollarTimeZero d.disk).val/inwardRadius x d))) = 2+t.val
      simp [zero_time, max_eq_right h]
    exact congrArg (fun e : EndTime => ambientEnd d.disk (originalBoundaryLabel x d b θ,e)) hh
  · change (globalCollarTimeZero d.disk).val ≤ inwardRadius x d / 2
    rw [zero_time]
    linarith [radius_pos x d]

theorem actualInwardPad_matches_core_beyond_band (b : Bool) (t : Clock) (p : Domain)
    (h : inwardRadius x d ≤ p.2.val) :
    (actualInwardPad x d b t p).val = ambientCore d.disk (originalInwardCollar x d b p) := by
  classical
  change ((spliceSet x d).piecewise (outImage x d b t) (inImage x d b t) p).val = _
  rw [Set.piecewise_eq_of_notMem]
  · change ambientCore d.disk (originalInwardCollar x d b (p.1,insideTime x d p.2)) = _
    have hs : insideTime x d p.2 = p.2 := Subtype.ext (by
      change max 0 (min p.2.val (2*p.2.val-inwardRadius x d)) = _
      rw [min_eq_left (by linarith),max_eq_right p.2.property.1])
    rw [hs]
  · change ¬p.2.val ≤ inwardRadius x d / 2
    linarith [radius_pos x d]

#print axioms actualInwardPad_boundary_at_positive_seam
#print axioms actualInwardPad_matches_core_beyond_band
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalInwardPadding
