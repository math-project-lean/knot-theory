import KnotHolonomy.ContractRevision20261020.PositiveWeightCandidate
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Topology.Homeomorph.Lemmas

/-!
Ordinary smoothness of the actual quotient candidate.

The quotient carries a continuous attached-time function: it is zero on the
compact piece and the literal time on each attached cylinder.  Our scalar
profile is zero on its open sublevel {time < 1/2}.  Every remaining point is in
one of the specified open ends.  Their supplied open embeddings and immersions
give smooth inverses onto their actual open images, where the candidate is a
smooth function of the literal time.

This uses only Completion.Geometry on the unchanged quotient.  It does not
assert full-source orbifold smoothness, which remains a separate obligation.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
attribute [local instance] Classical.propDecidable
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.ASDDomains
universe u
variable {K : Representative} (d : ImmersedDisk K)

def attachedTimePieces :
    Completion.Pieces (GlobalBlowup d) (Completion.AmbientBoundary d) → ℝ
  | Sum.inl _ => 0
  | Sum.inr p => p.2.val

theorem attachedTimePieces_respects
    {x y : Completion.Pieces (GlobalBlowup d) (Completion.AmbientBoundary d)}
    (h : Relation.EqvGen (Completion.seam (Completion.AmbientBoundary d)) x y) :
    attachedTimePieces d x = attachedTimePieces d y := by
  induction h with
  | rel x y h =>
      obtain ⟨a, rfl, rfl⟩ := h
      rfl
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- The literal attached time on the original adjunction. -/
def actualAttachedTime : Completion.Ambient d → ℝ :=
  Quotient.lift (attachedTimePieces d)
    (fun _ _ h => attachedTimePieces_respects d h)

theorem actualAttachedTime_continuous : Continuous (actualAttachedTime d) := by
  have hp : Continuous (attachedTimePieces d) :=
    continuous_sum_dom.mpr
      ⟨continuous_const, continuous_subtype_val.comp continuous_snd⟩
  exact hp.quotient_lift (fun _ _ h => attachedTimePieces_respects d h)

theorem actualEndProfile_eq_zero_of_time_le
    (reducible : Bool → Prop) (delta : Bool → ℝ)
    (q : Completion.Ambient d) (ht : actualAttachedTime d q ≤ 1 / 2) :
    actualEndProfile d reducible delta q = 0 := by
  revert ht
  refine Quotient.inductionOn q ?_
  intro p
  cases p with
  | inl x => intro _; rfl
  | inr p =>
      intro ht
      change p.2.val ≤ 1 / 2 at ht
      change actualBoundaryRate d reducible delta p.1 * endCutoffTime p.2.val = 0
      rw [endCutoffTime_eq_zero ht, mul_zero]

/-- The original compact boundary consists of its two actual specified ends. -/
theorem actualBoundary_cover (a : Completion.AmbientBoundary d) :
    (∃ x : UnitS3, a = Completion.outerBoundary d x) ∨
      (∃ x : UnitS3, a = Completion.innerBoundary d x) := by
  have ha := a.property
  change a.val ∈ (𝓡∂ 4).boundary (GlobalBlowup d) at ha
  rw [global_boundary_collar_ends d] at ha
  rcases ha with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact Or.inl ⟨x, Subtype.ext hx.symm⟩
  · exact Or.inr ⟨x, Subtype.ext hx.symm⟩

theorem exists_actualOpenEnd_of_attachedTime_pos
    (q : Completion.Ambient d) (ht : 0 < actualAttachedTime d q) :
    ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      ASDGeometry.openEndMap (d := d) side p = q := by
  revert ht
  refine Quotient.inductionOn q ?_
  intro q
  cases q with
  | inl x =>
      intro ht
      exact False.elim ((lt_irrefl (0 : ℝ)) ht)
  | inr p =>
      intro ht
      change 0 < p.2.val at ht
      rcases actualBoundary_cover d p.1 with ⟨x, hx⟩ | ⟨x, hx⟩
      · refine ⟨true, (x, ⟨p.2.val, ht⟩), ?_⟩
        change Completion.ambientEnd d
          (Completion.outerBoundary d x, Completion.positiveTimeToEndTime ⟨p.2.val, ht⟩) =
          Completion.ambientEnd d p
        rw [← hx]
        exact congrArg (Completion.ambientEnd d) (Prod.ext rfl (Subtype.ext rfl))
      · refine ⟨false, (x, ⟨p.2.val, ht⟩), ?_⟩
        change Completion.ambientEnd d
          (Completion.innerBoundary d x, Completion.positiveTimeToEndTime ⟨p.2.val, ht⟩) =
          Completion.ambientEnd d p
        rw [← hx]
        exact congrArg (Completion.ambientEnd d) (Prod.ext rfl (Subtype.ext rfl))

/-- Formula on the WHOLE original open end, including its cutoff region. -/
theorem actualEndProfile_openEnd_all (reducible : Bool → Prop) (delta : Bool → ℝ)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) :
    actualEndProfile d reducible delta (ASDGeometry.openEndMap (d := d) side p) =
      (if reducible side then delta side else 0) * endCutoffTime p.2.val := by
  cases side with
  | false =>
      change actualBoundaryRate d reducible delta (Completion.innerBoundary d p.1) *
        endCutoffTime p.2.val = _
      rw [actualBoundaryRate, actualBoundarySide_inner]
  | true =>
      change actualBoundaryRate d reducible delta (Completion.outerBoundary d p.1) *
        endCutoffTime p.2.val = _
      rw [actualBoundaryRate, actualBoundarySide_outer]

variable {d} (G : Completion.Geometry d)

include G in
theorem actualOpenEnd_isOpenEmbedding (side : Bool) :
    IsOpenEmbedding (ASDGeometry.openEndMap (d := d) side) := by
  cases side with
  | false => exact G.innerOpenEnd_openEmbedding
  | true => exact G.outerOpenEnd_openEmbedding

theorem actualOpenEnd_isImmersion (side : Bool) :
    letI := G.ambientCharts
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞
      (ASDGeometry.openEndMap (d := d) side) := by
  letI := G.ambientCharts
  cases side with
  | false => exact G.innerOpenEnd_immersion
  | true => exact G.outerOpenEnd_immersion

def actualEndOpen (side : Bool) : TopologicalSpace.Opens (Completion.Ambient d) :=
  ⟨range (ASDGeometry.openEndMap (d := d) side),
    (actualOpenEnd_isOpenEmbedding G side).isOpen_range⟩

def actualEndHomeomorph (side : Bool) :
    (UnitS3 × Completion.PositiveTime) ≃ₜ actualEndOpen G side :=
  (actualOpenEnd_isOpenEmbedding G side).isEmbedding.toHomeomorph

theorem actualEndHomeomorph_apply_val (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    (actualEndHomeomorph G side p).val = ASDGeometry.openEndMap (d := d) side p := rfl

theorem actualEndHomeomorph_apply_symm_val (side : Bool) (q : actualEndOpen G side) :
    ASDGeometry.openEndMap (d := d) side ((actualEndHomeomorph G side).symm q) =
      q.val := by
  exact congrArg Subtype.val ((actualEndHomeomorph G side).apply_symm_apply q)

/-- The supplied immersion makes the continuous inverse of each literal end
embedding smooth, since its composite with that immersion is the open inclusion. -/
theorem actualEndHomeomorph_symm_contMDiff (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) Completion.ambientEndModel ∞
      (actualEndHomeomorph G side).symm := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (ContMDiff.iff_comp_isImmersion (actualOpenEnd_isImmersion G side)).mpr
  refine ⟨(actualEndHomeomorph G side).symm.continuous, ?_⟩
  have he : ASDGeometry.openEndMap (d := d) side ∘ (actualEndHomeomorph G side).symm =
      (Subtype.val : actualEndOpen G side → Completion.Ambient d) := by
    funext q
    exact actualEndHomeomorph_apply_symm_val G side q
  rw [he]
  exact contMDiff_subtype_val

theorem endParameterProfile_contMDiff (reducible : Bool → Prop) (delta : Bool → ℝ)
    (side : Bool) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
      (fun p : UnitS3 × Completion.PositiveTime =>
        (if reducible side then delta side else 0) * endCutoffTime p.2.val) := by
  have ht : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
      (fun p : UnitS3 × Completion.PositiveTime => p.2.val) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ))
      (U := Completion.positiveTimeOpen)).comp contMDiff_snd
  exact contMDiff_const.mul (endCutoffTime_smooth.contMDiff.comp ht)

theorem actualEndProfile_contMDiff_on_openEnd
    (reducible : Bool → Prop) (delta : Bool → ℝ) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : actualEndOpen G side => actualEndProfile d reducible delta q.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hs := (endParameterProfile_contMDiff reducible delta side).comp
    (actualEndHomeomorph_symm_contMDiff G side)
  apply hs.congr
  intro q
  change actualEndProfile d reducible delta q.val =
    (if reducible side then delta side else 0) *
      endCutoffTime ((actualEndHomeomorph G side).symm q).2.val
  rw [← actualEndHomeomorph_apply_symm_val G side q]
  exact actualEndProfile_openEnd_all d reducible delta side _

/-- Ordinary smoothness on the SAME completed ambient manifold, with no extra
regularity assumption. The cutoff is identically zero in a neighborhood of
every seam point; outside that neighborhood the actual open ends cover. -/
theorem actualEndProfile_contMDiff (reducible : Bool → Prop) (delta : Bool → ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (actualEndProfile d reducible delta) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q
  by_cases hq : actualAttachedTime d q < 1 / 2
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hn : {x : Completion.Ambient d | actualAttachedTime d x < 1 / 2} ∈ 𝓝 q :=
      (isOpen_lt (actualAttachedTime_continuous d) continuous_const).mem_nhds hq
    filter_upwards [hn] with x hx
    exact actualEndProfile_eq_zero_of_time_le d reducible delta x hx.le
  · have ht : 0 < actualAttachedTime d q := by
      have hh : (1 / 2 : ℝ) ≤ actualAttachedTime d q := le_of_not_gt hq
      linarith
    obtain ⟨side, p, hp⟩ := exists_actualOpenEnd_of_attachedTime_pos d q ht
    let qo : actualEndOpen G side := ⟨q, ⟨p, hp⟩⟩
    have hs := (actualEndProfile_contMDiff_on_openEnd G reducible delta side).contMDiffAt
      (x := qo)
    exact contMDiffAt_subtype_iff.mp hs

theorem actualEndProfile_complement_contMDiff
    (reducible : Bool → Prop) (delta : Bool → ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : ASDGeometry.Complement G => actualEndProfile d reducible delta q.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualEndProfile_contMDiff G reducible delta).comp
    (contMDiff_subtype_val (U := G.complementOpen))

theorem actualEndWeight_contMDiff (reducible : Bool → Prop) (delta : Bool → ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (actualEndWeight G reducible delta) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Real.contDiff_exp.contMDiff.comp
    (actualEndProfile_complement_contMDiff G reducible delta).neg

variable (E : ASDSectors.FramedSU2Bundle.{u} d G)
variable {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- Only the FULL-SOURCE ORBIFOLD lift regularity remains for this explicit
candidate. Ordinary smoothness is discharged above from existing geometry. -/
theorem actualEndWeight_regular_of_lift_regularity
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hdelta : ∀ side, reducible side → 0 < delta side)
    (hlift : ∀ s : Completion.Surface d,
      ContDiffOn ℝ ∞
        (fun z => actualEndProfile d reducible delta
          (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z))
        (ASDGeometry.uniformizingSource G nu (atlas.charts s).chart)) :
    RegularEndRescalingCondition E atlas reducible delta (actualEndWeight G reducible delta) :=
  actualEndWeight_regular_of_profile_regularity G E atlas hdelta
    (actualEndProfile_complement_contMDiff G reducible delta) hlift

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
