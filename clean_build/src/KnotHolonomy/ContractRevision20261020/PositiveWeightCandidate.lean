import KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
An explicit scalar candidate on the literal completed immersed-disk pair.

All pointwise bounds, seam descent, branch choices, and exact t>1 tails are
proved.  The final theorem is deliberately conditional on the two remaining
regularity statements for THIS candidate.  In particular it does not assert
that the nonsmooth-at-axis base covering map preserves ordinary smoothness.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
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

/-- Zero near the seam, exactly t for every t≥1. -/
def endCutoffTime (t : ℝ) : ℝ := t * Real.smoothTransition (2 * t - 1)

theorem endCutoffTime_smooth : ContDiff ℝ ∞ endCutoffTime :=
  contDiff_id.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem endCutoffTime_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ endCutoffTime t :=
  mul_nonneg ht (Real.smoothTransition.nonneg _)

theorem endCutoffTime_eq_zero {t : ℝ} (ht : t ≤ 1 / 2) : endCutoffTime t = 0 := by
  unfold endCutoffTime
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  exact mul_zero _

theorem endCutoffTime_eq_time {t : ℝ} (ht : 1 ≤ t) : endCutoffTime t = t := by
  unfold endCutoffTime
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  exact mul_one _

/-- The literal outer boundary is side=true. The disjoint inner component is
side=false. No replacement boundary or reparametrized end is used. -/
def actualBoundarySide (p : Completion.AmbientBoundary d) : Bool := by
  classical
  exact if p ∈ range (Completion.outerBoundary d) then true else false

theorem actualBoundarySide_outer (x : UnitS3) :
    actualBoundarySide d (Completion.outerBoundary d x) = true := by
  classical
  simp only [actualBoundarySide, mem_range_self, if_pos]

theorem actualBoundarySide_inner (x : UnitS3) :
    actualBoundarySide d (Completion.innerBoundary d x) = false := by
  classical
  have hnot : Completion.innerBoundary d x ∉ range (Completion.outerBoundary d) := by
    rintro ⟨y, hy⟩
    have he : globalOuterCollar d (y, globalCollarTimeZero d) =
        globalInnerCollar d (x, globalCollarTimeZero d) := congrArg Subtype.val hy
    exact Set.disjoint_left.mp (global_collar_ranges_disjoint d)
      ⟨(y, globalCollarTimeZero d), he⟩ ⟨(x, globalCollarTimeZero d), rfl⟩
  simp only [actualBoundarySide, if_neg hnot]

def actualBoundaryRate (reducible : Bool → Prop) (delta : Bool → ℝ)
    (p : Completion.AmbientBoundary d) : ℝ := by
  classical
  exact if reducible (actualBoundarySide d p) then delta (actualBoundarySide d p) else 0

theorem actualBoundaryRate_nonneg {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hdelta : ∀ side, reducible side → 0 < delta side)
    (p : Completion.AmbientBoundary d) :
    0 ≤ actualBoundaryRate d reducible delta p := by
  classical
  unfold actualBoundaryRate
  split_ifs with h
  · exact le_of_lt (hdelta _ h)
  · exact le_rfl

def endProfilePieces (reducible : Bool → Prop) (delta : Bool → ℝ) :
    Completion.Pieces (GlobalBlowup d) (Completion.AmbientBoundary d) → ℝ
  | Sum.inl _ => 0
  | Sum.inr p => actualBoundaryRate d reducible delta p.1 * endCutoffTime p.2.val

theorem endProfilePieces_respects
    (reducible : Bool → Prop) (delta : Bool → ℝ)
    {x y : Completion.Pieces (GlobalBlowup d) (Completion.AmbientBoundary d)}
    (h : Relation.EqvGen (Completion.seam (Completion.AmbientBoundary d)) x y) :
    endProfilePieces d reducible delta x = endProfilePieces d reducible delta y := by
  induction h with
  | rel x y h =>
      obtain ⟨a, rfl, rfl⟩ := h
      simp only [endProfilePieces, Completion.endTimeZero, endCutoffTime, zero_mul, mul_zero]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- An actual scalar on the original completed ambient quotient. -/
def actualEndProfile (reducible : Bool → Prop) (delta : Bool → ℝ) :
    Completion.Ambient d → ℝ :=
  Quotient.lift (endProfilePieces d reducible delta)
    (fun _ _ h => endProfilePieces_respects d reducible delta h)

theorem actualEndProfile_core (reducible : Bool → Prop) (delta : Bool → ℝ)
    (q : GlobalBlowup d) :
    actualEndProfile d reducible delta (Completion.ambientCore d q) = 0 := rfl

theorem actualEndProfile_nonneg {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hdelta : ∀ side, reducible side → 0 < delta side) (q : Completion.Ambient d) :
    0 ≤ actualEndProfile d reducible delta q := by
  refine Quotient.inductionOn q ?_
  intro p
  cases p with
  | inl q => exact le_rfl
  | inr p =>
      exact mul_nonneg (actualBoundaryRate_nonneg d hdelta p.1)
        (endCutoffTime_nonneg p.2.property)

theorem actualEndProfile_openEnd (reducible : Bool → Prop) (delta : Bool → ℝ)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val) :
    actualEndProfile d reducible delta (ASDGeometry.openEndMap (d := d) side p) =
      if reducible side then delta side * p.2.val else 0 := by
  classical
  cases side with
  | false =>
      change actualBoundaryRate d reducible delta (Completion.innerBoundary d p.1) *
        endCutoffTime p.2.val = _
      rw [actualBoundaryRate, actualBoundarySide_inner, endCutoffTime_eq_time ht.le]
      split_ifs <;> simp only [zero_mul]
  | true =>
      change actualBoundaryRate d reducible delta (Completion.outerBoundary d p.1) *
        endCutoffTime p.2.val = _
      rw [actualBoundaryRate, actualBoundarySide_outer, endCutoffTime_eq_time ht.le]
      split_ifs <;> simp only [zero_mul]

variable {d} (G : Completion.Geometry d)

/-- The actual scalar candidate restricted to the original complement. -/
def actualEndWeight (reducible : Bool → Prop) (delta : Bool → ℝ)
    (q : ASDGeometry.Complement G) : ℝ :=
  Real.exp (-actualEndProfile d reducible delta q.val)

theorem actualEndWeight_bounds {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hdelta : ∀ side, reducible side → 0 < delta side)
    (q : ASDGeometry.Complement G) :
    0 < actualEndWeight G reducible delta q ∧ actualEndWeight G reducible delta q ≤ 1 := by
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (actualEndProfile_nonneg d hdelta q.val))⟩

theorem actualEndWeight_exact_tail (reducible : Bool → Prop) (delta : Bool → ℝ)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    actualEndWeight G reducible delta (ASDGeometry.endPoint G side p hp) =
      if reducible side then Real.exp (-(delta side) * p.2.val) else 1 := by
  classical
  change Real.exp (-actualEndProfile d reducible delta
    (ASDGeometry.openEndMap (d := d) side p)) = _
  rw [actualEndProfile_openEnd d reducible delta side p ht]
  split_ifs <;> simp only [neg_mul, neg_zero, Real.exp_zero]

variable (E : ASDSectors.FramedSU2Bundle.{u} d G)
variable {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- Positivity and deck invariance of the explicit full-source lift. Smoothness
is not claimed merely from continuity of the normal base covering map. -/
theorem actualEndWeight_lift_positive_and_deck
    (reducible : Bool → Prop) (delta : Bool → ℝ) (s : Completion.Surface d) :
    let f : Model 4 → ℝ := fun z => Real.exp (-actualEndProfile d reducible delta
      (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z))
    (∀ z, 0 < f z) ∧
    (∀ (k : ℤ) (z : Model 4),
      z ∈ ASDGeometry.uniformizingSource G nu (atlas.charts s).chart →
      f (ASDAdjoint.deckCoordinates nu k z) = f z) := by
  refine ⟨fun _ => Real.exp_pos _, ?_⟩
  intro k z hz
  dsimp only
  rw [(atlas.charts s).deck_base k z hz]

/-- Sufficient and explicitly unresolved regularity for the concrete candidate.
The hypotheses are local theorem obligations, never new Task0306 inputs. -/
theorem actualEndWeight_regular_of_profile_regularity
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hdelta : ∀ side, reducible side → 0 < delta side)
    (hsmooth : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun q : ASDGeometry.Complement G => actualEndProfile d reducible delta q.val))
    (hlift : ∀ s : Completion.Surface d,
      ContDiffOn ℝ ∞
        (fun z => actualEndProfile d reducible delta
          (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z))
        (ASDGeometry.uniformizingSource G nu (atlas.charts s).chart)) :
    RegularEndRescalingCondition E atlas reducible delta (actualEndWeight G reducible delta) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  apply regularEndRescalingCondition_exp_neg E atlas
  refine ⟨hsmooth, fun q => actualEndProfile_nonneg d hdelta q.val, hdelta, ?_, ?_⟩
  · intro side p ht hp
    exact actualEndProfile_openEnd d reducible delta side p ht
  · intro s
    refine ⟨fun z => actualEndProfile d reducible delta
      (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z), hlift s,
      fun _ => rfl, ?_⟩
    intro k z hz
    exact congrArg (actualEndProfile d reducible delta) ((atlas.charts s).deck_base k z hz)

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
