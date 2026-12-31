import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExceptionalOrientationAlignment
import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperTransformEmbedding

/-! # Actual proper-transform/exceptional incidences

Reconstructed after the execution workspace loss on 2026-10-06. Every point
below belongs to the unchanged punctured source or the existing round sphere.
The incidence predicate is literal equality of the already constructed maps.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def siteExceptionalPole (b : Bool) : BlowupSphere :=
  if b then southSphere 0 else northSphere 0

theorem siteSheetCenter_mem_source {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : siteSheetCenter s b ∈ PuncturedSource d := by
  cases b
  · exact interior_subset (s.first_closed_interior (Metric.mem_closedBall_self s.radius_pos.le))
  · exact interior_subset (s.second_closed_interior (Metric.mem_closedBall_self s.radius_pos.le))

def globalIncidenceSource (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    PuncturedSource d :=
  ⟨siteSheetCenter (disjointDoublePointSites d y) b, siteSheetCenter_mem_source _ b⟩

theorem globalIncidenceSource_mem_sheet (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    globalIncidenceSource d y b ∈ properTransformSheetOpen d (y, b) := by
  change siteSheetCenter (disjointDoublePointSites d y) b ∈
    Metric.ball (siteSheetCenter (disjointDoublePointSites d y) b) (disjointDoublePointSites d y).radius
  exact Metric.mem_ball_self (disjointDoublePointSites d y).radius_pos

@[simp] theorem siteSheetCoordinate_center {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : siteSheetCoordinate s b (siteSheetCenter s b) = 0 := by
  simp [siteSheetCoordinate]

theorem siteSheetLift_zero {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) :
    siteSheetLift s b 0 = exceptionalPoint (siteExceptionalPole b) := by
  cases b
  · exact (normalizedFirstAxisLift_zero s).trans (northExceptionalPatch_eq 0)
  · exact (normalizedSecondAxisLift_zero s).trans (southExceptionalPatch_eq 0)

theorem siteSheetLift_mem_exceptional_iff {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (u : ℂ) :
    siteSheetLift s b u ∈ exceptionalFiber ↔ u = 0 := by
  cases b
  · exact firstAxisLift_mem_exceptional_iff u
  · exact normalizedSecondAxisLift_mem_exceptional_iff s u

theorem siteSourceLift_center {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) :
    siteSourceLift s b (siteSheetCenter s b) = exceptionalPoint (siteExceptionalPole b) := by
  rw [siteSourceLift, Function.comp_apply, siteSheetCoordinate_center, siteSheetLift_zero]

theorem globalProperTransform_incidence (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    globalProperTransform d (globalIncidenceSource d y b) =
      globalExceptionalMap d y (siteExceptionalPole b) := by
  rw [globalProperTransform_on_sheet d (y, b)
    ⟨globalIncidenceSource d y b, globalIncidenceSource_mem_sheet d y b⟩]
  apply congrArg (globalLocalSiteInclusion d y)
  apply Subtype.ext
  exact siteSourceLift_center _ b

theorem siteSourceLift_eq_exceptional_iff {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : E2) (t : BlowupSphere) :
    siteSourceLift s b q = exceptionalPoint t ↔
      q = siteSheetCenter s b ∧ t = siteExceptionalPole b := by
  constructor
  · intro h
    have hm : siteSourceLift s b q ∈ exceptionalFiber := by rw [h]; rfl
    have hu := (siteSheetLift_mem_exceptional_iff s b (siteSheetCoordinate s b q)).mp hm
    have hq : q = siteSheetCenter s b := siteSheetCoordinate_injective s b
      (hu.trans (siteSheetCoordinate_center s b).symm)
    subst q
    rw [siteSourceLift_center] at h
    exact ⟨rfl, (congrArg localBlowupSphere h).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact siteSourceLift_center s b

/-- The full original source is exhausted, rather than only the chosen sheet patches. -/
theorem globalProperTransform_eq_exceptional_iff (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : PuncturedSource d) (t : BlowupSphere) :
    globalProperTransform d q = globalExceptionalMap d y t ↔
      ∃ b : Bool, q = globalIncidenceSource d y b ∧ t = siteExceptionalPole b := by
  constructor
  · intro h
    have him : d.map q = y.val := by
      have hb := congrArg (globalBlowdown d) h
      have hq := congrArg Subtype.val (globalProperTransform_blowdown d q)
      exact hq.symm.trans (hb.trans (globalBlowdown_exceptional d y t))
    obtain ⟨b, hb⟩ := properTransform_mem_sheet_over_center d y q him
    rw [globalProperTransform_on_sheet d (y, b) ⟨q, hb⟩] at h
    have hl : siteSourceLift (disjointDoublePointSites d y) b q = exceptionalPoint t :=
      congrArg Subtype.val ((globalLocalSiteInclusion_isOpenEmbedding d y).injective h)
    obtain ⟨hq, ht⟩ := (siteSourceLift_eq_exceptional_iff _ b q t).mp hl
    exact ⟨b, Subtype.ext hq, ht⟩
  · rintro ⟨b, rfl, rfl⟩
    exact globalProperTransform_incidence d y b

theorem siteExceptionalPole_injective : Injective siteExceptionalPole := by
  intro a b h
  cases a <;> cases b
  · rfl
  · have hh := congrArg blowupHeight h
    norm_num [siteExceptionalPole, southSphere] at hh
  · have hh := congrArg blowupHeight h
    norm_num [siteExceptionalPole, southSphere] at hh
  · rfl

theorem globalIncidenceSource_injective (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Injective (globalIncidenceSource d y) := by
  intro a b h
  apply siteExceptionalPole_injective
  apply globalExceptionalMap_injective d y
  rw [← globalProperTransform_incidence, ← globalProperTransform_incidence, h]

end KnotHolonomy.Dots.Development.ImmersedCobordism
