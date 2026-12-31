import KnotHolonomy.Dots.Development.ImmersedCobordism.FinitePointSeparation
import KnotHolonomy.Dots.Development.ImmersedCobordism.DoublePointSiteProperties

/-! # Simultaneous disjoint actual coordinate-ball sites at all double images -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- Finite metric separation and actual chart continuity produce a simultaneous
family whose whole closed ambient ball images are pairwise disjoint. -/
theorem exists_disjoint_doublePointSites (d : ImmersedDisk K) :
    ∃ s : (y : ActualDoublePoint d) → DoublePointSite d y,
      Pairwise (fun x y => Disjoint (s x).ambientClosed (s y).ambientClosed) := by
  let initial (y : ActualDoublePoint d) : DoublePointSite d y :=
    Classical.choice (nonempty_doublePointSite d y)
  obtain ⟨R, hR, hdisj⟩ := finite_exists_disjoint_closedBalls (doubleImages d.map) d.finiteDoubleImages
  have hsmall : ∀ y : ActualDoublePoint d, ∃ r : ℝ, 0 < r ∧ r ≤ (initial y).radius ∧
      (initial y).chart '' Metric.closedBall (0 : E4) r ⊆ Metric.ball y.val (R y) := by
    intro y
    exact (initial y).exists_shrink_image_subset _ Metric.isOpen_ball (Metric.mem_ball_self (hR y))
  choose r hr hle him using hsmall
  refine ⟨fun y => (initial y).shrink (r y) (hr y) (hle y), ?_⟩
  intro x y hxy
  exact (hdisj hxy).mono ((him x).trans Metric.ball_subset_closedBall)
    ((him y).trans Metric.ball_subset_closedBall)

/-- A choice of the actual family just constructed, indexed by actual images. -/
def disjointDoublePointSites (d : ImmersedDisk K) (y : ActualDoublePoint d) : DoublePointSite d y :=
  (exists_disjoint_doublePointSites d).choose y

theorem disjointDoublePointSites_pairwise (d : ImmersedDisk K) :
    Pairwise (fun x y => Disjoint (disjointDoublePointSites d x).ambientClosed
      (disjointDoublePointSites d y).ambientClosed) :=
  (exists_disjoint_doublePointSites d).choose_spec

/-- Disjointness of the actual ambient images excludes overlap of any source
closed disks belonging to different double images. -/
theorem disjointDoublePointSites_source_pairwise (d : ImmersedDisk K) :
    Pairwise (fun x y => Disjoint (disjointDoublePointSites d x).sourceClosed
      (disjointDoublePointSites d y).sourceClosed) := by
  intro x y hxy
  apply Set.disjoint_left.mpr
  intro q hqx hqy
  exact Set.disjoint_left.mp (disjointDoublePointSites_pairwise d hxy)
    ((disjointDoublePointSites d x).sourceClosed_image_subset ⟨q, hqx, rfl⟩)
    ((disjointDoublePointSites d y).sourceClosed_image_subset ⟨q, hqy, rfl⟩)

/-- A single one of the two literal closed source disks; true chooses the second. -/
def siteSourceBall {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : Set E2 :=
  if b then Metric.closedBall s.second s.radius else Metric.closedBall s.first s.radius

theorem siteSourceBall_subset {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : siteSourceBall s b ⊆ s.sourceClosed := by
  cases b
  · exact subset_union_left
  · exact subset_union_right

/-- All literal closed source disks, including the two at each image, form one
pairwise-disjoint family. The image index still occurs only once in counts. -/
theorem all_doublePoint_source_balls_pairwise (d : ImmersedDisk K) :
    Pairwise (fun a b : ActualDoublePoint d × Bool =>
      Disjoint (siteSourceBall (disjointDoublePointSites d a.1) a.2)
        (siteSourceBall (disjointDoublePointSites d b.1) b.2)) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ hab
  by_cases hxy : x = y
  · subst y
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact (disjointDoublePointSites d x).source_balls_disjoint
    · exact (disjointDoublePointSites d x).source_balls_disjoint.symm
    · exact (hab rfl).elim
  · exact (disjointDoublePointSites_source_pairwise d hxy).mono
      (siteSourceBall_subset _ _) (siteSourceBall_subset _ _)

end KnotHolonomy.Dots.Development.ImmersedCobordism
