import KnotHolonomy.Dots.Development.ImmersedCobordism.RoundBoundaryCharts
import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceInclusion

/-! # A constructed smooth half-space atlas on the literal compact ambient shell -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open HalfspaceAtlas

/-- Membership in the actual image-ball is measured exactly by the actual inverse chart. -/
theorem coordinateBall_mem_iff_inverse (e : OpenPartialHomeomorph E4 E4) {r : ℝ}
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) {x : E4} (hx : x ∈ e.target) :
    x ∈ coordinateBall e r ↔ e.symm x ∈ Metric.ball (0 : E4) r := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [e.left_inv (hsub (Metric.ball_subset_closedBall hv))]
  · intro hin
    exact ⟨e.symm x, hin, e.right_inv hx⟩

/-- Actual chart coverage of every point of the compact shell; no global product
or Schoenflies identification is used. -/
theorem exists_shell_chart (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (hei : ContDiffOn ℝ ∞ e.symm e.target) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (htarget : e.target ⊆ Metric.ball (0 : E4) 1) (x : ambientPuncturedBall e r) :
    ∃ c : AmbientHalfspaceChart (ambientPuncturedBall e r), (x : E4) ∈ c.ambient.source := by
  by_cases hx : (x : E4) ∈ interior (ambientPuncturedBall e r)
  · exact exists_interior_chart _ hx
  have hfront : (x : E4) ∈ frontier (ambientPuncturedBall e r) := ⟨subset_closure x.property, hx⟩
  rw [frontier_ambientPuncturedBall e he.continuous hr hsub htarget] at hfront
  rcases hfront with hout | hin
  · obtain ⟨c, hc⟩ := exists_round_inside_chart 3 (0 : E4) x (by norm_num) hout
    let U : Set E4 := (e '' Metric.closedBall (0 : E4) r)ᶜ
    have hU : IsOpen U := ((isCompact_closedBall (0 : E4) r).image he.continuous).isClosed.isOpen_compl
    have hxU : (x : E4) ∈ U := by
      rintro ⟨v, hv, heq⟩
      have hi : (x : E4) ∈ Metric.ball (0 : E4) 1 := heq ▸ htarget (e.map_source (hsub hv))
      exact Metric.sphere_disjoint_ball.le_bot ⟨hout, hi⟩
    have hEq : ∀ y ∈ U, y ∈ ambientPuncturedBall e r ↔ y ∈ Metric.closedBall (0 : E4) 1 := by
      intro y hy
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rintro ⟨v, hv, heq⟩
      exact hy ⟨v, Metric.ball_subset_closedBall hv, heq⟩
    exact ⟨c.localize U hU hEq, ⟨hc, hxU⟩⟩
  · obtain ⟨v, hv, heq⟩ := hin
    have hvs : v ∈ e.source := hsub (Metric.sphere_subset_closedBall hv)
    have hxt : (x : E4) ∈ e.target := heq ▸ e.map_source hvs
    obtain ⟨c, hc⟩ := exists_round_outside_chart 3 (0 : E4) v hr hv
    have hEq : ∀ y ∈ e.symm.source,
        y ∈ ambientPuncturedBall e r ↔ e.symm y ∈ (Metric.ball (0 : E4) r)ᶜ := by
      intro y hy
      have hbig := Metric.ball_subset_closedBall (htarget hy)
      change (y ∈ Metric.closedBall (0 : E4) 1 ∧ y ∉ coordinateBall e r) ↔
        e.symm y ∉ Metric.ball (0 : E4) r
      rw [coordinateBall_mem_iff_inverse e hsub hy]
      exact ⟨fun h => h.2, fun h => ⟨hbig, h⟩⟩
    refine ⟨c.pullback e.symm hei he.contDiffOn hEq, hxt, ?_⟩
    change e.symm (x : E4) ∈ c.ambient.source
    rw [← heq, e.left_inv hvs]
    exact hc

def shellCharts (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (hei : ContDiffOn ℝ ∞ e.symm e.target) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (htarget : e.target ⊆ Metric.ball (0 : E4) 1) (x : ambientPuncturedBall e r) :
    AmbientHalfspaceChart (ambientPuncturedBall e r) :=
  Classical.choose (exists_shell_chart e he hei hr hsub htarget x)

theorem shellCharts_cover (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (hei : ContDiffOn ℝ ∞ e.symm e.target) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (htarget : e.target ⊆ Metric.ball (0 : E4) 1) (x : ambientPuncturedBall e r) :
    (x : E4) ∈ (shellCharts e he hei hr hsub htarget x).ambient.source :=
  Classical.choose_spec (exists_shell_chart e he hei hr hsub htarget x)

@[instance_reducible] def shellAtlas (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (hei : ContDiffOn ℝ ∞ e.symm e.target) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (htarget : e.target ⊆ Metric.ball (0 : E4) 1) :
    ChartedSpace (EuclideanHalfSpace 4) (ambientPuncturedBall e r) :=
  HalfspaceAtlas.chartedSpace (shellCharts e he hei hr hsub htarget)
    (shellCharts_cover e he hei hr hsub htarget)

theorem shell_isManifold (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (hei : ContDiffOn ℝ ∞ e.symm e.target) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (htarget : e.target ⊆ Metric.ball (0 : E4) 1) :
    letI := shellAtlas e he hei hr hsub htarget
    IsManifold (𝓡∂ 4) ∞ (ambientPuncturedBall e r) :=
  HalfspaceAtlas.isManifold (shellCharts e he hei hr hsub htarget)
    (shellCharts_cover e he hei hr hsub htarget)

theorem shell_boundary (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (hei : ContDiffOn ℝ ∞ e.symm e.target) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (htarget : e.target ⊆ Metric.ball (0 : E4) 1) :
    letI := shellAtlas e he hei hr hsub htarget
    (𝓡∂ 4).boundary (ambientPuncturedBall e r) =
      Subtype.val ⁻¹' (Metric.sphere (0 : E4) 1 ∪ coordinateSphere e r) := by
  let := shellAtlas e he hei hr hsub htarget
  rw [HalfspaceAtlas.boundary_eq_frontier (shellCharts e he hei hr hsub htarget)
    (shellCharts_cover e he hei hr hsub htarget), frontier_ambientPuncturedBall e he.continuous hr hsub htarget]

theorem shell_inclusion_isSmoothEmbedding (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (hei : ContDiffOn ℝ ∞ e.symm e.target) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (htarget : e.target ⊆ Metric.ball (0 : E4) 1) :
    letI := shellAtlas e he hei hr hsub htarget
    IsSmoothEmbedding (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (Subtype.val : ambientPuncturedBall e r → E4) :=
  HalfspaceAtlas.subtypeVal_isSmoothEmbedding (shellCharts e he hei hr hsub htarget)
    (shellCharts_cover e he hei hr hsub htarget)

end KnotHolonomy.Dots.Development.ImmersedCobordism
