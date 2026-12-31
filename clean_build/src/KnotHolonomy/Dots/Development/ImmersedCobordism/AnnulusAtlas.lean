import KnotHolonomy.Dots.Development.ImmersedCobordism.RoundBoundaryCharts
import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceInclusion

/-! # A constructed smooth half-space atlas on the literal punctured source disk -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open HalfspaceAtlas

/-- Actual chart coverage of every point of the compact annulus, including its interior. -/
theorem exists_annulus_chart (p : E2) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall p r ⊆ interiorD2) (x : puncturedDomain p r) :
    ∃ c : AmbientHalfspaceChart (puncturedDomain p r), (x : E2) ∈ c.ambient.source := by
  by_cases hx : (x : E2) ∈ interior (puncturedDomain p r)
  · exact exists_interior_chart _ hx
  have hfront : (x : E2) ∈ frontier (puncturedDomain p r) := ⟨subset_closure x.property, hx⟩
  rw [frontier_puncturedDomain hr hsub] at hfront
  rcases hfront with hout | hin
  · obtain ⟨c, hc⟩ := exists_round_inside_chart 1 (0 : E2) x (by norm_num) hout
    let U : Set E2 := (Metric.closedBall p r)ᶜ
    have hxU : (x : E2) ∈ U := by
      intro h
      have hi := hsub h
      have hn : ‖(x : E2)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hout
      simp [interiorD2, dist_zero_right, hn] at hi
    have hEq : ∀ y ∈ U, y ∈ puncturedDomain p r ↔ y ∈ Metric.closedBall (0 : E2) 1 := by
      intro y hy
      exact ⟨fun h => h.1, fun h => ⟨h, fun hb => hy (Metric.ball_subset_closedBall hb)⟩⟩
    exact ⟨c.localize U Metric.isClosed_closedBall.isOpen_compl hEq, ⟨hc, hxU⟩⟩
  · obtain ⟨c, hc⟩ := exists_round_outside_chart 1 p x hr hin
    have hxU : (x : E2) ∈ interiorD2 := hsub (Metric.sphere_subset_closedBall hin)
    have hEq : ∀ y ∈ interiorD2, y ∈ puncturedDomain p r ↔ y ∈ (Metric.ball p r)ᶜ := by
      intro y hy
      exact ⟨fun h => h.2, fun h => ⟨interiorD2_subset_closedD2 hy, h⟩⟩
    exact ⟨c.localize interiorD2 Metric.isOpen_ball hEq, ⟨hc, hxU⟩⟩

/-- A selected family of the actually constructed charts, not assumed manifold data. -/
def annulusCharts (p : E2) {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall p r ⊆ interiorD2)
    (x : puncturedDomain p r) : AmbientHalfspaceChart (puncturedDomain p r) :=
  Classical.choose (exists_annulus_chart p hr hsub x)

theorem annulusCharts_cover (p : E2) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall p r ⊆ interiorD2) (x : puncturedDomain p r) :
    (x : E2) ∈ (annulusCharts p hr hsub x).ambient.source :=
  Classical.choose_spec (exists_annulus_chart p hr hsub x)

/-- The half-space atlas on the original subtype, with its unchanged topology. -/
@[instance_reducible] def annulusAtlas (p : E2) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall p r ⊆ interiorD2) : ChartedSpace (EuclideanHalfSpace 2) (puncturedDomain p r) :=
  HalfspaceAtlas.chartedSpace (annulusCharts p hr hsub) (annulusCharts_cover p hr hsub)

theorem annulus_isManifold (p : E2) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall p r ⊆ interiorD2) :
    letI := annulusAtlas p hr hsub
    IsManifold (𝓡∂ 2) ∞ (puncturedDomain p r) :=
  HalfspaceAtlas.isManifold (annulusCharts p hr hsub) (annulusCharts_cover p hr hsub)

/-- Intrinsic model boundary equals the two actual source circles, rather than
an ambient frontier statement about the two-dimensional immersed image in E4. -/
theorem annulus_boundary (p : E2) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall p r ⊆ interiorD2) :
    letI := annulusAtlas p hr hsub
    (𝓡∂ 2).boundary (puncturedDomain p r) =
      Subtype.val ⁻¹' (Metric.sphere (0 : E2) 1 ∪ Metric.sphere p r) := by
  let := annulusAtlas p hr hsub
  rw [HalfspaceAtlas.boundary_eq_frontier (annulusCharts p hr hsub) (annulusCharts_cover p hr hsub),
    frontier_puncturedDomain hr hsub]

theorem annulus_inclusion_isSmoothEmbedding (p : E2) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall p r ⊆ interiorD2) :
    letI := annulusAtlas p hr hsub
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (Subtype.val : puncturedDomain p r → E2) :=
  HalfspaceAtlas.subtypeVal_isSmoothEmbedding (annulusCharts p hr hsub) (annulusCharts_cover p hr hsub)

end KnotHolonomy.Dots.Development.ImmersedCobordism
