import KnotHolonomy.Dots.Development.ImmersedCobordism.CoordinateBall

/-! # The actual compact ambient punctured four-ball and both topological boundary components -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The literal closed unit four-ball with the constructed open coordinate ball removed. -/
def ambientPuncturedBall (e : OpenPartialHomeomorph E4 E4) (r : ℝ) : Set E4 :=
  Metric.closedBall (0 : E4) 1 \ coordinateBall e r

theorem ambientPuncturedBall_isCompact (e : OpenPartialHomeomorph E4 E4) {r : ℝ}
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) : IsCompact (ambientPuncturedBall e r) :=
  (isCompact_closedBall (0 : E4) 1).diff (coordinateBall_isOpen e hsub)

theorem interior_ambientPuncturedBall (e : OpenPartialHomeomorph E4 E4)
    (hc : Continuous e) {r : ℝ} (hr : 0 < r) :
    interior (ambientPuncturedBall e r) =
      Metric.ball (0 : E4) 1 \ e '' Metric.closedBall (0 : E4) r := by
  simp only [ambientPuncturedBall, sdiff_eq, interior_inter, interior_compl,
    interior_closedBall _ one_ne_zero, closure_coordinateBall e hc hr]

/-- The actual ambient frontier is the outer round S³ and the new coordinate sphere. -/
theorem frontier_ambientPuncturedBall (e : OpenPartialHomeomorph E4 E4)
    (hc : Continuous e) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (htarget : e.target ⊆ Metric.ball (0 : E4) 1) :
    frontier (ambientPuncturedBall e r) = Metric.sphere (0 : E4) 1 ∪ coordinateSphere e r := by
  rw [(ambientPuncturedBall_isCompact e hsub).isClosed.frontier_eq,
    interior_ambientPuncturedBall e hc hr, ← Metric.closedBall_sdiff_ball,
    ← frontier_coordinateBall e hc hr hsub, frontier,
    closure_coordinateBall e hc hr, (coordinateBall_isOpen e hsub).interior_eq]
  have hFB : e '' Metric.closedBall (0 : E4) r ⊆ Metric.ball (0 : E4) 1 := by
    rintro x ⟨v, hv, rfl⟩
    exact htarget (e.map_source (hsub hv))
  have hUF : coordinateBall e r ⊆ e '' Metric.closedBall (0 : E4) r :=
    image_mono Metric.ball_subset_closedBall
  ext x
  have hfb := @hFB x
  have huf := @hUF x
  have hba : x ∈ Metric.ball (0 : E4) 1 → x ∈ Metric.closedBall (0 : E4) 1 :=
    fun h => Metric.ball_subset_closedBall h
  change ((x ∈ Metric.closedBall (0 : E4) 1 ∧ x ∉ coordinateBall e r) ∧
    ¬(x ∈ Metric.ball (0 : E4) 1 ∧ x ∉ e '' Metric.closedBall (0 : E4) r)) ↔
      ((x ∈ Metric.closedBall (0 : E4) 1 ∧ x ∉ Metric.ball (0 : E4) 1) ∨
        (x ∈ e '' Metric.closedBall (0 : E4) r ∧ x ∉ coordinateBall e r))
  tauto

theorem ambient_boundary_components_disjoint (e : OpenPartialHomeomorph E4 E4) {r : ℝ}
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (htarget : e.target ⊆ Metric.ball (0 : E4) 1) :
    Disjoint (Metric.sphere (0 : E4) 1) (coordinateSphere e r) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨v, hv, rfl⟩
  have hin := htarget (e.map_source (hsub (Metric.sphere_subset_closedBall hv)))
  exact Metric.sphere_disjoint_ball.le_bot ⟨hx, hin⟩

/-- The surviving disk is literally contained in the constructed ambient punctured ball. -/
theorem puncturedImage_subset_ambientPuncturedBall (d : ImmersedDisk K) {p : E2}
    (e : OpenPartialHomeomorph E4 E4)
    (hplane : ∀ u, e (sourcePlane u) = d.map (p + u))
    (hisolate : ∀ q ∈ closedD2, d.map q ∈ e.target →
      sourcePlane (q - p) ∈ e.source ∧ e.symm (d.map q) = sourcePlane (q - p))
    {r : ℝ} (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) :
    puncturedImage d p r ⊆ ambientPuncturedBall e r := by
  intro x hx
  have hnorm := puncturedImage_norm_le_one d hx
  have hdel := (puncturedImage_eq_ambient_deletion d e hplane hisolate hsub) ▸ hx
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, hdel.2⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
