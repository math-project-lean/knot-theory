import KnotHolonomy.Dots.Development.ImmersedCobordism.DoubleBallPreimages

/-!
# Constructed actual double-point neighborhoods with literal signed-image data

Every conclusion comes from the actual derivative, inverse chart and compact
all-sheet isolation. This is local blow-up input only, not a constructed blow-up,
proper transform, energy or cobordism-map certificate.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The actual small coordinate ball still contains exactly its one actual double image. -/
theorem double_images_inter_coordinateBall (d : ImmersedDisk K) (p : E2)
    (e : OpenPartialHomeomorph E4 E4) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E4) r ⊆ e.source) (he0 : e 0 = d.map p)
    (hU : doubleImages d.map ∩ e.target = {d.map p}) :
    doubleImages d.map ∩ coordinateBall e r = {d.map p} := by
  ext y
  constructor
  · rintro ⟨hy, v, hv, heq⟩
    have hyt : y ∈ e.target := heq ▸ e.map_source (hball (Metric.ball_subset_closedBall hv))
    have hh : y ∈ doubleImages d.map ∩ e.target := ⟨hy, hyt⟩
    rwa [hU] at hh
  · intro hy
    have hy' : y = d.map p := hy
    subst y
    have hdp : d.map p ∈ doubleImages d.map ∩ e.target := by rw [hU]; rfl
    exact ⟨hdp.1, 0, Metric.mem_ball_self hr, he0⟩

/-- A local double image is counted once, not once for each source sheet. -/
theorem isolated_double_image_ncard (d : ImmersedDisk K) (p : E2) (U : Set E4)
    (hU : doubleImages d.map ∩ U = {d.map p}) : (doubleImages d.map ∩ U).ncard = 1 := by
  rw [hU]
  simp

theorem isolated_positive_image_ncard (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q)
    (U : Set E4) (hU : doubleImages d.map ∩ U = {d.map p}) :
    (positiveDoubleImages d.map ∩ U).ncard = if 0 < doublePointDeterminant d.map p q then 1 else 0 := by
  rw [positive_double_images_inter_target d hp hq hne hpq U hU]
  split_ifs <;> simp

theorem isolated_negative_image_ncard (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q)
    (U : Set E4) (hU : doubleImages d.map ∩ U = {d.map p}) :
    (negativeDoubleImages d.map ∩ U).ncard = if doublePointDeterminant d.map p q < 0 then 1 else 0 := by
  rw [negative_double_images_inter_target d hp hq hne hpq U hU]
  split_ifs <;> simp

/-- Actual local normal form and a genuine coordinate-ball neighborhood of every
actual double image, derived entirely from the supplied disk. The source balls
are disjoint and interior to the punctured annulus; the closed ambient ball image
is interior to the punctured shell. Signed predicates remain literally the frozen
positive/negative image sets and determinant. -/
theorem exists_actual_double_point_neighborhood (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q) :
    ∃ (e : OpenPartialHomeomorph E4 E4) (r : ℝ),
      0 < r ∧ (∀ v, e v = doubleSheetExtension d p q v) ∧
      (0 : E4) ∈ e.source ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      Metric.closedBall (0 : E4) r ⊆ e.source ∧
      e '' Metric.closedBall (0 : E4) r ⊆ interior (PuncturedSpace d) ∧
      Metric.closedBall p r ⊆ interior (PuncturedSource d) ∧
      Metric.closedBall q r ⊆ interior (PuncturedSource d) ∧
      Disjoint (Metric.closedBall p r) (Metric.closedBall q r) ∧
      (∀ u, e (sourcePlane u) = d.map (p + u)) ∧
      (∀ u, e (secondPlane u) = d.map (q + u)) ∧
      doubleImages d.map ∩ e.target = {d.map p} ∧
      doubleImages d.map ∩ coordinateBall e r = {d.map p} ∧
      LinearMap.det (fderiv ℝ e 0).toLinearMap = doublePointDeterminant d.map p q ∧
      (∀ v ∈ e.source,
        (d.map p ∈ positiveDoubleImages d.map ↔ 0 < LinearMap.det (fderiv ℝ e v).toLinearMap) ∧
        (d.map p ∈ negativeDoubleImages d.map ↔ LinearMap.det (fderiv ℝ e v).toLinearMap < 0)) ∧
      (d.map ⁻¹' coordinateBall e r) ∩ closedD2 = Metric.ball p r ∪ Metric.ball q r ∧
      (d.map ⁻¹' coordinateSphere e r) ∩ closedD2 = Metric.sphere p r ∪ Metric.sphere q r ∧
      (∀ x ∈ closedD2, d.map x ∈ e.target →
        (sourcePlane (x - p) ∈ e.source ∧ e.symm (d.map x) = sourcePlane (x - p)) ∨
        (secondPlane (x - q) ∈ e.source ∧ e.symm (d.map x) = secondPlane (x - q))) := by
  obtain ⟨e, he, h0, hs, hi, _, hf, hg, hsgn, hiso⟩ := exists_isolated_double_sheet_chart d hp hq hne hpq
  obtain ⟨r, hr, hb, him, hpb, hqb, hdisj⟩ := exists_double_sheet_coordinate_radius d hp hq hne hpq e h0 hf hg
  have hAll := double_images_inter_chart_target d hp hq hne hpq e h0 hf hiso
  have he0 : e 0 = d.map p := by simpa using hf (0 : E2)
  exact ⟨e, r, hr, he, h0, hs, hi, hb, him, hpb, hqb, hdisj, hf, hg, hAll,
    double_images_inter_coordinateBall d p e hr hb he0 hAll,
    double_sheet_chart_jacobian_center d p q e he,
    double_sheet_chart_signed_orientation d hp hq hne hpq e hsgn,
    double_coordinateBall_preimage d p q e hb hf hg hiso hpb hqb,
    double_coordinateSphere_preimage d p q e hb hf hg hiso hpb hqb,
    hiso⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
