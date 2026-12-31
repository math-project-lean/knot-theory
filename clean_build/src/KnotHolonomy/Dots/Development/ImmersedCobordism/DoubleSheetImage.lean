import KnotHolonomy.Dots.Development.ImmersedCobordism.DoubleSheetIsolation

/-! # Actual embedded sheet patches and uniqueness of the double image in the chart -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

theorem firstSheetPatch_injOn (d : ImmersedDisk K) (e : OpenPartialHomeomorph E4 E4) (p : E2)
    (hfirst : ∀ u, e (sourcePlane u) = d.map (p + u)) : InjOn d.map (firstSheetPatch e p) := by
  intro x hx y hy hxy
  have hh : e (sourcePlane (x - p)) = e (sourcePlane (y - p)) := by
    rw [hfirst, hfirst, show p + (x - p) = x by abel, show p + (y - p) = y by abel]
    exact hxy
  have hc := coordinate_planes_injective.1 (e.injOn hx.1 hy.1 hh)
  simpa only [sub_add_cancel] using congrArg (fun u : E2 => u + p) hc

theorem secondSheetPatch_injOn (d : ImmersedDisk K) (e : OpenPartialHomeomorph E4 E4) (q : E2)
    (hsecond : ∀ u, e (secondPlane u) = d.map (q + u)) : InjOn d.map (secondSheetPatch e q) := by
  intro x hx y hy hxy
  have hh : e (secondPlane (x - q)) = e (secondPlane (y - q)) := by
    rw [hsecond, hsecond, show q + (x - q) = x by abel, show q + (y - q) = y by abel]
    exact hxy
  have hc := coordinate_planes_injective.2 (e.injOn hx.1 hy.1 hh)
  simpa only [sub_add_cancel] using congrArg (fun u : E2 => u + q) hc

/-- The first chart sheet contains a genuine positive-radius compact embedded disk patch. -/
theorem exists_first_sheet_embedded_ball (d : ImmersedDisk K) (e : OpenPartialHomeomorph E4 E4)
    {p : E2} (hp : p ∈ interiorD2) (h0 : (0 : E4) ∈ e.source)
    (hfirst : ∀ u, e (sourcePlane u) = d.map (p + u)) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall p r ⊆ firstSheetPatch e p ∧
      Topology.IsClosedEmbedding (fun x : Metric.closedBall p r => d.map x) := by
  have hpW : p ∈ firstSheetPatch e p := ⟨by simpa using h0, hp⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((firstSheetPatch_isOpen e p).mem_nhds hpW)
  exact ⟨r, hr, hsub, closedBall_isClosedEmbedding d ((firstSheetPatch_injOn d e p hfirst).mono hsub)⟩

/-- The second chart sheet contains its own genuine compact embedded disk patch. -/
theorem exists_second_sheet_embedded_ball (d : ImmersedDisk K) (e : OpenPartialHomeomorph E4 E4)
    {q : E2} (hq : q ∈ interiorD2) (h0 : (0 : E4) ∈ e.source)
    (hsecond : ∀ u, e (secondPlane u) = d.map (q + u)) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall q r ⊆ secondSheetPatch e q ∧
      Topology.IsClosedEmbedding (fun x : Metric.closedBall q r => d.map x) := by
  have hqW : q ∈ secondSheetPatch e q := ⟨by simpa using h0, hq⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((secondSheetPatch_isOpen e q).mem_nhds hqW)
  exact ⟨r, hr, hsub, closedBall_isClosedEmbedding d ((secondSheetPatch_injOn d e q hsecond).mono hsub)⟩

/-- All-sheet inverse coordinates imply that any actual double image in the
chart target is its center. This rules out hidden self-intersections on either
sheet and additional intersections between them. -/
theorem double_image_eq_center_of_isolated_coordinates (d : ImmersedDisk K) (p q : E2)
    (e : OpenPartialHomeomorph E4 E4)
    (hiso : ∀ x ∈ closedD2, d.map x ∈ e.target →
      (sourcePlane (x - p) ∈ e.source ∧ e.symm (d.map x) = sourcePlane (x - p)) ∨
      (secondPlane (x - q) ∈ e.source ∧ e.symm (d.map x) = secondPlane (x - q)))
    {y : E4} (hy : y ∈ doubleImages d.map) (hyt : y ∈ e.target) : y = d.map p := by
  obtain ⟨a, ha, b, hb, hab, hay, hby⟩ := hy
  have hia := hiso a (interiorD2_subset_closedD2 ha) (by rwa [hay])
  have hib := hiso b (interiorD2_subset_closedD2 hb) (by rwa [hby])
  rcases hia with ⟨_, hia⟩ | ⟨_, hia⟩ <;> rcases hib with ⟨_, hib⟩ | ⟨_, hib⟩
  · rw [hay] at hia
    rw [hby] at hib
    have hc := coordinate_planes_injective.1 (hia.symm.trans hib)
    have heq : a = b := by simpa only [sub_add_cancel] using congrArg (fun u : E2 => u + p) hc
    exact (hab heq).elim
  · rw [hay] at hia
    rw [hby] at hib
    have hc := (sourcePlane_eq_secondPlane_iff _ _).mp (hia.symm.trans hib)
    have hap : a = p := sub_eq_zero.mp hc.1
    rw [hap] at hay
    exact hay.symm
  · rw [hay] at hia
    rw [hby] at hib
    have hc := (sourcePlane_eq_secondPlane_iff _ _).mp (hib.symm.trans hia)
    have hbp : b = p := sub_eq_zero.mp hc.1
    rw [hbp] at hby
    exact hby.symm
  · rw [hay] at hia
    rw [hby] at hib
    have hc := coordinate_planes_injective.2 (hia.symm.trans hib)
    have heq : a = b := by simpa only [sub_add_cancel] using congrArg (fun u : E2 => u + q) hc
    exact (hab heq).elim

/-- The actual double-image set in the chart target is precisely the singleton
center, counted as one image point rather than once per sheet. -/
theorem double_images_inter_chart_target (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q)
    (e : OpenPartialHomeomorph E4 E4) (h0 : (0 : E4) ∈ e.source)
    (hfirst : ∀ u, e (sourcePlane u) = d.map (p + u))
    (hiso : ∀ x ∈ closedD2, d.map x ∈ e.target →
      (sourcePlane (x - p) ∈ e.source ∧ e.symm (d.map x) = sourcePlane (x - p)) ∨
      (secondPlane (x - q) ∈ e.source ∧ e.symm (d.map x) = secondPlane (x - q))) :
    doubleImages d.map ∩ e.target = {d.map p} := by
  ext y
  constructor
  · rintro ⟨hy, hyt⟩
    exact double_image_eq_center_of_isolated_coordinates d p q e hiso hy hyt
  · intro hy
    have hy' : y = d.map p := hy
    subst y
    refine ⟨⟨p, hp, q, hq, hne, rfl, hpq.symm⟩, ?_⟩
    have he0 : e 0 = d.map p := by simpa using hfirst (0 : E2)
    rw [← he0]
    exact e.map_source h0

end KnotHolonomy.Dots.Development.ImmersedCobordism
