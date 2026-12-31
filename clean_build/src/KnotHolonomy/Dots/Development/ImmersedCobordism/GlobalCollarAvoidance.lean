import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupBoundary
import KnotHolonomy.Dots.Development.ImmersedCobordism.CollarSmoothExtensions

/-! # Uniformly smaller old collars avoid the actual compact modification support

The width is obtained from compactness of the entire old boundary sphere and
continuity of each literal old collar formula. Interior support alone is never
used to assert avoidance over the entire original width.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Compact-parameter tube lemma, with an actual two-sided time neighborhood. -/
theorem exists_uniform_time_avoidance {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (f : S × ℝ → E4) (hf : Continuous f) (C : Set E4) (hC : IsClosed C)
    (hzero : ∀ s, f (s, 0) ∉ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t, |t| < ε → f (s, t) ∉ C := by
  have hz : (univ : Set S) ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' Cᶜ := by
    rintro ⟨s, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    exact hzero s
  obtain ⟨U, V, _, hV, hU, h0, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hC.isOpen_compl.preimage hf) hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 (h0 (mem_singleton 0))
  refine ⟨ε, hε, fun s t ht => hUV ⟨hU (mem_univ s), hball ?_⟩⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht

def globalModificationSupport (d : ImmersedDisk K) : Set E4 :=
  ⋃ y : ActualDoublePoint d, (disjointDoublePointSites d y).ambientClosed

theorem globalModificationSupport_isCompact (d : ImmersedDisk K) :
    IsCompact (globalModificationSupport d) := doublePointClosedSites_isCompact d

theorem globalModificationSupport_disjoint_boundary (d : ImmersedDisk K) :
    Disjoint (globalModificationSupport d) (frontier (PuncturedSpace d)) := by
  apply Set.disjoint_left.mpr
  intro z hz hb
  exact hb.2 (doublePointClosedSites_subset_interior d hz)

/-- A single positive smaller width works for both unchanged ambient collars. -/
theorem exists_globalCollarWidth (d : ImmersedDisk K) :
    ∃ η : ℝ, 0 < η ∧ η < uniformCollarWidth d ∧
      (∀ s : UnitS3, ∀ t : ℝ, 0 ≤ t → t < η →
        (1 - t) • (s : E4) ∉ globalModificationSupport d) ∧
      (∀ s : UnitS3, ∀ t : ℝ, 0 ≤ t → t < η →
        (punctureGeometry d).chart (((punctureGeometry d).radius + t) • (s : E4)) ∉
          globalModificationSupport d) := by
  have ho : ∀ s : UnitS3, (1 - (0 : ℝ)) • (s : E4) ∉ globalModificationSupport d := by
    intro s hs
    have hb := (oldShell_boundary_iff d (outerShellCollar d (s, collarTimeZero d))).mp
      ((outerShellCollar_boundary_iff_zero d _).mpr rfl)
    have hv : (1 - (0 : ℝ)) • (s : E4) ∈ frontier (PuncturedSpace d) := by
      simpa only [outerShellCollar_val, collarTimeZero] using hb
    exact Set.disjoint_left.mp (globalModificationSupport_disjoint_boundary d) hs hv
  have hi : ∀ s : UnitS3,
      (punctureGeometry d).chart (((punctureGeometry d).radius + (0 : ℝ)) • (s : E4)) ∉
        globalModificationSupport d := by
    intro s hs
    have hb := (oldShell_boundary_iff d (innerShellCollar d (s, collarTimeZero d))).mp
      ((innerShellCollar_boundary_iff_zero d _).mpr rfl)
    have hv : (punctureGeometry d).chart (((punctureGeometry d).radius + (0 : ℝ)) • (s : E4)) ∈
        frontier (PuncturedSpace d) := by
      simpa only [innerShellCollar_val, collarTimeZero] using hb
    exact Set.disjoint_left.mp (globalModificationSupport_disjoint_boundary d) hs hv
  obtain ⟨εo, hεo, hao⟩ := exists_uniform_time_avoidance _ outerShellCollar_extension_smooth.continuous
    _ (globalModificationSupport_isCompact d).isClosed ho
  obtain ⟨εi, hεi, hai⟩ := exists_uniform_time_avoidance _ (innerShellCollar_extension_smooth d).continuous
    _ (globalModificationSupport_isCompact d).isClosed hi
  let η := min (uniformCollarWidth d / 2) (min εo εi)
  have hη : 0 < η := lt_min (half_pos (uniformCollarWidth_properties d).1) (lt_min hεo hεi)
  have hηold : η < uniformCollarWidth d :=
    (min_le_left _ _).trans_lt (half_lt_self (uniformCollarWidth_properties d).1)
  refine ⟨η, hη, hηold, ?_, ?_⟩
  · intro s t ht htη
    apply hao s t
    rw [abs_of_nonneg ht]
    exact htη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · intro s t ht htη
    apply hai s t
    rw [abs_of_nonneg ht]
    exact htη.trans_le ((min_le_right _ _).trans (min_le_right _ _))

/-- A proved choice of width; no collar or avoidance conclusion is a supplied field. -/
def globalCollarWidth (d : ImmersedDisk K) : ℝ := (exists_globalCollarWidth d).choose

theorem globalCollarWidth_properties (d : ImmersedDisk K) :
    0 < globalCollarWidth d ∧ globalCollarWidth d < uniformCollarWidth d ∧
      (∀ s : UnitS3, ∀ t : ℝ, 0 ≤ t → t < globalCollarWidth d →
        (1 - t) • (s : E4) ∉ globalModificationSupport d) ∧
      (∀ s : UnitS3, ∀ t : ℝ, 0 ≤ t → t < globalCollarWidth d →
        (punctureGeometry d).chart (((punctureGeometry d).radius + t) • (s : E4)) ∉
          globalModificationSupport d) := (exists_globalCollarWidth d).choose_spec

instance globalCollarWidth_fact (d : ImmersedDisk K) : Fact (0 < globalCollarWidth d) :=
  ⟨(globalCollarWidth_properties d).1⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
