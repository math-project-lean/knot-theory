import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalMixedChartSmoothness

/-! # The actual global half-space manifold on the already proved quotient topology -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem global_exterior_transition_smooth (d : ImmersedDisk K) (a b : globalExteriorOpen d) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ ((globalExteriorChart d a).symm.trans (globalExteriorChart d b))
      ((globalExteriorChart d a).symm.trans (globalExteriorChart d b)).source := by
  rw [globalExterior_same_transition]
  exact (contMDiffOn_chart (I := 𝓡∂ 4) (n := ∞) (x := b)).comp
    ((contMDiffOn_chart_symm (I := 𝓡∂ 4) (n := ∞) (x := a)).mono inter_subset_left) (fun _ hu => hu.2)

theorem global_same_local_transition_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (x z : globalLocalOpen d y) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ ((globalLocalChart d y x).symm.trans (globalLocalChart d y z))
      ((globalLocalChart d y x).symm.trans (globalLocalChart d y z)).source := by
  rw [globalLocal_same_transition]
  exact (contMDiffOn_chart (I := 𝓡∂ 4) (n := ∞) (x := z)).comp
    ((contMDiffOn_chart_symm (I := 𝓡∂ 4) (n := ∞) (x := x)).mono inter_subset_left) (fun _ hu => hu.2)

/-- All actual source/codomain cases are checked, including the empty overlaps of different sites. -/
theorem global_piece_transition_smooth (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ ((globalPieceChart d a).symm.trans (globalPieceChart d b))
      ((globalPieceChart d a).symm.trans (globalPieceChart d b)).source := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact global_exterior_transition_smooth d a b
    | inr b =>
      obtain ⟨y, x⟩ := b
      exact global_old_to_local_smooth d a y x
  | inr a =>
    obtain ⟨i, x⟩ := a
    cases b with
    | inl b => exact global_local_to_old_smooth d i x b
    | inr b =>
      obtain ⟨j, z⟩ := b
      by_cases hij : i = j
      · subst j
        exact global_same_local_transition_smooth d i x z
      · change ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ ((globalLocalChart d i x).symm.trans (globalLocalChart d j z)) _
        change ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ ((globalLocalChart d i x).symm.trans (globalLocalChart d j z))
          ((globalLocalChart d i x).symm.trans (globalLocalChart d j z)).source
        rw [globalLocal_distinct_transition_source d i j hij x z]
        exact contMDiffOn_empty

/-- Smoothness is derived from the actual piece charts and both proved mixed overlap formulas. -/
instance globalBlowup_isManifold (d : ImmersedDisk K) : IsManifold (𝓡∂ 4) ∞ (GlobalBlowup d) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
  exact halfspace_coordinate_test_of_smooth _ (global_piece_transition_smooth d a b)

theorem globalExteriorChart_mem_maximalAtlas (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    globalExteriorChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (GlobalBlowup d) :=
  IsManifold.subset_maximalAtlas (globalExteriorChart_mem_atlas d a)

theorem globalLocalChart_mem_maximalAtlas (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    globalLocalChart d y x ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (GlobalBlowup d) :=
  IsManifold.subset_maximalAtlas (globalLocalChart_mem_atlas d y x)

end KnotHolonomy.Dots.Development.ImmersedCobordism
