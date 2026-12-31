import KnotHolonomy.Dots.Development.ImmersedCobordism.CollarTimeRestriction

/-! # The unchanged old ambient collar formulas in the actual global blow-up

Only the time interval is shortened. The literal old maps are followed by the
actual exterior inclusion, using the proved uniform avoidance of all closed sites.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem mem_globalExterior_of_not_mem_support (d : ImmersedDisk K) (q : PuncturedSpace d)
    (h : (q : E4) ∉ globalModificationSupport d) : q ∈ globalExteriorOpen d := by
  intro hq
  obtain ⟨y, hy⟩ := mem_iUnion.mp hq
  exact h (mem_iUnion.mpr ⟨y, gluingInnerClosed_subset_outer d y hy⟩)

def globalSphereCollarInclusion (d : ImmersedDisk K) :
    UnitS3 × CollarTime (globalCollarWidth d) → UnitS3 × CollarTime (uniformCollarWidth d) :=
  Prod.map id (globalCollarTimeInclusion d)

theorem globalSphereCollarInclusion_smooth (d : ImmersedDisk K) :
    ContMDiff sphereCollarModel sphereCollarModel ∞ (globalSphereCollarInclusion d) :=
  contMDiff_id.prodMap (globalCollarTimeInclusion_smooth d)

theorem globalSphereCollarInclusion_isOpenEmbedding (d : ImmersedDisk K) :
    IsOpenEmbedding (globalSphereCollarInclusion d) :=
  IsOpenEmbedding.id.prodMap (globalCollarTimeInclusion_isOpenEmbedding d)

def globalOuterCollarExterior (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (globalCollarWidth d)) : globalExteriorOpen d :=
  ⟨outerShellCollar d (globalSphereCollarInclusion d w),
    mem_globalExterior_of_not_mem_support d _ (by
      rw [outerShellCollar_val]
      exact (globalCollarWidth_properties d).2.2.1 w.1 w.2 w.2.property.1 w.2.property.2)⟩

def globalInnerCollarExterior (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (globalCollarWidth d)) : globalExteriorOpen d :=
  ⟨innerShellCollar d (globalSphereCollarInclusion d w),
    mem_globalExterior_of_not_mem_support d _ (by
      rw [innerShellCollar_val]
      exact (globalCollarWidth_properties d).2.2.2 w.1 w.2 w.2.property.1 w.2.property.2)⟩

theorem globalOuterCollarExterior_smooth (d : ImmersedDisk K) :
    ContMDiff sphereCollarModel (𝓡∂ 4) ∞ (globalOuterCollarExterior d) :=
  (ContMDiff.subtypeVal_comp_iff (globalExteriorOpen d) _).mp
    ((outerShellCollar_smooth d).comp (globalSphereCollarInclusion_smooth d))

theorem globalInnerCollarExterior_smooth (d : ImmersedDisk K) :
    ContMDiff sphereCollarModel (𝓡∂ 4) ∞ (globalInnerCollarExterior d) :=
  (ContMDiff.subtypeVal_comp_iff (globalExteriorOpen d) _).mp
    ((innerShellCollar_smooth d).comp (globalSphereCollarInclusion_smooth d))

theorem globalOuterCollarExterior_isOpenEmbedding (d : ImmersedDisk K) :
    IsOpenEmbedding (globalOuterCollarExterior d) := by
  apply IsOpenEmbedding.of_comp _ (globalExteriorOpen d).isOpen.isOpenEmbedding_subtypeVal
  exact ((outerShellNeighborhood_isOpen d).isOpenEmbedding_subtypeVal.comp
    (outerShellCollarHomeomorph d).isOpenEmbedding).comp (globalSphereCollarInclusion_isOpenEmbedding d)

theorem globalInnerCollarExterior_isOpenEmbedding (d : ImmersedDisk K) :
    IsOpenEmbedding (globalInnerCollarExterior d) := by
  apply IsOpenEmbedding.of_comp _ (globalExteriorOpen d).isOpen.isOpenEmbedding_subtypeVal
  exact ((innerShellNeighborhood_isOpen d).isOpenEmbedding_subtypeVal.comp
    (innerShellCollarHomeomorph d).isOpenEmbedding).comp (globalSphereCollarInclusion_isOpenEmbedding d)

def globalOuterCollar (d : ImmersedDisk K) :
    UnitS3 × CollarTime (globalCollarWidth d) → GlobalBlowup d :=
  globalExteriorInclusion d ∘ globalOuterCollarExterior d

def globalInnerCollar (d : ImmersedDisk K) :
    UnitS3 × CollarTime (globalCollarWidth d) → GlobalBlowup d :=
  globalExteriorInclusion d ∘ globalInnerCollarExterior d

theorem globalOuterCollar_smooth (d : ImmersedDisk K) :
    ContMDiff sphereCollarModel (𝓡∂ 4) ∞ (globalOuterCollar d) :=
  (globalExteriorInclusion_smooth d).comp (globalOuterCollarExterior_smooth d)

theorem globalInnerCollar_smooth (d : ImmersedDisk K) :
    ContMDiff sphereCollarModel (𝓡∂ 4) ∞ (globalInnerCollar d) :=
  (globalExteriorInclusion_smooth d).comp (globalInnerCollarExterior_smooth d)

theorem globalOuterCollar_isOpenEmbedding (d : ImmersedDisk K) :
    IsOpenEmbedding (globalOuterCollar d) :=
  (globalExteriorInclusion_isOpenEmbedding d).comp (globalOuterCollarExterior_isOpenEmbedding d)

theorem globalInnerCollar_isOpenEmbedding (d : ImmersedDisk K) :
    IsOpenEmbedding (globalInnerCollar d) :=
  (globalExteriorInclusion_isOpenEmbedding d).comp (globalInnerCollarExterior_isOpenEmbedding d)

/-- The exact entire-collar blowdown square uses the old formula and unchanged real time. -/
@[simp] theorem globalOuterCollar_blowdown (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalBlowdownToShell d (globalOuterCollar d w) =
      outerShellCollar d (globalSphereCollarInclusion d w) := rfl

@[simp] theorem globalInnerCollar_blowdown (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalBlowdownToShell d (globalInnerCollar d w) =
      innerShellCollar d (globalSphereCollarInclusion d w) := rfl

theorem globalOuterCollar_boundary_iff_zero (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (globalCollarWidth d)) :
    (𝓡∂ 4).IsBoundaryPoint (globalOuterCollar d w) ↔ (w.2 : ℝ) = 0 := by
  rw [globalBlowdown_boundary_iff, globalOuterCollar_blowdown]
  exact outerShellCollar_boundary_iff_zero d _

theorem globalInnerCollar_boundary_iff_zero (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (globalCollarWidth d)) :
    (𝓡∂ 4).IsBoundaryPoint (globalInnerCollar d w) ↔ (w.2 : ℝ) = 0 := by
  rw [globalBlowdown_boundary_iff, globalInnerCollar_blowdown]
  exact innerShellCollar_boundary_iff_zero d _

theorem global_collar_ranges_disjoint (d : ImmersedDisk K) :
    Disjoint (range (globalOuterCollar d)) (range (globalInnerCollar d)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u, hu⟩ ⟨v, hv⟩
  have h := congrArg (globalBlowdownToShell d) (hu.trans hv.symm)
  rw [globalOuterCollar_blowdown, globalInnerCollar_blowdown] at h
  have ho := (outerShellCollarHomeomorph d (globalSphereCollarInclusion d u)).property
  have hi := (innerShellCollarHomeomorph d (globalSphereCollarInclusion d v)).property
  change outerShellCollar d (globalSphereCollarInclusion d u) ∈ outerShellNeighborhood d at ho
  rw [h] at ho
  exact Set.disjoint_left.mp (shell_collar_neighborhoods_disjoint d) ho hi

end KnotHolonomy.Dots.Development.ImmersedCobordism
