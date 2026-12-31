import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperTransformSheetCoordinates

/-! # An actual open cover of the unchanged punctured source and its lifted maps -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def properTransformExteriorOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (PuncturedSource d) :=
  ⟨puncturedMap d ⁻¹' globalExteriorOpen d,
    (globalExteriorOpen d).isOpen.preimage (puncturedMap_smooth d).continuous⟩

def properTransformSheetOpen (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool) :
    TopologicalSpace.Opens (PuncturedSource d) :=
  ⟨{q | (q : E2) ∈ Metric.ball (siteSheetCenter (disjointDoublePointSites d a.1) a.2)
      (disjointDoublePointSites d a.1).radius}, Metric.isOpen_ball.preimage continuous_subtype_val⟩

theorem properTransformSheet_mem_closed (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (q : properTransformSheetOpen d a) :
    (q.val : E2) ∈ siteSourceBall (disjointDoublePointSites d a.1) a.2 := by
  rcases a with ⟨y, b⟩
  cases b
  · exact Metric.ball_subset_closedBall q.property
  · exact Metric.ball_subset_closedBall q.property

theorem properTransformSheetOpen_pairwise (d : ImmersedDisk K) :
    Pairwise (fun a b => Disjoint (properTransformSheetOpen d a : Set (PuncturedSource d))
      (properTransformSheetOpen d b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro q ha hb
  exact Set.disjoint_left.mp (all_doublePoint_source_balls_pairwise d hab)
    (properTransformSheet_mem_closed d a ⟨q, ha⟩) (properTransformSheet_mem_closed d b ⟨q, hb⟩)

def properTransformExteriorPoint (d : ImmersedDisk K) (q : properTransformExteriorOpen d) : globalExteriorOpen d :=
  ⟨puncturedMap d q.val, q.property⟩

def properTransformExteriorMap (d : ImmersedDisk K) : properTransformExteriorOpen d → GlobalBlowup d :=
  globalExteriorInclusion d ∘ properTransformExteriorPoint d

theorem properTransformExteriorMap_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (properTransformExteriorMap d) := by
  apply (globalExteriorInclusion_smooth d).comp
  exact (ContMDiff.subtypeVal_comp_iff (globalExteriorOpen d) _).mp
    ((puncturedMap_smooth d).comp (contMDiff_subtype_val (U := properTransformExteriorOpen d)))

def properTransformSheetLocal (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (q : properTransformSheetOpen d a) : globalLocalOpen d a.1 :=
  ⟨siteSourceLift (disjointDoublePointSites d a.1) a.2 q.val,
    by
      change ‖realBlowdown (siteSourceLift _ _ _)‖ < _
      rw [siteSourceLift_radius]
      exact q.property⟩

def properTransformSheetMap (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool) :
    properTransformSheetOpen d a → GlobalBlowup d :=
  globalLocalSiteInclusion d a.1 ∘ properTransformSheetLocal d a

theorem properTransformSheetMap_smooth (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (properTransformSheetMap d a) := by
  apply (globalLocalSiteInclusion_smooth d a.1).comp
  apply (ContMDiff.subtypeVal_comp_iff (globalLocalOpen d a.1) _).mp
  exact (siteSourceLift_smooth _ _).comp ((puncturedSource_inclusion_smooth d).comp
    (contMDiff_subtype_val (U := properTransformSheetOpen d a)))

@[simp] theorem properTransformExteriorMap_blowdown (d : ImmersedDisk K) (q : properTransformExteriorOpen d) :
    globalBlowdownToShell d (properTransformExteriorMap d q) = puncturedMap d q.val := rfl

@[simp] theorem properTransformSheetMap_blowdown (d : ImmersedDisk K)
    (a : ActualDoublePoint d × Bool) (q : properTransformSheetOpen d a) :
    globalBlowdownToShell d (properTransformSheetMap d a q) = puncturedMap d q.val := by
  apply Subtype.ext
  exact siteSourceLift_blowdown _ _ _

/-- The smaller closed inner gluing site lies in the original open local site. -/
theorem gluingInnerClosed_subset_ambientOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    gluingInnerClosed d y ⊆ (disjointDoublePointSites d y).ambientOpen := by
  rintro z ⟨v, hv, rfl⟩
  exact ⟨v, Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt
    ((gluing_radii_order d y).2.1.trans (gluing_radii_order d y).2.2)), rfl⟩

/-- Every unchanged source point belongs to the exterior or one actual sheet ball. -/
theorem properTransform_source_cover (d : ImmersedDisk K) (q : PuncturedSource d) :
    q ∈ properTransformExteriorOpen d ∨ ∃ a, q ∈ properTransformSheetOpen d a := by
  classical
  by_cases h : q ∈ properTransformExteriorOpen d
  · exact Or.inl h
  right
  have hinner : d.map q ∈ ⋃ y : ActualDoublePoint d, gluingInnerClosed d y := by
    exact not_not.mp h
  obtain ⟨y, hy⟩ := mem_iUnion.mp hinner
  have hpre : (q : E2) ∈ (d.map ⁻¹' (disjointDoublePointSites d y).ambientOpen) ∩ closedD2 :=
    ⟨gluingInnerClosed_subset_ambientOpen d y hy, q.property.1⟩
  rw [(disjointDoublePointSites d y).preimage_ambientOpen] at hpre
  rcases hpre with hfirst | hsecond
  · exact ⟨(y, false), hfirst⟩
  · exact ⟨(y, true), hsecond⟩

/-- The actual old exterior and actual axis lift have exactly the quotient's cross relation. -/
theorem properTransform_exterior_sheet_agree (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (q : PuncturedSource d) (he : q ∈ properTransformExteriorOpen d) (hs : q ∈ properTransformSheetOpen d a) :
    properTransformExteriorMap d ⟨q, he⟩ = properTransformSheetMap d a ⟨q, hs⟩ := by
  apply (globalExterior_local_eq_iff d (properTransformExteriorPoint d ⟨q, he⟩)
    ⟨a.1, properTransformSheetLocal d a ⟨q, hs⟩⟩).mpr
  exact (siteSourceLift_blowdown _ _ _).symm

end KnotHolonomy.Dots.Development.ImmersedCobordism
