import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCollarDiffeomorphisms

/-! # Exact old boundary ends and source collars on the uniformly smaller width -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

def globalCollarTimeZero (d : ImmersedDisk K) : CollarTime (globalCollarWidth d) :=
  ⟨0, le_rfl, (globalCollarWidth_properties d).1⟩

@[simp] theorem globalCollarTimeInclusion_zero (d : ImmersedDisk K) :
    globalCollarTimeInclusion d (globalCollarTimeZero d) = collarTimeZero d := rfl

@[simp] theorem globalOuterCollar_zero_blowdown (d : ImmersedDisk K) (s : UnitS3) :
    globalBlowdownToShell d (globalOuterCollar d (s, globalCollarTimeZero d)) = outerSphereMap d s := by
  rw [globalOuterCollar_blowdown]
  exact outerShellCollar_zero d s

@[simp] theorem globalInnerCollar_zero_blowdown (d : ImmersedDisk K) (s : UnitS3) :
    globalBlowdownToShell d (globalInnerCollar d (s, globalCollarTimeZero d)) = innerSphereMap d s := by
  rw [globalInnerCollar_blowdown]
  exact innerShellCollar_zero d s

/-- Both old boundary components, with their original parametrizations, are all the new boundary. -/
theorem global_boundary_collar_ends (d : ImmersedDisk K) :
    (𝓡∂ 4).boundary (GlobalBlowup d) =
      range (fun s : UnitS3 => globalOuterCollar d (s, globalCollarTimeZero d)) ∪
      range (fun s : UnitS3 => globalInnerCollar d (s, globalCollarTimeZero d)) := by
  ext z
  constructor
  · intro hz
    rw [globalBoundary_eq_oldBoundaryRange] at hz
    obtain ⟨p, rfl⟩ := hz
    have hp := (oldShell_boundary_iff d (globalOldBoundaryPoint d p).val).mpr p.property
    change (globalOldBoundaryPoint d p).val ∈ (𝓡∂ 4).boundary (PuncturedSpace d) at hp
    rw [← space_boundary_parametrizations] at hp
    rcases hp with ⟨s, hs⟩ | ⟨s, hs⟩
    · left
      refine ⟨s, congrArg (globalExteriorInclusion d) ?_⟩
      apply Subtype.ext
      exact (outerShellCollar_zero d s).trans hs
    · right
      refine ⟨s, congrArg (globalExteriorInclusion d) ?_⟩
      apply Subtype.ext
      exact (innerShellCollar_zero d s).trans hs
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact (globalOuterCollar_boundary_iff_zero d _).mpr rfl
    · exact (globalInnerCollar_boundary_iff_zero d _).mpr rfl

def globalSourceCollarInclusion (d : ImmersedDisk K) :
    Circle × CollarTime (globalCollarWidth d) → Circle × CollarTime (uniformCollarWidth d) :=
  Prod.map id (globalCollarTimeInclusion d)

theorem globalSourceCollarInclusion_smooth (d : ImmersedDisk K) :
    ContMDiff sourceCollarModel sourceCollarModel ∞ (globalSourceCollarInclusion d) :=
  contMDiff_id.prodMap (globalCollarTimeInclusion_smooth d)

def restrictedOuterSourceCollar (d : ImmersedDisk K) :
    Circle × CollarTime (globalCollarWidth d) → PuncturedSource d :=
  outerSourceCollar d ∘ globalSourceCollarInclusion d

def restrictedInnerSourceCollar (d : ImmersedDisk K) :
    Circle × CollarTime (globalCollarWidth d) → PuncturedSource d :=
  innerSourceCollar d ∘ globalSourceCollarInclusion d

theorem restrictedOuterSourceCollar_smooth (d : ImmersedDisk K) :
    ContMDiff sourceCollarModel (𝓡∂ 2) ∞ (restrictedOuterSourceCollar d) :=
  (outerSourceCollar_smooth d).comp (globalSourceCollarInclusion_smooth d)

theorem restrictedInnerSourceCollar_smooth (d : ImmersedDisk K) :
    ContMDiff sourceCollarModel (𝓡∂ 2) ∞ (restrictedInnerSourceCollar d) :=
  (innerSourceCollar_smooth d).comp (globalSourceCollarInclusion_smooth d)

theorem restrictedOuterSourceCollar_isOpenEmbedding (d : ImmersedDisk K) :
    IsOpenEmbedding (restrictedOuterSourceCollar d) :=
  ((outerSourceNeighborhood_isOpen d).isOpenEmbedding_subtypeVal.comp
    (outerSourceCollarHomeomorph d).isOpenEmbedding).comp
    (IsOpenEmbedding.id.prodMap (globalCollarTimeInclusion_isOpenEmbedding d))

theorem restrictedInnerSourceCollar_isOpenEmbedding (d : ImmersedDisk K) :
    IsOpenEmbedding (restrictedInnerSourceCollar d) :=
  ((innerSourceNeighborhood_isOpen d).isOpenEmbedding_subtypeVal.comp
    (innerSourceCollarHomeomorph d).isOpenEmbedding).comp
    (IsOpenEmbedding.id.prodMap (globalCollarTimeInclusion_isOpenEmbedding d))

/-- The old outgoing knot product square survives over the entire smaller width. -/
theorem restrictedOuterSourceCollar_square (d : ImmersedDisk K)
    (w : Circle × CollarTime (globalCollarWidth d)) :
    puncturedMap d (restrictedOuterSourceCollar d w) =
      globalBlowdownToShell d (globalOuterCollar d (K w.1, w.2)) :=
  puncturedMap_outer_collar d (globalSourceCollarInclusion d w)

/-- The old incoming standard-unknot square survives over the entire smaller width. -/
theorem restrictedInnerSourceCollar_square (d : ImmersedDisk K)
    (w : Circle × CollarTime (globalCollarWidth d)) :
    puncturedMap d (restrictedInnerSourceCollar d w) =
      globalBlowdownToShell d (globalInnerCollar d (unknotRepresentative w.1, w.2)) :=
  puncturedMap_inner_collar d (globalSourceCollarInclusion d w)

@[simp] theorem restrictedOuterSourceCollar_zero (d : ImmersedDisk K) (z : Circle) :
    restrictedOuterSourceCollar d (z, globalCollarTimeZero d) = outerSourceCircle d z :=
  outerSourceCollar_zero d z

@[simp] theorem restrictedInnerSourceCollar_zero (d : ImmersedDisk K) (z : Circle) :
    restrictedInnerSourceCollar d (z, globalCollarTimeZero d) = innerSourceCircle d z :=
  innerSourceCollar_zero d z

end KnotHolonomy.Dots.Development.ImmersedCobordism
