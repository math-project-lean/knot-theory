import KnotHolonomy.Dots.Development.ImmersedCobordism.SourceCollarDiffeomorphisms

/-! # Exact boundary-time-zero identities for the four genuine uniform collars -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

def collarTimeZero (d : ImmersedDisk K) : CollarTime (uniformCollarWidth d) :=
  ⟨0, le_rfl, (uniformCollarWidth_properties d).1⟩

@[simp] theorem outerShellCollar_zero (d : ImmersedDisk K) (s : UnitS3) :
    outerShellCollar d (s, collarTimeZero d) = outerSphereMap d s := by
  apply Subtype.ext
  simp [collarTimeZero]

@[simp] theorem innerShellCollar_zero (d : ImmersedDisk K) (s : UnitS3) :
    innerShellCollar d (s, collarTimeZero d) = innerSphereMap d s := by
  apply Subtype.ext
  simp [collarTimeZero, coordinateSphereParameter]

@[simp] theorem outerSourceCollar_zero (d : ImmersedDisk K) (z : Circle) :
    outerSourceCollar d (z, collarTimeZero d) = outerSourceCircle d z := by
  apply Subtype.ext
  simp [collarTimeZero, outerSourceCircle]

@[simp] theorem innerSourceCollar_zero (d : ImmersedDisk K) (z : Circle) :
    innerSourceCollar d (z, collarTimeZero d) = innerSourceCircle d z := by
  apply Subtype.ext
  simp [collarTimeZero, innerSourceCircle, innerSource]

theorem innerSphere_mem_collarNeighborhood (d : ImmersedDisk K) (s : UnitS3) :
    innerSphereMap d s ∈ innerShellNeighborhood d := by
  rw [← innerShellCollar_zero d s]
  exact (innerShellCollarHomeomorph d (s, collarTimeZero d)).property

theorem outerSourceCircle_mem_collarNeighborhood (d : ImmersedDisk K) (z : Circle) :
    outerSourceCircle d z ∈ outerSourceNeighborhood d := by
  rw [← outerSourceCollar_zero d z]
  exact (outerSourceCollarHomeomorph d (z, collarTimeZero d)).property

theorem innerSourceCircle_mem_collarNeighborhood (d : ImmersedDisk K) (z : Circle) :
    innerSourceCircle d z ∈ innerSourceNeighborhood d := by
  rw [← innerSourceCollar_zero d z]
  exact (innerSourceCollarHomeomorph d (z, collarTimeZero d)).property

/-- The outer collar meets the intrinsic ambient boundary precisely at time zero. -/
theorem outerShellCollar_boundary_iff_zero (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (uniformCollarWidth d)) :
    outerShellCollar d w ∈ (𝓡∂ 4).boundary (PuncturedSpace d) ↔ (w.2 : ℝ) = 0 := by
  constructor
  · intro h
    rw [← space_boundary_parametrizations] at h
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
    · have heq : (s, collarTimeZero d) = w := (outerShellCollar_isEmbedding d).injective (by
        rw [outerShellCollar_zero]; exact hs)
      exact (congrArg (fun u : UnitS3 × CollarTime (uniformCollarWidth d) => (u.2 : ℝ)) heq).symm
    · have hin := innerSphere_mem_collarNeighborhood d s
      rw [hs] at hin
      exact False.elim (Set.disjoint_left.mp (shell_collar_neighborhoods_disjoint d)
        (outerShellCollarHomeomorph d w).property hin)
  · intro h
    have ht : w.2 = collarTimeZero d := Subtype.ext h
    rw [show w = (w.1, collarTimeZero d) from Prod.ext rfl ht, outerShellCollar_zero,
      ← space_boundary_parametrizations]
    exact Or.inl ⟨w.1, rfl⟩

/-- The inner collar meets the intrinsic ambient boundary precisely at time zero. -/
theorem innerShellCollar_boundary_iff_zero (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (uniformCollarWidth d)) :
    innerShellCollar d w ∈ (𝓡∂ 4).boundary (PuncturedSpace d) ↔ (w.2 : ℝ) = 0 := by
  constructor
  · intro h
    rw [← space_boundary_parametrizations] at h
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hout := outerSphere_mem_collarNeighborhood d s
      rw [hs] at hout
      exact False.elim (Set.disjoint_left.mp (shell_collar_neighborhoods_disjoint d)
        hout (innerShellCollarHomeomorph d w).property)
    · have heq : (s, collarTimeZero d) = w := (innerShellCollar_isEmbedding d).injective (by
        rw [innerShellCollar_zero]; exact hs)
      exact (congrArg (fun u : UnitS3 × CollarTime (uniformCollarWidth d) => (u.2 : ℝ)) heq).symm
  · intro h
    have ht : w.2 = collarTimeZero d := Subtype.ext h
    rw [show w = (w.1, collarTimeZero d) from Prod.ext rfl ht, innerShellCollar_zero,
      ← space_boundary_parametrizations]
    exact Or.inr ⟨w.1, rfl⟩

theorem outerSourceCollar_boundary_iff_zero (d : ImmersedDisk K)
    (w : Circle × CollarTime (uniformCollarWidth d)) :
    outerSourceCollar d w ∈ (𝓡∂ 2).boundary (PuncturedSource d) ↔ (w.2 : ℝ) = 0 := by
  have hh := Set.ext_iff.mp (puncturedMap_boundary_preimage d) (outerSourceCollar d w)
  rw [Set.mem_preimage, puncturedMap_outer_collar, outerShellCollar_boundary_iff_zero] at hh
  exact hh.symm

theorem innerSourceCollar_boundary_iff_zero (d : ImmersedDisk K)
    (w : Circle × CollarTime (uniformCollarWidth d)) :
    innerSourceCollar d w ∈ (𝓡∂ 2).boundary (PuncturedSource d) ↔ (w.2 : ℝ) = 0 := by
  have hh := Set.ext_iff.mp (puncturedMap_boundary_preimage d) (innerSourceCollar d w)
  rw [Set.mem_preimage, puncturedMap_inner_collar, innerShellCollar_boundary_iff_zero] at hh
  exact hh.symm

end KnotHolonomy.Dots.Development.ImmersedCobordism
