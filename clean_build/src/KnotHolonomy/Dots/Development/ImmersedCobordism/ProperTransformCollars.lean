import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperTransformEmbedding
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCollarEnds

/-! # Exact global proper-transform squares for both unchanged source collars -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- On the entire smaller outgoing collar, the actual proper transform is the old knot product. -/
theorem globalProperTransform_outer_collar (d : ImmersedDisk K)
    (w : Circle × CollarTime (globalCollarWidth d)) :
    globalProperTransform d (restrictedOuterSourceCollar d w) = globalOuterCollar d (K w.1, w.2) := by
  have h : puncturedMap d (restrictedOuterSourceCollar d w) =
      (globalOuterCollarExterior d (K w.1, w.2)).val :=
    restrictedOuterSourceCollar_square d w
  have hq : restrictedOuterSourceCollar d w ∈ properTransformExteriorOpen d := by
    change puncturedMap d (restrictedOuterSourceCollar d w) ∈ globalExteriorOpen d
    rw [h]
    exact (globalOuterCollarExterior d (K w.1, w.2)).property
  rw [globalProperTransform_on_exterior d ⟨_, hq⟩]
  exact congrArg (globalExteriorInclusion d) (Subtype.ext h)

/-- On the entire smaller incoming collar, the actual proper transform is the old standard-unknot product. -/
theorem globalProperTransform_inner_collar (d : ImmersedDisk K)
    (w : Circle × CollarTime (globalCollarWidth d)) :
    globalProperTransform d (restrictedInnerSourceCollar d w) =
      globalInnerCollar d (unknotRepresentative w.1, w.2) := by
  have h : puncturedMap d (restrictedInnerSourceCollar d w) =
      (globalInnerCollarExterior d (unknotRepresentative w.1, w.2)).val :=
    restrictedInnerSourceCollar_square d w
  have hq : restrictedInnerSourceCollar d w ∈ properTransformExteriorOpen d := by
    change puncturedMap d (restrictedInnerSourceCollar d w) ∈ globalExteriorOpen d
    rw [h]
    exact (globalInnerCollarExterior d (unknotRepresentative w.1, w.2)).property
  rw [globalProperTransform_on_exterior d ⟨_, hq⟩]
  exact congrArg (globalExteriorInclusion d) (Subtype.ext h)

@[simp] theorem globalProperTransform_outer_boundary (d : ImmersedDisk K) (z : Circle) :
    globalProperTransform d (outerSourceCircle d z) =
      globalOuterCollar d (K z, globalCollarTimeZero d) := by
  rw [← restrictedOuterSourceCollar_zero d z]
  exact globalProperTransform_outer_collar d _

@[simp] theorem globalProperTransform_inner_boundary (d : ImmersedDisk K) (z : Circle) :
    globalProperTransform d (innerSourceCircle d z) =
      globalInnerCollar d (unknotRepresentative z, globalCollarTimeZero d) := by
  rw [← restrictedInnerSourceCollar_zero d z]
  exact globalProperTransform_inner_collar d _

/-- Actual compactness, smoothness, embedding and exact boundary behavior, without assuming immersion. -/
theorem actual_global_proper_transform (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (globalProperTransform d) ∧
      IsClosedEmbedding (globalProperTransform d) ∧ IsProperMap (globalProperTransform d) ∧
      (∀ q : PuncturedSource d, globalBlowdownToShell d (globalProperTransform d q) = puncturedMap d q) ∧
      globalProperTransform d ⁻¹' (𝓡∂ 4).boundary (GlobalBlowup d) = (𝓡∂ 2).boundary (PuncturedSource d) :=
  ⟨globalProperTransform_smooth d, globalProperTransform_isClosedEmbedding d,
    globalProperTransform_isProperMap d, globalProperTransform_blowdown d,
    globalProperTransform_boundary_preimage d⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
