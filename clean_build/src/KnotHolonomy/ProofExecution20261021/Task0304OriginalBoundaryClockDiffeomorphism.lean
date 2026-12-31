import KnotHolonomy.Geometry.SurfaceGenus
import KnotHolonomy.Geometry.SurfaceBoundaryAtlas

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalBoundaryClockDiffeomorphism
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceBoundaryAtlas

private def boundaryLift (S : CompactOrientedSurface.{u}) (z : Circle) :
    Boundary (S := S.core.carrier) :=
  ⟨S.boundary.map z, by
    rw [← S.boundary.wholeBoundary]
    exact mem_range_self z⟩

private def boundaryInverse (S : CompactOrientedSurface.{u})
    (q : Boundary (S := S.core.carrier)) : Circle :=
  Classical.choose (show ∃ z, S.boundary.map z = (q : S.core.carrier) from by
    change (q : S.core.carrier) ∈ range S.boundary.map
    rw [S.boundary.wholeBoundary]
    exact q.property)

private theorem boundaryInverse_spec (S : CompactOrientedSurface.{u})
    (q : Boundary (S := S.core.carrier)) :
    S.boundary.map (boundaryInverse S q) = (q : S.core.carrier) :=
  Classical.choose_spec (show ∃ z, S.boundary.map z = (q : S.core.carrier) from by
    change (q : S.core.carrier) ∈ range S.boundary.map
    rw [S.boundary.wholeBoundary]
    exact q.property)

private theorem boundaryInverse_left_inverse (S : CompactOrientedSurface.{u}) :
    LeftInverse (boundaryInverse S) (boundaryLift S) := by
  intro z
  apply S.boundary.map.isEmbedding.injective
  exact boundaryInverse_spec S (boundaryLift S z)

private theorem boundaryInverse_right_inverse (S : CompactOrientedSurface.{u}) :
    RightInverse (boundaryInverse S) (boundaryLift S) := by
  intro q
  apply Subtype.ext
  exact boundaryInverse_spec S q

private theorem boundaryLift_continuous (S : CompactOrientedSurface.{u}) :
    Continuous (boundaryLift S) := by
  apply Continuous.subtype_mk
  exact S.boundary.map.contMDiff.continuous

private theorem boundaryInverse_continuous (S : CompactOrientedSurface.{u}) :
    Continuous (boundaryInverse S) := by
  apply S.boundary.map.isEmbedding.isInducing.continuous_iff.mpr
  have he : (S.boundary.map : Circle → S.core.carrier) ∘ boundaryInverse S =
      (Subtype.val : Boundary (S := S.core.carrier) → S.core.carrier) :=
    funext (boundaryInverse_spec S)
  rw [he]
  exact continuous_subtype_val

private theorem boundaryLift_contMDiff (S : CompactOrientedSurface.{u}) :
    letI := nativeBoundaryChartedSpace (S := S.core.carrier)
    ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (boundaryLift S) := by
  let _ := nativeBoundaryChartedSpace (S := S.core.carrier)
  let _ : IsManifold 𝓘(ℝ) ∞ (Boundary (S := S.core.carrier)) :=
    native_boundary_isManifold
  apply (ContMDiff.iff_comp_isImmersionOfComplement
    (native_boundary_inclusion_isImmersion (S := S.core.carrier))).mpr
  exact ⟨boundaryLift_continuous S, S.boundary.map.contMDiff⟩

private theorem boundaryInverse_contMDiff (S : CompactOrientedSurface.{u}) :
    letI := nativeBoundaryChartedSpace (S := S.core.carrier)
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (boundaryInverse S) := by
  let _ := nativeBoundaryChartedSpace (S := S.core.carrier)
  let _ : IsManifold 𝓘(ℝ) ∞ (Boundary (S := S.core.carrier)) :=
    native_boundary_isManifold
  apply (ContMDiff.iff_comp_isImmersion S.boundary.map.isImmersion).mpr
  refine ⟨boundaryInverse_continuous S, ?_⟩
  have he : (S.boundary.map : Circle → S.core.carrier) ∘ boundaryInverse S =
      (Subtype.val : Boundary (S := S.core.carrier) → S.core.carrier) :=
    funext (boundaryInverse_spec S)
  rw [he]
  exact native_boundary_inclusion_contMDiff

/-- The original boundary clock, with the actual native boundary atlas. -/
def boundaryClockDiffeomorph (S : CompactOrientedSurface.{u}) :
    letI := nativeBoundaryChartedSpace (S := S.core.carrier)
    Diffeomorph (𝓡 1) 𝓘(ℝ) Circle (Boundary (S := S.core.carrier)) ∞ := by
  let _ := nativeBoundaryChartedSpace (S := S.core.carrier)
  exact
    { toEquiv :=
        { toFun := boundaryLift S
          invFun := boundaryInverse S
          left_inv := boundaryInverse_left_inverse S
          right_inv := boundaryInverse_right_inverse S }
      contMDiff_toFun := boundaryLift_contMDiff S
      contMDiff_invFun := boundaryInverse_contMDiff S }

/-- The adapter preserves the literal original parametrization. -/
theorem boundaryClockDiffeomorph_val (S : CompactOrientedSurface.{u}) (z : Circle) :
    letI := nativeBoundaryChartedSpace (S := S.core.carrier)
    (boundaryClockDiffeomorph S z).val = S.boundary.map z := by
  let _ := nativeBoundaryChartedSpace (S := S.core.carrier)
  rfl

end KnotHolonomy.ProofExecution20261021.Task0304OriginalBoundaryClockDiffeomorphism
