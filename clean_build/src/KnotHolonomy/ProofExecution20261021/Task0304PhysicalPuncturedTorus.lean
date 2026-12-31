import KnotHolonomy.Geometry.SurfaceClassificationGenus
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
import KnotHolonomy.Family.DoubleTwistSeifertPositiveSurfaceSpine

noncomputable section
open Set
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open SurfaceClassificationHomology SurfaceClassificationNativeBoundary
open LeanEval.Topology.ClassificationOfSurfaces
open KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalPuncturedTorus

/-- Existing actual classification and actual H1 rank fix the one-handle,
one-boundary model for the original physical carrier. The actual whole native
boundary is identified; no selected boundary clock or relative cell is supplied. -/
theorem physical_positive_punctured_torus_homeomorph (m : ℕ) (hm : 0 < m) :
    let SF := physicalPositiveSurface m hm
    ∃ e : SF.core.carrier ≃ₜ Quot (OrientableRel 1 1),
      ∀ x : SF.core.carrier,
        x ∈ boundaryModel.boundary SF.core.carrier ↔
          e x ∈ orientableWrittenBoundary 1 1 := by
  let SF := physicalPositiveSurface m hm
  obtain ⟨p, ⟨e⟩⟩ :=
    SurfaceClassificationGenus.actualCore_orientable_singleBoundary_classification
      SF.core (surface_boundary_connected SF)
  have hactual : Module.finrank ℚ (H1Q SF.core.carrier) = 2 := by
    change Module.finrank ℚ (H1Q
      (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm)) = 2
    exact KnotHolonomy.Family.DoubleTwistSeifertPositiveSurfaceSpine.surfaceH1_finrank m hm
  have hmodel :=
    SurfaceClassificationGenus.actualCoreOrientableOneBoundary_H1_finrank SF.core p e
  have hp : p = 1 := by omega
  subst p
  exact ⟨e, fun x => orientable_native_boundary_mem_iff_written 1 1 (Or.inl (by omega)) e x⟩

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalPuncturedTorus
