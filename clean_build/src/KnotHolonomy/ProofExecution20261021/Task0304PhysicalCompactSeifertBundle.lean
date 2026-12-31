import KnotHolonomy.ProofExecution20261021.Task0304PhysicalOutwardFirstBoundary
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Family DoubleTwistSeifertPositiveBandSurface

/-- The original positive carrier, atlas, coorientation and boundary clock. -/
def physicalPositiveSurface (m : ℕ) (hm : 0 < m) : SurfaceGenus.CompactOrientedSurface.{0} := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  let _ : CompactSpace (PositiveCarrier m hm) := positiveCarrier_compactSpace m hm
  let _ : PathConnectedSpace (PositiveCarrier m hm) := positiveCarrier_pathConnectedSpace m hm
  let beta : TauCeti.SmoothCircleEmbedding boundaryModel (PositiveCarrier m hm) :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
      (I := 𝓡 1) (J := boundaryModel) (n := ∞)
      (positiveBoundaryCircle m hm) (positiveBoundaryCircle_isSmoothEmbedding m hm)
  exact SurfaceGenus.surfaceOfData (PositiveCarrier m hm)
    (positiveCoorientedAtlas m hm) beta (positiveBoundaryCircle_range m hm)
    (Task0304PhysicalOutwardFirstBoundary.positive_native_outward_first_boundary m hm)

/-- The bare time-one boundary representative, with its original circle parameter. -/
def barePhysicalBoundaryRepresentative (m : ℕ) (hm : 0 < m) : KnotType.Representative :=
  (OrientedDoubleTwistEmbedding.actualRepresentative m).transDiffeomorph
    (originalSphereMotion m hm).final

private theorem final_boundary_eq (m : ℕ) (hm : 0 < m) (z : Circle) :
    letI := positiveChartedSpace m hm
    letI := positive_isManifold m hm
    finalSphereSurfaceEmbedding m hm (positiveBoundaryCircle m hm z) =
      barePhysicalBoundaryRepresentative m hm z := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  calc
    finalSphereSurfaceEmbedding m hm (positiveBoundaryCircle m hm z) =
        originalSphereSurfaceEmbedding m hm 1 (positiveBoundaryCircle m hm z) :=
      (originalSphereSurfaceEmbedding_final_apply m hm (positiveBoundaryCircle m hm z)).symm
    _ = originalSphereCurve m hm (1, z) :=
      originalSphereSurfaceEmbedding_boundary m hm 1 z
    _ = OrientedSphereChart.embedding (finalBoundary m hm z) :=
      originalSphereCurve_one m hm z
    _ = (originalSphereMotion m hm).final (OrientedDoubleTwistEmbedding.actualRepresentative m z) :=
      (originalSphereMotion_final_boundary m hm z).symm
    _ = barePhysicalBoundaryRepresentative m hm z :=
      (TauCeti.SmoothEmbedding.transDiffeomorph_apply
        (OrientedDoubleTwistEmbedding.actualRepresentative m)
        (originalSphereMotion m hm).final z).symm

/-- The actual bare compactified embedding is a Seifert surface on the same carrier. -/
def physicalPositiveSeifertSurface (m : ℕ) (hm : 0 < m) :
    SurfaceGenus.SeifertSurface (physicalPositiveSurface m hm)
      (barePhysicalBoundaryRepresentative m hm) := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  exact
    { embedding := finalSphereSurfaceEmbedding m hm
      boundary_eq := fun z => final_boundary_eq m hm z }

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
