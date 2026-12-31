import KnotHolonomy.ProofExecution20261021.Task0304PositiveCompactificationTransverse
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertBoundaryChart
import KnotHolonomy.ProofExecution20261021.Task0304AmbientSphereRadialOrthogonality

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertNormalTransverse
open Manifold
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open Task0304PhysicalCompactSeifertBundle
open Task0304PositiveCompactificationTransverse
open Task0304AmbientSphereRadialOrthogonality

theorem physical_seifert_boundary_normal_transverse
    (m : ℕ) (hm : 0 < m) (z : Circle) :
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let pF := SF.boundary.map z
  let q := OrientedSphereChart.ambientMap (finalBoundary m hm z)
  let N := fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
    (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
  (∀ X : TangentSpace boundaryModel pF,
    N ≠ mvfderiv boundaryModel
      (fun p : SF.core.carrier => (FF.embedding p : KnotHolonomy.Dots.SharedGeometry.E4)) pF X) ∧
    ⟪q, N⟫_ℝ = 0 := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  let b : PositiveCarrier m hm := positiveBoundaryCircle m hm z
  change
    (∀ X : TangentSpace boundaryModel b,
      fderiv ℝ OrientedSphereChart.ambientMap b.val (positiveUnitNormal m hm b) ≠
        mvfderiv boundaryModel
          (fun y : PositiveCarrier m hm => OrientedSphereChart.ambientMap y.val) b X) ∧
      ⟪OrientedSphereChart.ambientMap b.val,
        fderiv ℝ OrientedSphereChart.ambientMap b.val (positiveUnitNormal m hm b)⟫_ℝ = 0
  exact ⟨positive_compactification_transverse m hm b,
    ambientMap_fderiv_radial_orthogonal b.val (positiveUnitNormal m hm b)⟩

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertNormalTransverse
