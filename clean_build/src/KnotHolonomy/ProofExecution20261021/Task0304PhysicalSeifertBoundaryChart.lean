import KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

noncomputable section

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertBoundaryChart

open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open Task0304PhysicalCompactSeifertBundle
open Manifold
open scoped Manifold ContDiff

theorem physical_seifert_ambient_map (m : ℕ) (hm : 0 < m) :
    (fun p : (physicalPositiveSurface m hm).core.carrier =>
      ((physicalPositiveSeifertSurface m hm).embedding p :
        KnotHolonomy.Dots.SharedGeometry.E4)) =
    (fun p : PositiveCarrier m hm => OrientedSphereChart.ambientMap p.val) := by
  rfl

theorem physical_boundary_native_angular_data
    (m : ℕ) (hm : 0 < m) (z : Circle) :
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  ∃ (a : PositiveAtlasIndex m hm)
    (theta : TangentSpace boundaryModel (positiveBoundaryCircle m hm z)),
    positiveBoundaryCircle m hm z ∈ (positiveNativeChart m hm a).source ∧
    positiveNativeChart m hm a ∈
      IsManifold.maximalAtlas boundaryModel ∞ (PositiveCarrier m hm) ∧
    mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space)
      (positiveBoundaryCircle m hm z) theta = boundaryAngularTangent m hm z ∧
    (mvfderiv boundaryModel ((positiveNativeChart m hm a).extend boundaryModel)
      (positiveBoundaryCircle m hm z) theta) 0 = 0 := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp
    (positiveBoundaryAtlasOpen_cover m hm (Set.mem_univ z))
  have hw : positiveBoundaryCircle m hm z ∈ (positiveNativeChart m hm a).source :=
    ha
  have hmax : positiveNativeChart m hm a ∈
      IsManifold.maximalAtlas boundaryModel ∞ (PositiveCarrier m hm) :=
    (IsManifold.subset_maximalAtlas (I := boundaryModel) (n := ∞)
      (M := PositiveCarrier m hm)) (positiveNativeChart_mem_atlas m hm a)
  obtain ⟨theta, htheta⟩ := boundaryAngularTangent_native_tangent m hm z
  refine ⟨a, theta, hw, hmax, htheta, ?_⟩
  have hchart := positiveNativeChart_extended_mvfderiv m hm a
    (positiveBoundaryCircle m hm z) hw
  calc
    (mvfderiv boundaryModel ((positiveNativeChart m hm a).extend boundaryModel)
        (positiveBoundaryCircle m hm z) theta) 0 =
        ((fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z))
          (boundaryAngularTangent m hm z)) 0 := by
      rw [hchart, ContinuousLinearMap.comp_apply, htheta]
      rfl
    _ = 0 := boundaryAngularTangent_every_normal_zero m hm a z ha

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertBoundaryChart

end
