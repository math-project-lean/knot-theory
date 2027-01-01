import KnotHolonomy.Dots.Development.ImmersedCobordism.RoundBoundaryCharts
import KnotHolonomy.ContractRevision20261109.SourceActualSeifertCap

/-!
The actual ORIGINAL closed unit ball, with its literal subtype topology,
has a smooth half-space atlas. Interior and sphere-boundary charts are
supplied from the original ambient scalar defining function. This is the
base ball used by the same cap projection, not a replacement cap carrier.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Metric Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas

theorem actualBall_exists_ambient_chart (p : ClosedBall4) :
    ∃ c : AmbientHalfspaceChart (closedBall (0:E4) 1), p.val∈c.ambient.source := by
  by_cases hp : ‖p.val‖<1
  · apply exists_interior_chart
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds (by
      simpa only [mem_ball,dist_zero_right] using hp)) ball_subset_closedBall
  · have hnorm : ‖p.val‖=1 := le_antisymm
      (by simpa only [mem_closedBall,dist_zero_right] using p.property) (le_of_not_gt hp)
    exact exists_round_inside_chart 3 (0:E4) p.val zero_lt_one
      (by simpa only [mem_sphere,dist_zero_right] using hnorm)

def actualBallAmbientChart (p : ClosedBall4) : AmbientHalfspaceChart (closedBall (0:E4) 1) :=
  (actualBall_exists_ambient_chart p).choose

theorem actualBallAmbientChart_source (p : ClosedBall4) :
    p.val∈(actualBallAmbientChart p).ambient.source :=
  (actualBall_exists_ambient_chart p).choose_spec

instance actualBallChartedSpace : ChartedSpace (EuclideanHalfSpace 4) ClosedBall4 :=
  KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas.chartedSpace
    actualBallAmbientChart actualBallAmbientChart_source

instance actualBallIsManifold : IsManifold (𝓡∂ 4) ∞ ClosedBall4 :=
  KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas.isManifold
    actualBallAmbientChart actualBallAmbientChart_source

theorem actualBall_chart_source (p : ClosedBall4) :
    (chartAt (EuclideanHalfSpace 4) p).source=
      Subtype.val ⁻¹' (actualBallAmbientChart p).ambient.source := rfl

theorem actualBall_chart_target (p : ClosedBall4) :
    (chartAt (EuclideanHalfSpace 4) p).target=
      Subtype.val ⁻¹' (actualBallAmbientChart p).ambient.target := rfl

theorem actualBall_chart_value (p q : ClosedBall4)
    (hq : q∈(chartAt (EuclideanHalfSpace 4) p).source) :
    (chartAt (EuclideanHalfSpace 4) p q).val=(actualBallAmbientChart p).ambient q.val :=
  halfspaceChart_apply_val p (actualBallAmbientChart p).ambient (actualBallAmbientChart p).cut hq

theorem actualBall_chart_inverse_value (p : ClosedBall4) (v : EuclideanHalfSpace 4)
    (hv : v∈(chartAt (EuclideanHalfSpace 4) p).target) :
    ((chartAt (EuclideanHalfSpace 4) p).symm v).val=(actualBallAmbientChart p).ambient.symm v.val :=
  halfspaceChart_symm_val p (actualBallAmbientChart p).ambient (actualBallAmbientChart p).cut hv

#print axioms actualBall_exists_ambient_chart
#print axioms actualBallIsManifold
#print axioms actualBall_chart_inverse_value
end KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas
